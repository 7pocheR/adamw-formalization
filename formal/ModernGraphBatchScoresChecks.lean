import ModernGraphBatchScores

/-!
Synthetic exact-rational checks of the batch-output adapter, executed through
the pinned checked runtime. One single-node typed graph adds one to every
entry of a three-row, ten-class input batch; the adapter runs it once and
returns all three rows. A second single-node graph adds a positivity
validation, modelled on the library's log-domain check, that rejects the same
batch; the adapter returns that checked-execution error unchanged. These are
not observations of the historical experiment or of the designated modern
application. No classifier network, normalization or softmax is evaluated.
-/

namespace ModernGraphBatchScoresChecks

open Spec TorchLean
open Proofs (Idx getIdx)
open Proofs.Autograd.Algebra

/-- The exact rational with the given natural value, built by the executable
constructor `Rat.ofInt` rather than through a rational numeral's `Nat.cast`. -/
def exactRat (value : Nat) : ℚ :=
  Rat.ofInt (Int.ofNat value)

/-- Exact input scores: row zero has 8 at class zero, row one has 8 at class
one, and the last row has 5 at the last class. Every other entry is zero. -/
def inputValue (row : Fin 3) (column : Fin 10) : ℚ :=
  if row.val = 0 ∧ column.val = 0 then exactRat 8
  else if row.val = 1 ∧ column.val = 1 then exactRat 8
  else if row.val = 2 ∧ column.val = 9 then exactRat 5
  else exactRat 0

/-- The input batch, built with the library's outer-axis constructor. -/
def inputBatch : Tensor ℚ [3, 10] :=
  TorchLean.Tensor.dim fun row =>
    TorchLean.Tensor.dim fun column => TorchLean.Tensor.scalar (inputValue row column)

def input : TensorPack ℚ [[3, 10]] := .cons inputBatch .nil

/-- The single graph input, selected through the library's typed index. -/
def inputIndex : Idx [[3, 10]] [3, 10] :=
  Idx.last (Γ := []) (ss := []) (τ := [3, 10])

/-- A library graph node adding one to every entry of the batch. Its JVP and
VJP are specified for the node but are not exercised by these checks. -/
def shiftNode : NodeData ℚ Unit [[3, 10]] [3, 10] where
  forward := fun ctx _ =>
    TorchLean.Tensor.addSpec (getIdx ctx inputIndex)
      (TorchLean.Tensor.full [3, 10] (exactRat 1))
  jvp := fun _ tangent _ => getIdx tangent inputIndex
  vjp := fun _ _ seed => .cons seed .nil

def graph : GraphData ℚ Unit [[3, 10]] [[3, 10]] := .snoc .nil shiftNode

/-- The designated batch output is the final node of the full context. -/
def output : Idx ([[3, 10]] ++ [[3, 10]]) (ModernGraphBatchScores.batchShape 3 10) :=
  Idx.last (Γ := [[3, 10]]) (ss := []) (τ := [3, 10])

/-- Classes zero and nine of the first row, class one of the middle row, and
classes zero and nine of the last row. -/
def selectedScores (values : Fin 3 → Tensor ℚ (ModernGraphScores.scoreShape 10)) :
    ℚ × ℚ × ℚ × ℚ × ℚ :=
  (TorchLean.Tensor.getScalar (values 0) 0, TorchLean.Tensor.getScalar (values 0) 9,
    TorchLean.Tensor.getScalar (values 1) 1,
    TorchLean.Tensor.getScalar (values 2) 0, TorchLean.Tensor.getScalar (values 2) 9)

/-- One checked execution returns every row in order. The computed entries are
`9, 1` in the first row, `9` at class one of the middle row and `1, 6` in the
last row; the corresponding inputs are `8, 0`, `8` and `0, 5`. Returning the
input, repeating the first row or omitting the last row fails this equation. -/
theorem checked_batch_rows :
    (ModernGraphBatchScores.rows graph output input ()).map selectedScores =
      .ok (9, 1, 9, 1, 6) := by
  have hvalues :
      ((ModernGraphBatchScores.rows graph output input ()).map selectedScores).toOption =
        some (9, 1, 9, 1, 6) := by
    decide +kernel
  cases hc : (ModernGraphBatchScores.rows graph output input ()).map selectedScores with
  | error message => simp [hc, Except.toOption] at hvalues
  | ok scores =>
      have hs : scores = (9, 1, 9, 1, 6) := by
        simpa [hc, Except.toOption] using hvalues
      rw [hs]

/-- The first and last returned rows are different tensors, decided with the
library's tensor equality on the actual computed rows. -/
theorem first_row_ne_last_row :
    ∃ values, ModernGraphBatchScores.rows graph output input () = .ok values ∧
      values 0 ≠ values 2 := by
  have hdiffer :
      ((ModernGraphBatchScores.rows graph output input ()).map
        (fun values => decide (values 0 = values 2))).toOption = some false := by
    decide +kernel
  cases hc : ModernGraphBatchScores.rows graph output input () with
  | error message => simp [hc, Except.map, Except.toOption] at hdiffer
  | ok values =>
      refine ⟨values, rfl, ?_⟩
      have hfalse : decide (values 0 = values 2) = false := by
        simpa [hc, Except.map, Except.toOption] using hdiffer
      exact of_decide_eq_false hfalse

/-- The same computed rows restack to the designated output of the pure
evaluation of this graph on this input. -/
theorem computed_rows_restack :
    ∃ values, ModernGraphBatchScores.rows graph output input () = .ok values ∧
      TorchLean.Tensor.dim values = getIdx (GraphData.eval graph input ()) output ∧
      values 0 ≠ values 2 := by
  obtain ⟨values, hrows, hdiffer⟩ := first_row_ne_last_row
  exact ⟨values, hrows,
    ModernGraphBatchScores.rows_restack_eq_eval graph output input () values hrows,
    hdiffer⟩

/-- Message returned by the synthetic positivity validation. -/
def positiveMessage : String :=
  "synthetic batch check: input scores must be positive"

/-- The same shift preceded by a positivity validation of every input score,
modelled on the pinned library's log-domain check. Checked lowering runs this
validation before evaluating the node. -/
def validatedShiftNode : NodeData ℚ Unit [[3, 10]] [3, 10] where
  forward := fun ctx _ =>
    TorchLean.Tensor.addSpec (getIdx ctx inputIndex)
      (TorchLean.Tensor.full [3, 10] (exactRat 1))
  jvp := fun _ tangent _ => getIdx tangent inputIndex
  vjp := fun _ _ seed => .cons seed .nil
  validate := fun ctx _ =>
    if (TorchLean.Tensor.Internal.Rep.data (getIdx ctx inputIndex)).toList.all
        (fun value => decide (exactRat 0 < value)) then
      .ok ()
    else
      .error positiveMessage

def validatedGraph : GraphData ℚ Unit [[3, 10]] [[3, 10]] :=
  .snoc .nil validatedShiftNode

/-- Observe only the message of a failed computation. -/
def failureMessage {β : Type} : Except String β → Option String
  | .error message => some message
  | .ok _ => none

/-- Actual checked lowering rejects the batch: its zero entries fail the
positivity validation. -/
theorem checked_lowering_error :
    Runtime.Autograd.TypedGraph.lowerToTapeChecked validatedGraph input () =
      .error positiveMessage := by
  have hmessage :
      failureMessage
          (Runtime.Autograd.TypedGraph.lowerToTapeChecked validatedGraph input ()) =
        some positiveMessage := by
    decide +kernel
  cases hc : Runtime.Autograd.TypedGraph.lowerToTapeChecked validatedGraph input () with
  | ok result => simp [hc, failureMessage] at hmessage
  | error message =>
      have hm : message = positiveMessage := by
        simpa [hc, failureMessage] using hmessage
      rw [hm]

/-- The adapter returns that checked-execution error unchanged, not rows. -/
theorem batch_rows_preserve_error :
    ModernGraphBatchScores.rows validatedGraph output input () =
      .error positiveMessage :=
  ModernGraphBatchScores.rows_error validatedGraph output input () positiveMessage
    checked_lowering_error

end ModernGraphBatchScoresChecks
