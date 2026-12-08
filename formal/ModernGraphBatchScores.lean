import ModernGraphScores

/-!
Read every row of one checked batch execution. The pinned checked runtime is
invoked once; the designated `[B, classes]` output is selected from its saved
context, and the returned rows are the library's leading-axis slices of that
one tensor. The batch extent `B` is a parameter, not an adopted experimental
batch size. This module does not classify rows, decode machine scores,
associate rows with example identities, enumerate a dataset or assemble
batches. A checked-execution failure is returned with its original message.
-/

namespace ModernGraphBatchScores

open Spec TorchLean
open Proofs (Idx getIdx)
open Proofs.Autograd.Algebra
open Runtime.Autograd.TypedGraph

/-- Shape of a designated batch output: `B` rows, each with one score per
class in the graph's zero-based class order. -/
abbrev batchShape (B classes : Nat) : Shape :=
  .dim B (ModernGraphScores.scoreShape classes)

/-- Invoke the pinned checked runtime once, select the designated batch output
from its saved context, and return all of its leading-axis rows. -/
def rows {α Δ : Type} [Storage α] {Γ ss : List Shape} {B classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (batchShape B classes))
    (inputs : TensorPack α Γ) (environment : Δ) :
    Except String (Fin B → Tensor α (ModernGraphScores.scoreShape classes)) := do
  let result ← lowerToTapeChecked graph inputs environment
  pure (TorchLean.Tensor.unstack (getIdx result.2 output))

/-- The original checked-execution error is returned unchanged. -/
theorem rows_error {α Δ : Type} [Storage α] {Γ ss : List Shape} {B classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (batchShape B classes))
    (inputs : TensorPack α Γ) (environment : Δ) (message : String)
    (failed : lowerToTapeChecked graph inputs environment = .error message) :
    rows graph output inputs environment = .error message := by
  simp [rows, failed]

/-- A failed checked execution cannot be converted to a successful row family. -/
theorem error_not_success {α Δ : Type} [Storage α] {Γ ss : List Shape}
    {B classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (batchShape B classes))
    (inputs : TensorPack α Γ) (environment : Δ) (message : String)
    (failed : lowerToTapeChecked graph inputs environment = .error message)
    (values : Fin B → Tensor α (ModernGraphScores.scoreShape classes)) :
    rows graph output inputs environment ≠ .ok values := by
  rw [rows_error graph output inputs environment message failed]
  intro impossible
  cases impossible

/-- The whole row family is a function of the single checked-execution
result: there is one runtime call, not one call per row. -/
theorem rows_eq_map {α Δ : Type} [Storage α] {Γ ss : List Shape} {B classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (batchShape B classes))
    (inputs : TensorPack α Γ) (environment : Δ) :
    rows graph output inputs environment =
      (lowerToTapeChecked graph inputs environment).map
        (fun result => TorchLean.Tensor.unstack (getIdx result.2 output)) := by
  cases h : lowerToTapeChecked graph inputs environment with
  | error message => simp [rows, h, Except.map]
  | ok result => simp [rows, h, Except.map]

/-- Success characterizes the actual runtime result: the returned rows are
exactly the leading-axis slices of the selected output of that one result.
The premise is an execution equation, not an assumed score table. -/
theorem rows_ok_iff {α Δ : Type} [Storage α] {Γ ss : List Shape} {B classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (batchShape B classes))
    (inputs : TensorPack α Γ) (environment : Δ)
    (values : Fin B → Tensor α (ModernGraphScores.scoreShape classes)) :
    rows graph output inputs environment = .ok values ↔
      ∃ result, lowerToTapeChecked graph inputs environment = .ok result ∧
        TorchLean.Tensor.unstack (getIdx result.2 output) = values := by
  cases h : lowerToTapeChecked graph inputs environment with
  | error message => simp [rows, h]
  | ok result => simp [rows, h]

/-- Restacking every returned row gives exactly the designated output of the
pure evaluation of this same graph. Reuses the library's checked-lowering
theorem and `Tensor.dim_unstack`. -/
theorem rows_restack_eq_eval {α Δ : Type} [Storage α] {Γ ss : List Shape}
    {B classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (batchShape B classes))
    (inputs : TensorPack α Γ) (environment : Δ)
    (values : Fin B → Tensor α (ModernGraphScores.scoreShape classes))
    (success : rows graph output inputs environment = .ok values) :
    TorchLean.Tensor.dim values = getIdx (GraphData.eval graph inputs environment) output := by
  obtain ⟨result, checked, selected⟩ :=
    (rows_ok_iff graph output inputs environment values).mp success
  have same := lowerToTapeChecked_eq graph inputs environment result checked
  rw [same, Graph.lowerGraphDataToTape_ctx_eq_eval] at selected
  rw [← selected]
  exact TorchLean.Tensor.dim_unstack _

/-- Each returned row is the corresponding leading-axis slice of the designated
pure output. Reuses `Tensor.unstack_dim`. -/
theorem rows_eq_eval {α Δ : Type} [Storage α] {Γ ss : List Shape} {B classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (batchShape B classes))
    (inputs : TensorPack α Γ) (environment : Δ)
    (values : Fin B → Tensor α (ModernGraphScores.scoreShape classes))
    (success : rows graph output inputs environment = .ok values) :
    values = TorchLean.Tensor.unstack
      (getIdx (GraphData.eval graph inputs environment) output) := by
  rw [← rows_restack_eq_eval graph output inputs environment values success]
  funext row
  exact (TorchLean.Tensor.unstack_dim values row).symm

/-- The same statement through the library's outer-axis equivalence
`Tensor.dimEquiv`. -/
theorem rows_eq_dimEquiv_eval {α Δ : Type} [Storage α] {Γ ss : List Shape}
    {B classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (batchShape B classes))
    (inputs : TensorPack α Γ) (environment : Δ)
    (values : Fin B → Tensor α (ModernGraphScores.scoreShape classes))
    (success : rows graph output inputs environment = .ok values) :
    values = TorchLean.Tensor.dimEquiv B (ModernGraphScores.scoreShape classes)
      (getIdx (GraphData.eval graph inputs environment) output) :=
  rows_eq_eval graph output inputs environment values success

/-- Success holds exactly when checked lowering succeeds and the rows restack
to the designated pure output. -/
theorem rows_ok_iff_eval {α Δ : Type} [Storage α] {Γ ss : List Shape}
    {B classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (batchShape B classes))
    (inputs : TensorPack α Γ) (environment : Δ)
    (values : Fin B → Tensor α (ModernGraphScores.scoreShape classes)) :
    rows graph output inputs environment = .ok values ↔
      (∃ result, lowerToTapeChecked graph inputs environment = .ok result) ∧
        TorchLean.Tensor.dim values =
          getIdx (GraphData.eval graph inputs environment) output := by
  constructor
  · intro success
    obtain ⟨result, checked, _⟩ :=
      (rows_ok_iff graph output inputs environment values).mp success
    exact ⟨⟨result, checked⟩,
      rows_restack_eq_eval graph output inputs environment values success⟩
  · rintro ⟨⟨result, checked⟩, restacked⟩
    refine (rows_ok_iff graph output inputs environment values).mpr
      ⟨result, checked, ?_⟩
    have same := lowerToTapeChecked_eq graph inputs environment result checked
    rw [same, Graph.lowerGraphDataToTape_ctx_eq_eval, ← restacked]
    funext row
    exact TorchLean.Tensor.unstack_dim values row

/-- Coordinate preservation: every score coordinate of every returned row is
the corresponding coordinate of the designated pure output. Uses the
representation lemma `Rep.unstack_apply`. -/
theorem rows_apply_eq_eval {α Δ : Type} [Storage α] {Γ ss : List Shape}
    {B classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (batchShape B classes))
    (inputs : TensorPack α Γ) (environment : Δ)
    (values : Fin B → Tensor α (ModernGraphScores.scoreShape classes))
    (success : rows graph output inputs environment = .ok values)
    (row : Fin B) (coordinate : Spec.Shape.Coord (ModernGraphScores.scoreShape classes)) :
    values row coordinate =
      getIdx (GraphData.eval graph inputs environment) output (row, coordinate) := by
  rw [rows_eq_eval graph output inputs environment values success]
  exact TorchLean.Tensor.Internal.Rep.unstack_apply
    (getIdx (GraphData.eval graph inputs environment) output) row coordinate

/-- Scalar form of coordinate preservation: the score of class `column` in
row `row` is the pure output's entry at `(row, column)`. -/
theorem rows_getScalar_eq_eval {α Δ : Type} [Storage α] {Γ ss : List Shape}
    {B classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (batchShape B classes))
    (inputs : TensorPack α Γ) (environment : Δ)
    (values : Fin B → Tensor α (ModernGraphScores.scoreShape classes))
    (success : rows graph output inputs environment = .ok values)
    (row : Fin B) (column : Fin classes) :
    TorchLean.Tensor.getScalar (values row) column =
      getIdx (GraphData.eval graph inputs environment) output
        (row, column, PUnit.unit) := by
  rw [TorchLean.Tensor.getScalar_eq_apply]
  exact rows_apply_eq_eval graph output inputs environment values success
    row (column, PUnit.unit)

end ModernGraphBatchScores
