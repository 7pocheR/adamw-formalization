import NN.Runtime.Autograd.TypedGraph.Core

/-!
Read classification scores from the selected output of actual checked graph
execution. This does not designate a particular architecture or certify native
kernels. It supplies the graph-to-score composition used by Top1 evaluation;
the application must instantiate the graph, inputs and execution environment.
Validation failures remain failures, not misclassifications or omitted rows.
-/

namespace ModernGraphScores

open Spec TorchLean
open Proofs (Idx getIdx)
open Proofs.Autograd.Algebra
open Runtime.Autograd.TypedGraph

/-- One score for each class, in the graph's zero-based class order. -/
abbrev scoreShape (classes : Nat) : Shape := .dim classes .scalar

/-- Invoke the pinned checked runtime, then read its actual saved output. -/
def scores {α Δ : Type} [Storage α] {Γ ss : List Shape} {classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (scoreShape classes))
    (inputs : TensorPack α Γ) (environment : Δ) :
    Except String (Tensor α (scoreShape classes)) := do
  let result ← lowerToTapeChecked graph inputs environment
  pure (getIdx result.2 output)

/-- The original error is preserved before classification is attempted. -/
theorem scores_error {α Δ : Type} [Storage α] {Γ ss : List Shape} {classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (scoreShape classes))
    (inputs : TensorPack α Γ) (environment : Δ) (message : String)
    (failed : lowerToTapeChecked graph inputs environment = .error message) :
    scores graph output inputs environment = .error message := by
  simp [scores, failed]

/-- Success characterizes the actual runtime result and selected score tensor.
The premise is an execution equation, not an assumed model equivalence. -/
theorem scores_ok_iff {α Δ : Type} [Storage α] {Γ ss : List Shape} {classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (scoreShape classes))
    (inputs : TensorPack α Γ) (environment : Δ)
    (value : Tensor α (scoreShape classes)) :
    scores graph output inputs environment = .ok value ↔
      ∃ result, lowerToTapeChecked graph inputs environment = .ok result ∧
        getIdx result.2 output = value := by
  cases h : lowerToTapeChecked graph inputs environment with
  | error message => simp [scores, h]
  | ok result => simp [scores, h]

/-- Successful runtime evaluation has the same output as the independent pure
evaluation of that very graph. Reuses the library's checked-lowering theorem. -/
theorem scores_eq_eval {α Δ : Type} [Storage α] {Γ ss : List Shape} {classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (scoreShape classes))
    (inputs : TensorPack α Γ) (environment : Δ)
    (value : Tensor α (scoreShape classes))
    (success : scores graph output inputs environment = .ok value) :
    value = getIdx (GraphData.eval graph inputs environment) output := by
  obtain ⟨result, checked, selected⟩ :=
    (scores_ok_iff graph output inputs environment value).mp success
  have same := lowerToTapeChecked_eq graph inputs environment result checked
  rw [same, Graph.lowerGraphDataToTape_ctx_eq_eval] at selected
  exact selected.symm

/-- An invalid graph execution cannot be converted to a successful score row. -/
theorem error_not_success {α Δ : Type} [Storage α] {Γ ss : List Shape} {classes : Nat}
    (graph : GraphData α Δ Γ ss) (output : Idx (Γ ++ ss) (scoreShape classes))
    (inputs : TensorPack α Γ) (environment : Δ) (message : String)
    (failed : lowerToTapeChecked graph inputs environment = .error message)
    (value : Tensor α (scoreShape classes)) :
    scores graph output inputs environment ≠ .ok value := by
  rw [scores_error graph output inputs environment message failed]
  intro impossible
  cases impossible

end ModernGraphScores
