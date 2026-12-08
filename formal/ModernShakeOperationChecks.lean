import ModernShakeOperation
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
Exact-real and shape checks for the local tape operation. These are proof
examples, not assertions about native floating-point execution.
-/

namespace ModernShakeOperationChecks

open Spec TorchLean TorchLean.Tensor ModernShakeOperation

noncomputable section

/-- Two ordinary runtime leaves, including distinct gradient flags. -/
def scalarLeaves (x y : ℝ) : Runtime.Autograd.Tape ℝ :=
  let first := Runtime.Autograd.Tape.leaf
    (Runtime.Autograd.Tape.empty : Runtime.Autograd.Tape ℝ)
    (Tensor.scalar x) (requiresGrad := true)
  (Runtime.Autograd.Tape.leaf first.1 (Tensor.scalar y)
    (requiresGrad := false)).1

theorem scalar_parent_lookups (x y : ℝ) :
    Runtime.Autograd.Tape.requireValue (s := .scalar) (scalarLeaves x y) 0 =
      .ok (Tensor.scalar x) ∧
    Runtime.Autograd.Tape.requireValue (s := .scalar) (scalarLeaves x y) 1 =
      .ok (Tensor.scalar y) := by
  constructor <;>
    simp [scalarLeaves, Runtime.Autograd.Tape.requireValue,
      Runtime.Autograd.Tape.getValue?, Runtime.Autograd.Tape.getNode?,
      Runtime.Autograd.Tape.leaf, Runtime.Autograd.Tape.addNode,
      Runtime.Autograd.Tape.empty]

/-- The scalar forward result is constant in the first branch when alpha is
zero. Its mathematical derivative in that branch is therefore zero. -/
def scalarForward (y x : ℝ) : ℝ :=
  (forward (Tensor.scalar (0 : ℝ)) (Tensor.scalar x)
    (Tensor.scalar y)).item

theorem scalarForward_constant (y x : ℝ) : scalarForward y x = y := by
  simp [scalarForward, forward, complement, addSpec, mulSpec]

theorem scalarForward_deriv (y x : ℝ) : deriv (scalarForward y) x = 0 := by
  have hf : scalarForward y = fun _ : ℝ => y :=
    funext (scalarForward_constant y)
  rw [hf]
  exact (hasDerivAt_const x y).deriv

/-- At alpha = 0, beta = 1/2, the actual new runtime node returns first-branch
cotangent 1/2, while the derivative of its forward map in that branch is zero.
The stored node, and not a separately written backward formula, is observed. -/
theorem actual_scalar_backward_differs_from_derivative (x y : ℝ) :
    let t := scalarLeaves x y
    let alpha := Tensor.scalar (0 : ℝ)
    let beta := Tensor.scalar ((1 : ℝ) / 2)
    let node := recordedNode t 0 1 alpha beta (Tensor.scalar x) (Tensor.scalar y)
    let result := t.addNode node
    run t 0 1 alpha beta = .ok result ∧
      result.1.getNode? result.2 = some node ∧
      node.requiresGrad = true ∧
      (0 : ℝ) ≤ alpha.item ∧ alpha.item < 1 ∧
      (0 : ℝ) ≤ beta.item ∧ beta.item < 1 ∧
      node.backward (SomeTensor.ofTensor (Tensor.scalar (1 : ℝ))) =
        .ok #[(0, SomeTensor.ofTensor (Tensor.scalar ((1 : ℝ) / 2))),
              (1, SomeTensor.ofTensor (Tensor.scalar ((1 : ℝ) / 2)))] ∧
      deriv (scalarForward y) x = 0 ∧
      ((1 : ℝ) / 2) ≠ deriv (scalarForward y) x := by
  dsimp
  have hp := scalar_parent_lookups x y
  have h := run_observed (scalarLeaves x y) 0 1
    (Tensor.scalar (0 : ℝ)) (Tensor.scalar ((1 : ℝ) / 2))
    (Tensor.scalar x) (Tensor.scalar y) hp.1 hp.2
  dsimp at h
  rcases h with ⟨hr, _, _, hn, _, _, hg, _, hb⟩
  refine ⟨hr, hn, ?_, ?_, ?_, ?_, ?_, ?_, scalarForward_deriv y x, ?_⟩
  · simpa [scalarLeaves, Runtime.Autograd.Tape.getNode?,
      Runtime.Autograd.Tape.leaf, Runtime.Autograd.Tape.addNode,
      Runtime.Autograd.Tape.empty] using hg
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have hback := hb (Tensor.scalar (1 : ℝ))
    norm_num [branchCotangents, complement, mulSpec] at hback
    simpa using hback
  · norm_num [scalarForward_deriv y x]

/-- The first invalid id is a runtime error. -/
theorem invalid_first_id :
    run (Runtime.Autograd.Tape.empty : Runtime.Autograd.Tape ℝ) 0 1
      (Tensor.scalar (0 : ℝ)) (Tensor.scalar (1 : ℝ)) =
        .error "autograd: invalid node id" := by
  rfl

/-- The second id is checked even after the first parent was found. -/
theorem invalid_second_id (x : ℝ) :
    let t := (Runtime.Autograd.Tape.leaf
      (Runtime.Autograd.Tape.empty : Runtime.Autograd.Tape ℝ)
      (Tensor.scalar x)).1
    run t 0 1 (Tensor.scalar (0 : ℝ)) (Tensor.scalar (1 : ℝ)) =
      .error "autograd: invalid node id" := by
  rfl

/-- A valid scalar parent cannot be read as a one-entry vector branch. -/
theorem wrong_input_shape (x : ℝ) :
    let t := (Runtime.Autograd.Tape.leaf
      (Runtime.Autograd.Tape.empty : Runtime.Autograd.Tape ℝ)
      (Tensor.scalar x)).1
    run t 0 0 (Tensor.full [1] (0 : ℝ))
      (Tensor.full [1] (1 : ℝ)) =
        .error "autograd: shape mismatch" := by
  rfl

/-- The second parent is also checked against the branch shape. -/
theorem wrong_second_shape (x : ℝ) :
    let first := Runtime.Autograd.Tape.leaf
      (Runtime.Autograd.Tape.empty : Runtime.Autograd.Tape ℝ)
      (Tensor.scalar x)
    let t := (Runtime.Autograd.Tape.leaf first.1
      (Tensor.full [1] (2 : ℝ))).1
    run t 0 1 (Tensor.scalar (0 : ℝ)) (Tensor.scalar (1 : ℝ)) =
      .error "autograd: shape mismatch" := by
  rfl

/-- The stored closure of a successfully constructed node rejects a vector
seed when the branches are scalar. -/
theorem wrong_upstream_shape (x y : ℝ) :
    let t := scalarLeaves x y
    let node := recordedNode t 0 1 (Tensor.scalar (0 : ℝ))
      (Tensor.scalar (1 : ℝ)) (Tensor.scalar x) (Tensor.scalar y)
    run t 0 1 (Tensor.scalar (0 : ℝ)) (Tensor.scalar (1 : ℝ)) =
      .ok (t.addNode node) ∧
    (t.addNode node).1.getNode? (t.addNode node).2 = some node ∧
      node.backward (SomeTensor.ofTensor (Tensor.full [1] (1 : ℝ))) =
          .error "autograd: upstream gradient shape mismatch" := by
  dsimp
  exact run_wrong_upstream (scalarLeaves x y) 0 1
    (Tensor.scalar (0 : ℝ)) (Tensor.scalar (1 : ℝ))
    (Tensor.scalar x) (Tensor.scalar y)
    (SomeTensor.ofTensor (Tensor.full [1] (1 : ℝ)))
    (scalar_parent_lookups x y).1 (scalar_parent_lookups x y).2
    (by decide)

#check ModernShakeOperation.run
#check ModernShakeOperation.run_success
#check ModernShakeOperation.run_observed
#check ModernShakeOperation.run_first_error
#check ModernShakeOperation.run_second_error
#check ModernShakeOperation.recordedNode_wrong_upstream
#check ModernShakeOperation.run_wrong_upstream
#print axioms ModernShakeOperation.run_success
#print axioms ModernShakeOperation.run_observed
#print axioms ModernShakeOperationChecks.actual_scalar_backward_differs_from_derivative
#print axioms ModernShakeOperationChecks.invalid_first_id
#print axioms ModernShakeOperationChecks.invalid_second_id
#print axioms ModernShakeOperationChecks.wrong_input_shape
#print axioms ModernShakeOperationChecks.wrong_second_shape
#print axioms ModernShakeOperationChecks.wrong_upstream_shape

end

end ModernShakeOperationChecks
