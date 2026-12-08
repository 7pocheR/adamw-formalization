import ModernShakeSelected

/-!
Exact-real checks for a two-node sequential graph. These calculations inspect
the selected graph's forward value and prescribed reverse program; they do not
assert that the latter is the derivative of the former.
-/

noncomputable section

namespace ModernShakeSelectedChecks

open Spec TorchLean TorchLean.Tensor
open Runtime.Autograd.TypedGraph
open ModernShakeSelected

private theorem zero_add_tensor {s : Shape} (v : Tensor ℝ s) :
    addSpec (Tensor.full s (0 : ℝ)) v = v := by
  apply TorchLean.Tensor.Internal.Rep.ext
  intro i
  simp [addSpec]

private theorem add_zero_tensor {s : Shape} (v : Tensor ℝ s) :
    addSpec v (Tensor.full s (0 : ℝ)) = v := by
  apply TorchLean.Tensor.Internal.Rep.ext
  intro i
  simp [addSpec]

/-- Real additive identities simplify the generic ordered reverse result.
This statement still uses the actual checked lowering and dense reverse pass. -/
theorem sweep_real {s : Shape} (x y : Tensor ℝ s)
    (env : PairEnvironment ℝ s) (seed : Tensor ℝ s) :
    let later := ModernShakeOperation.branchCotangents env.second.beta seed
    let earlier := ModernShakeOperation.branchCotangents env.first.beta later.1
    sweep x y env seed =
      .ok (.cons earlier.1
        (.cons (addSpec later.2 earlier.2)
          (.cons later.1 (.cons seed .nil)))) := by
  simpa only [zero_add_tensor, add_zero_tensor] using
    (sweep_ordered x y env seed)

def selectedEnv : PairEnvironment ℝ .scalar :=
  { first := ⟨Tensor.scalar 1, Tensor.scalar (1 / 2)⟩
    second := ⟨Tensor.scalar (1 / 2), Tensor.scalar (1 / 4)⟩ }

/-- A comparison environment supplies the first node's pair to both fields. -/
def repeatedEnv : PairEnvironment ℝ .scalar :=
  { first := selectedEnv.first, second := selectedEnv.first }

/-- Both selectors read different values, and alpha and beta are distinct
within each selected pair. -/
theorem coefficients_distinct :
    selectedEnv.first.alpha.item ≠ selectedEnv.second.alpha.item ∧
    selectedEnv.first.beta.item ≠ selectedEnv.second.beta.item ∧
    selectedEnv.first.alpha.item ≠ selectedEnv.first.beta.item ∧
    selectedEnv.second.alpha.item ≠ selectedEnv.second.beta.item := by
  norm_num [selectedEnv]

/-- The second selector changes the actual two-node forward result with the
same inputs and first-node coefficients. -/
theorem selected_forward :
    (Proofs.Autograd.Algebra.GraphData.eval (graph ℝ .scalar)
      (ModernShakeGraph.inputs (Tensor.scalar (2 : ℝ)) (Tensor.scalar (0 : ℝ)))
      selectedEnv).tail.tail.tail.head.item = 1 ∧
    (Proofs.Autograd.Algebra.GraphData.eval (graph ℝ .scalar)
      (ModernShakeGraph.inputs (Tensor.scalar (2 : ℝ)) (Tensor.scalar (0 : ℝ)))
      repeatedEnv).tail.tail.tail.head.item = 2 := by
  constructor
  · rw [graph_output]
    norm_num [selectedEnv, ModernShakeOperation.forward,
      ModernShakeOperation.complement, addSpec, mulSpec]
  · rw [graph_output]
    norm_num [repeatedEnv, selectedEnv, ModernShakeOperation.forward,
      ModernShakeOperation.complement, addSpec, mulSpec]

/-- The second beta tensor changes the recovered first-input cotangent. -/
theorem selected_reverse :
    (sweep (Tensor.scalar (2 : ℝ)) (Tensor.scalar (0 : ℝ))
      selectedEnv (Tensor.scalar (1 : ℝ))).map
        (fun gradients => gradients.head.item) = .ok (1 / 8 : ℝ) ∧
    (sweep (Tensor.scalar (2 : ℝ)) (Tensor.scalar (0 : ℝ))
      repeatedEnv (Tensor.scalar (1 : ℝ))).map
        (fun gradients => gradients.head.item) = .ok (1 / 4 : ℝ) := by
  constructor
  · rw [sweep_real]
    simp only [Except.map, TorchLean.TensorPack.head,
      ModernShakeOperation.branchCotangents, mulSpec,
      toScalar_map2Spec, Tensor.item_scalar]
    norm_num [selectedEnv]
  · rw [sweep_real]
    simp only [Except.map, TorchLean.TensorPack.head,
      ModernShakeOperation.branchCotangents, mulSpec,
      toScalar_map2Spec, Tensor.item_scalar]
    norm_num [repeatedEnv, selectedEnv]

/-- Invalid first and second parent IDs preserve their respective errors. -/
theorem invalid_first_id :
    GraphM.run (append (selectFirst (α := ℝ) (s := .scalar))
      ({ id := 2 } : GraphM.Var .scalar)
      ({ id := 1 } : GraphM.Var .scalar)
      (Γ := [Shape.scalar, Shape.scalar])) =
      .error "typed GraphM: invalid id=2 for ctxLen=2" := by
  rfl

theorem invalid_second_id :
    GraphM.run (append (selectFirst (α := ℝ) (s := .scalar))
      ({ id := 0 } : GraphM.Var .scalar)
      ({ id := 2 } : GraphM.Var .scalar)
      (Γ := [Shape.scalar, Shape.scalar])) =
      .error "typed GraphM: invalid id=2 for ctxLen=2" := by
  rfl

theorem invalid_second_shape :
    ∃ message : String,
      GraphM.run (append (selectFirst (α := ℝ) (s := .scalar))
        ({ id := 0 } : GraphM.Var .scalar)
        ({ id := 1 } : GraphM.Var .scalar)
        (Γ := [Shape.scalar, .dim 1 .scalar])) = .error message := by
  refine ⟨s!"typed GraphM: shape mismatch at id={1}: expected {Shape.pretty Shape.scalar}, got {Shape.pretty (.dim 1 .scalar)}", ?_⟩
  rfl

#check ModernShakeSelected.node_forward
#check ModernShakeSelected.node_jvp
#check ModernShakeSelected.node_vjp
#check ModernShakeSelected.append_success
#check ModernShakeSelected.append_first_error
#check ModernShakeSelected.append_second_error
#check ModernShakeSelected.builder_graph
#check ModernShakeSelected.graph_output
#check ModernShakeSelected.graph_jvp_output
#check ModernShakeSelected.lowered_forward
#check ModernShakeSelected.checked_lowered
#check ModernShakeSelected.sweep_eq
#check ModernShakeSelected.sweep_ordered

end ModernShakeSelectedChecks
