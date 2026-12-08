import ModernShakeGraph

/-!
Checks for the typed application path. The real-valued simplification below is
separate from the generic ordered result; it uses additive identity laws that
are unavailable for a generic machine carrier.
-/

namespace ModernShakeGraphChecks

open Spec TorchLean TorchLean.Tensor
open Proofs.Autograd.Algebra
open Runtime.Autograd.TypedGraph
open ModernShakeGraph

noncomputable section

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

/-- For exact reals, the actual lowered dense reverse and shape recovery return
the prescribed branch contributions, including the final output seed. -/
theorem sweep_real_branches {s : Shape} (x y : Tensor ℝ s)
    (env : Environment ℝ s) (seed : Tensor ℝ s) :
    sweep x y env seed =
      .ok (.cons (ModernShakeOperation.branchCotangents env.beta seed).1
        (.cons (ModernShakeOperation.branchCotangents env.beta seed).2
          (.cons seed .nil))) := by
  simpa only [zero_add_tensor, add_zero_tensor] using
    (sweep_ordered x y env seed)

/-- The same builder graph receives a new environment on each call. -/
def envZero : Environment ℝ .scalar :=
  ⟨Tensor.scalar 0, Tensor.scalar (1 / 2)⟩

def envOne : Environment ℝ .scalar :=
  ⟨Tensor.scalar 1, Tensor.scalar 0⟩

/-- With fixed input values, two calls produce different forward outputs; the
first call has alpha different from beta. -/
theorem environment_changes_forward :
    (GraphData.eval (graph ℝ .scalar)
      (inputs (Tensor.scalar (0 : ℝ)) (Tensor.scalar (1 : ℝ))) envZero).tail.tail.head.item = 1 ∧
    (GraphData.eval (graph ℝ .scalar)
      (inputs (Tensor.scalar (0 : ℝ)) (Tensor.scalar (1 : ℝ))) envOne).tail.tail.head.item = 0 ∧
    envZero.alpha.item ≠ envZero.beta.item := by
  constructor
  · rw [graph_output]
    norm_num [envZero, ModernShakeOperation.forward,
      ModernShakeOperation.complement, addSpec, mulSpec]
  constructor
  · rw [graph_output]
    norm_num [envOne, ModernShakeOperation.forward,
      ModernShakeOperation.complement, addSpec, mulSpec]
  · norm_num [envZero]

/-- The different beta values also reach the recovered reverse result. The
first branch gradient is one half in the first call and zero in the second. -/
theorem environment_changes_reverse :
    (sweep (Tensor.scalar (0 : ℝ)) (Tensor.scalar (1 : ℝ))
      envZero (Tensor.scalar (1 : ℝ))).map (fun gradients => gradients.head.item) =
        .ok (1 / 2 : ℝ) ∧
    (sweep (Tensor.scalar (0 : ℝ)) (Tensor.scalar (1 : ℝ))
      envOne (Tensor.scalar (1 : ℝ))).map (fun gradients => gradients.head.item) =
        .ok (0 : ℝ) := by
  constructor
  · rw [sweep_real_branches]
    simp only [Except.map, TensorPack.head,
      ModernShakeOperation.branchCotangents, mulSpec,
      toScalar_map2Spec, Tensor.item_scalar]
    norm_num [envZero]
  · rw [sweep_real_branches]
    simp only [Except.map, TensorPack.head,
      ModernShakeOperation.branchCotangents, mulSpec,
      toScalar_map2Spec, Tensor.item_scalar]
    norm_num [envOne]

/-- Bounds checking rejects an absent second parent before pushing a node. -/
theorem invalid_builder_id :
    GraphM.run (append (α := ℝ) (Γ := [Shape.scalar, Shape.scalar])
      ({ id := 0 } : GraphM.Var .scalar)
      ({ id := 2 } : GraphM.Var .scalar)) =
      .error "typed GraphM: invalid id=2 for ctxLen=2" := by
  rfl

/-- Shape checking rejects the second id even though it is within bounds. -/
theorem invalid_builder_shape :
    ∃ message : String,
      GraphM.run (append (α := ℝ) (Γ := [Shape.scalar, .dim 1 .scalar])
        ({ id := 0 } : GraphM.Var .scalar)
        ({ id := 1 } : GraphM.Var .scalar)) = .error message := by
  refine ⟨s!"typed GraphM: shape mismatch at id={1}: expected {Shape.pretty Shape.scalar}, got {Shape.pretty (.dim 1 .scalar)}", ?_⟩
  rfl

#check ModernShakeGraph.node_forward_at
#check ModernShakeGraph.node_jvp_at
#check ModernShakeGraph.node_vjp
#check ModernShakeGraph.node_repeated_parent
#check ModernShakeGraph.append_eq_appendDo
#check ModernShakeGraph.append_success
#check ModernShakeGraph.append_first_error
#check ModernShakeGraph.append_second_error
#check ModernShakeGraph.builder_graph
#check ModernShakeGraph.graph_output
#check ModernShakeGraph.graph_jvp_output
#check ModernShakeGraph.lowered_forward
#check ModernShakeGraph.checked_lowered
#check ModernShakeGraph.sweep_eq
#check ModernShakeGraph.sweep_ordered

#print axioms ModernShakeGraph.append_eq_appendDo
#print axioms ModernShakeGraph.builder_graph
#print axioms ModernShakeGraph.checked_lowered
#print axioms ModernShakeGraph.sweep_eq
#print axioms ModernShakeGraph.sweep_ordered
#print axioms ModernShakeGraphChecks.sweep_real_branches
#print axioms ModernShakeGraphChecks.environment_changes_forward
#print axioms ModernShakeGraphChecks.environment_changes_reverse
#print axioms ModernShakeGraphChecks.invalid_builder_id
#print axioms ModernShakeGraphChecks.invalid_builder_shape

end

end ModernShakeGraphChecks
