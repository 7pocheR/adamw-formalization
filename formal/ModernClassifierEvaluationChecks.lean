import ModernClassifierEvaluation

/-!
Checks for `ModernClassifierEvaluation`. No classifier output is computed
numerically, and no builder or compilation success of the classifier is
assumed.

- **Fixed coefficients.** The coefficient word decodes to exactly `1/2`, by
  kernel evaluation of FloatLib's decoder. Each of the twelve evaluation
  selectors returns the evaluation environment, whose forward and reverse
  tensors are the one-half tensor. The forward value of a selected Shake node
  read through such a selector is the frozen operation with the one-half
  tensor, and it is unchanged when the reverse tensor is replaced.
- **Input order.** The actual `stateThenImage` used by `evaluationInputs`, on
  a state pack of shapes `[2]` and `[3]` and an image of shape `[4]`, gives
  the two state tensors in order followed by the image. Because the three
  shapes are distinct, the indexed pack type already forces this result, so
  the check cannot detect a permutation. The order-preservation content,
  including among equal-shaped state tensors, is the general split theorem
  `evaluationInputs_split`.
- **Failure preservation.** `evaluateBuilt` is the stage that `evaluateBatch`
  applies to the builder's own result. On a one-input graph state with no
  nodes, a nonempty observer array is rejected with its count for every
  output reference, and both an out-of-range output id and an output
  reference of the wrong static shape are rejected at the index stage. The
  same id with the correct shape passes `mkIdx`. These graph states check the
  stage function only; they are not classifier executions. Apart from that
  index conversion, every check here is a failure path: none runs
  `evaluateBuilt` to a successful result. For the classifier itself, builder
  and compilation failures are handled only by the general conditional
  theorems `evaluateBatch_builder_error` and `evaluateBatch_execution_error`;
  no classifier instance of either failure is exhibited here. The
  construction-only success check for one fixture configuration is in
  `ModernClassifierBuildSuccess`.
-/

namespace ModernClassifierEvaluationChecks

open Spec TorchLean TorchLean.Tensor
open Proofs (Idx getIdx)
open Runtime.Autograd.TypedGraph
open ModernClassifierEvaluation

/-! ### Fixed evaluation coefficients -/

/-- The coefficient word is exactly one-half. -/
theorem half_value_check :
    FloatLib.Floats.ExecFloat.Binary.toRat? binary32Half = some (1 / 2) := by
  decide +kernel

/-- Every one of the twelve selectors returns the evaluation environment. -/
theorem selectors_check (B : Nat) :
    (evaluationSelection B).block0 () = evaluationEnvironment _ ∧
      (evaluationSelection B).block1 () = evaluationEnvironment _ ∧
      (evaluationSelection B).block2 () = evaluationEnvironment _ ∧
      (evaluationSelection B).block3 () = evaluationEnvironment _ ∧
      (evaluationSelection B).block4 () = evaluationEnvironment _ ∧
      (evaluationSelection B).block5 () = evaluationEnvironment _ ∧
      (evaluationSelection B).block6 () = evaluationEnvironment _ ∧
      (evaluationSelection B).block7 () = evaluationEnvironment _ ∧
      (evaluationSelection B).block8 () = evaluationEnvironment _ ∧
      (evaluationSelection B).block9 () = evaluationEnvironment _ ∧
      (evaluationSelection B).block10 () = evaluationEnvironment _ ∧
      (evaluationSelection B).block11 () = evaluationEnvironment _ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both coefficient tensors of the evaluation environment are the one-half
tensor. -/
theorem environment_check (s : Shape) :
    (evaluationEnvironment s).alpha = TorchLean.Tensor.full s binary32Half ∧
      (evaluationEnvironment s).beta = TorchLean.Tensor.full s binary32Half :=
  ⟨rfl, rfl⟩

/-- A selected Shake node read through an evaluation selector computes the
frozen forward operation with the one-half tensor. Replacing the reverse
tensor by any other tensor leaves the forward value unchanged. -/
theorem node_forward_check {Γ : List Shape} {s : Shape} (ix iy : Idx Γ s)
    (context : TorchLean.TensorPack Binary32 Γ) (other : TorchLean.Tensor Binary32 s) :
    (ModernShakeSelected.node (fun _ : Unit => evaluationEnvironment s) ix iy).forward
        context () =
      ModernShakeOperation.forward (TorchLean.Tensor.full s binary32Half)
        (getIdx context ix) (getIdx context iy) ∧
    (ModernShakeSelected.node
        (fun _ : Unit =>
          ({ alpha := TorchLean.Tensor.full s binary32Half, beta := other } :
            ModernShakeGraph.Environment Binary32 s)) ix iy).forward context () =
      ModernShakeOperation.forward (TorchLean.Tensor.full s binary32Half)
        (getIdx context ix) (getIdx context iy) :=
  ⟨ModernShakeSelected.node_forward _ ix iy context (),
    ModernShakeSelected.node_forward _ ix iy context ()⟩

/-! ### Input order -/

/-- The binary32 word for one, used only to fill check tensors. -/
private def binary32One : Binary32 :=
  FloatLib.Floats.ExecFloat.Binary.ofNatBits 0x3F800000

/-- State tensors first, in their order, then the image. The three shapes
are distinct, so the indexed type alone forces this order; see
`evaluationInputs_split` for the general statement. -/
theorem state_then_image_check :
    stateThenImage
        (TorchLean.TensorPack.pair (TorchLean.Tensor.full [2] binary32One)
          (TorchLean.Tensor.full [3] binary32One))
        (TorchLean.Tensor.full [4] binary32Half) =
      .cons (TorchLean.Tensor.full [2] binary32One)
        (.cons (TorchLean.Tensor.full [3] binary32One)
          (.cons (TorchLean.Tensor.full [4] binary32Half) .nil)) :=
  rfl

/-! ### Failure preservation in the stage after the builder run -/

/-- One input holding a single ten-score row. -/
private abbrev tinyContext : List Shape := [[1, 10]]

/-- An observer that writes nothing. -/
private def silentObserver : GraphM.BufferUpdate Binary32 :=
  fun _ _ => pure #[]

/-- A graph state over `tinyContext` with no nodes and the given observers. -/
private def tinyGraph (observers : Array (GraphM.BufferUpdate Binary32)) :
    GraphM.StateWith Binary32 Unit tinyContext where
  nodeShapes := []
  data := .nil
  bufferUpdates := observers

/-- One recorded observer is rejected with its count, for every output
reference and input pack, before index conversion or execution. -/
theorem observer_rejection_check (output : GraphM.Var [1, 10])
    (inputs : TorchLean.TensorPack Binary32 tinyContext) :
    evaluateBuilt (tinyGraph #[silentObserver]) output inputs = .error (.observers 1) :=
  evaluateBuilt_observers (tinyGraph #[silentObserver]) output inputs
    (by first | decide | simp [tinyGraph])

/-- The correctly typed reference to the input passes `mkIdx`. -/
theorem valid_output_index_check :
    GraphM.mkIdx (Γ := tinyContext) [] ({ id := 0 } : GraphM.Var [1, 10]) =
      .ok ⟨⟨0, by decide⟩, rfl⟩ := by
  first
    | rfl
    | (simp [GraphM.mkIdx, GraphM.ctxLen]; done)

/-- An out-of-range output id is rejected at the index stage. -/
theorem invalid_output_id_check (inputs : TorchLean.TensorPack Binary32 tinyContext) :
    ∃ message, evaluateBuilt (tinyGraph #[]) ({ id := 7 } : GraphM.Var [1, 10]) inputs =
      .error (.outputIndex message) :=
  ⟨_, evaluateBuilt_index_error (tinyGraph #[]) ({ id := 7 } : GraphM.Var [1, 10]) inputs
    _ rfl rfl⟩

/-- The same id as in `valid_output_index_check`, with a static shape that
differs from the context entry, is rejected at the index stage. -/
theorem output_shape_mismatch_check (inputs : TorchLean.TensorPack Binary32 tinyContext) :
    ∃ message, evaluateBuilt (tinyGraph #[]) ({ id := 0 } : GraphM.Var [2, 10]) inputs =
      .error (.outputIndex message) :=
  ⟨_, evaluateBuilt_index_error (tinyGraph #[]) ({ id := 0 } : GraphM.Var [2, 10]) inputs
    _ rfl rfl⟩

end ModernClassifierEvaluationChecks
