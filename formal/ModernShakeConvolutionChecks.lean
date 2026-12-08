import ModernShakeConvolution

/-!
Finite checks for `ModernShakeConvolution.branch` at the retained geometries:

- 32x32 at stride one, channels 16 → 64;
- 32x32 to 16x16 at stride two, channels 64 → 128.

The following are test values for these checks only, not an experiment
protocol:

- batch size 2;
- seeds 0 and 1;
- the library's uniform `[-0.1, 0.1]` scheme;
- momentum 0.1;
- epsilon `1e-5`.

The uniform scheme is not the historical `normal(0, sqrt(2/n))` initializer.
-/

namespace ModernShakeConvolutionChecks

open Spec TorchLean TorchLean.Tensor
open ModernShakeConvolution

/-- Every axis of the kernel has extent 3. -/
theorem kernel3_eq : kernel3 = Tensor.full [2] 3 := by
  apply Tensor.ext_vector
  intro i
  simp [kernel3]

/-- The kernel extents, as they appear in `conv`'s weight shape. -/
theorem kernel3_shape : kernel3.to Shape = [3, 3] := by
  rw [kernel3_eq]
  first
    | simp [Spec.Shape.ofList, List.replicate]
      done
    | rfl

/-- 32x32 at stride one stays 32x32. -/
theorem mid_32_stride1 : midSpatial (Tensor.full [2] 32) 1 = Tensor.full [2] 32 := by
  apply Tensor.ext_vector
  intro i
  simp [midSpatial, Spec.convOutSpatial, kernel3, strideOf, pad1,
    Spec.Shape.slidingWindowOutDim]

/-- 32x32 at stride two becomes 16x16. -/
theorem mid_32_stride2 : midSpatial (Tensor.full [2] 32) 2 = Tensor.full [2] 16 := by
  apply Tensor.ext_vector
  intro i
  simp [midSpatial, Spec.convOutSpatial, kernel3, strideOf, pad1,
    Spec.Shape.slidingWindowOutDim]

/-- Wrong-stride discrimination: stride one does not produce the 16x16 grid. -/
theorem stride1_not_16 : midSpatial (Tensor.full [2] 32) 1 ≠ Tensor.full [2] 16 := by
  rw [mid_32_stride1]
  intro h
  have h0 := congrArg (fun t => Tensor.getScalar t 0) h
  simp at h0

/-- Wrong-stride discrimination: stride two does not keep the 32x32 grid. -/
theorem stride2_not_32 : midSpatial (Tensor.full [2] 32) 2 ≠ Tensor.full [2] 32 := by
  rw [mid_32_stride2]
  intro h
  have h0 := congrArg (fun t => Tensor.getScalar t 0) h
  simp at h0

/-- The second convolution keeps each first-convolution grid. -/
theorem out_32_stride1 : outSpatial (Tensor.full [2] 32) 1 = Tensor.full [2] 32 := by
  rw [outSpatial_eq, mid_32_stride1]

theorem out_32_stride2 : outSpatial (Tensor.full [2] 32) 2 = Tensor.full [2] 16 := by
  rw [outSpatial_eq, mid_32_stride2]

/-! ### Positivity hypotheses discharged for the retained geometries -/

/-- The library-typed spatial extent of the 32x32 grid. -/
private theorem full32_toShape : (Tensor.full [2] 32).to Shape = [32, 32] := by
  rfl

/-- The library-typed spatial extent of the 16x16 grid. -/
private theorem full16_toShape : (Tensor.full [2] 16).to Shape = [16, 16] := by
  rfl

theorem wf_stride1_mid : (midShape 2 64 (Tensor.full [2] 32) 1).wellFormed := by
  show (Shape.dim 2 (Shape.dim 64
    ((midSpatial (Tensor.full [2] 32) 1).to Shape))).wellFormed
  rw [mid_32_stride1, full32_toShape]
  simp [Spec.Shape.wellFormed]

theorem wf_stride1_out : (outShape 2 64 (Tensor.full [2] 32) 1).wellFormed := by
  show (Shape.dim 2 (Shape.dim 64
    ((outSpatial (Tensor.full [2] 32) 1).to Shape))).wellFormed
  rw [out_32_stride1, full32_toShape]
  simp [Spec.Shape.wellFormed]

theorem wf_stride2_mid : (midShape 2 128 (Tensor.full [2] 32) 2).wellFormed := by
  show (Shape.dim 2 (Shape.dim 128
    ((midSpatial (Tensor.full [2] 32) 2).to Shape))).wellFormed
  rw [mid_32_stride2, full16_toShape]
  simp [Spec.Shape.wellFormed]

theorem wf_stride2_out : (outShape 2 128 (Tensor.full [2] 32) 2).wellFormed := by
  show (Shape.dim 2 (Shape.dim 128
    ((outSpatial (Tensor.full [2] 32) 2).to Shape))).wellFormed
  rw [out_32_stride2, full16_toShape]
  simp [Spec.Shape.wellFormed]

/-! ### The two concrete branches -/

/-- Stride one, channels 16 → 64, 32x32. -/
def stride1Branch :
    Runtime.Autograd.Model.Layers.Seq (inputShape 2 16 (Tensor.full [2] 32))
      (outShape 2 64 (Tensor.full [2] 32) 1) :=
  branch 2 16 64 (Tensor.full [2] 32) 1 0 1
    (.uniform (-0.1) 0.1) (.uniform (-0.1) 0.1) 0.1 0.1 1e-5 1e-5
    wf_stride1_mid wf_stride1_out

/-- Stride two, channels 64 → 128, 32x32 → 16x16. -/
def stride2Branch :
    Runtime.Autograd.Model.Layers.Seq (inputShape 2 64 (Tensor.full [2] 32))
      (outShape 2 128 (Tensor.full [2] 32) 2) :=
  branch 2 64 128 (Tensor.full [2] 32) 2 0 1
    (.uniform (-0.1) 0.1) (.uniform (-0.1) 0.1) 0.1 0.1 1e-5 1e-5
    wf_stride2_mid wf_stride2_out

theorem stride1_shapes :
    inputShape 2 16 (Tensor.full [2] 32) = [2, 16, 32, 32] ∧
    outShape 2 64 (Tensor.full [2] 32) 1 = [2, 64, 32, 32] := by
  constructor
  · show (((Tensor.full [2] 32).to Shape).prependDim 16).prependDim 2 = [2, 16, 32, 32]
    rw [full32_toShape] <;> rfl
  · show Shape.dim 2 (Shape.dim 64
      ((outSpatial (Tensor.full [2] 32) 1).to Shape)) = [2, 64, 32, 32]
    rw [out_32_stride1, full32_toShape] <;> rfl

theorem stride2_shapes :
    inputShape 2 64 (Tensor.full [2] 32) = [2, 64, 32, 32] ∧
    outShape 2 128 (Tensor.full [2] 32) 2 = [2, 128, 16, 16] := by
  constructor
  · show (((Tensor.full [2] 32).to Shape).prependDim 64).prependDim 2 = [2, 64, 32, 32]
    rw [full32_toShape] <;> rfl
  · show Shape.dim 2 (Shape.dim 128
      ((outSpatial (Tensor.full [2] 32) 2).to Shape)) = [2, 128, 16, 16]
    rw [out_32_stride2, full16_toShape] <;> rfl

/-- Concrete state order for the stride-two branch. The two convolution
weights are `[128, 64, 3, 3]` and `[128, 128, 3, 3]`. Each normalization keeps
scale, bias, running mean, running variance and the scalar momentum in
state. -/
theorem stride2_stateShapes :
    Runtime.Autograd.Model.Layers.Seq.stateShapes stride2Branch =
      [[128, 64, 3, 3], [128], [128], [128], [128], [128], [],
        [128, 128, 3, 3], [128], [128], [128], [128], [128], []] := by
  unfold stride2Branch
  rw [branch_stateShapes, kernel3_shape] <;> rfl

/-- Changed state assignment: swapping the two convolution weight shapes in the
state order would not match the branch. The first weight reads 64 input
channels and the second reads 128. -/
theorem stride2_weight_order_discriminates :
    Runtime.Autograd.Model.Layers.Seq.stateShapes stride2Branch ≠
      [[128, 128, 3, 3], [128], [128], [128], [128], [128], [],
        [128, 64, 3, 3], [128], [128], [128], [128], [128], []] := by
  rw [stride2_stateShapes]
  decide

/-- Gradient flags for both concrete branches, from the general theorem. -/
theorem concrete_requiresGrad :
    Runtime.Autograd.Model.Layers.Seq.requiresGrad stride1Branch =
      #[true, true, true, true, false, false, false,
        true, true, true, true, false, false, false] ∧
    Runtime.Autograd.Model.Layers.Seq.requiresGrad stride2Branch =
      #[true, true, true, true, false, false, false,
        true, true, true, true, false, false, false] :=
  ⟨branch_requiresGrad _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    branch_requiresGrad _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

/-! ### Actual forward construction in the typed-graph builder -/

/-- Consecutive typed graph references `start, start + 1, …`, one for each
listed shape. -/
def refsFrom : (ss : List Shape) → Nat →
    Runtime.Autograd.Torch.RefList Runtime.Autograd.TypedGraph.GraphM.Var ss
  | [], _ => .nil
  | _ :: ss, start => .cons { id := start } (refsFrom ss (start + 1))

/-- Graph inputs for the stride-two branch: its 14 state tensors (ids 0–13),
then the input (id 14). -/
abbrev Γ₂ : List Shape :=
  Runtime.Autograd.Model.Layers.Seq.stateShapes stride2Branch ++
    [inputShape 2 64 (Tensor.full [2] 32)]

/-- Invalid input reference. The actual `Seq.forwardState` of the concrete
branch, run through `ModernShakeBranches.runBranch` with the state references
0–13, receives input id 99. The first layer's `GraphM.relu` index check fails,
and the error is returned unchanged; no later layer runs. -/
theorem stride2_invalid_input (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode) :
    Runtime.Autograd.TypedGraph.GraphM.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂) stride2Branch mode
          (refsFrom _ 0)
          ({ id := 99 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (inputShape 2 64 (Tensor.full [2] 32)))) =
      .error "typed GraphM: invalid id=99 for ctxLen=15" := by
  cases mode <;> rfl

/-! ### The first construction prefix: ReLU, then the first convolution -/

/-- The first two layers of `stride2Branch`: library `relu`, then the first library
convolution (64 → 128, 3x3, stride two, padding one, seed 0, uniform `[-0.1, 0.1]`). -/
private def stride2Prefix :
    Runtime.Autograd.Model.Layers.Seq (inputShape 2 64 (Tensor.full [2] 32))
      (midShape 2 128 (Tensor.full [2] 32) 2) :=
  Runtime.Autograd.Model.Layers.Seq.cons Runtime.Autograd.Model.Layers.relu
    (Runtime.Autograd.Model.Layers.Seq.cons
      (firstConv 2 64 128 (Tensor.full [2] 32) 2 0 (.uniform (-0.1) 0.1))
      (Runtime.Autograd.Model.Layers.Seq.id _))

/-- The remaining four layers of `stride2Branch`. -/
private def stride2Suffix :
    Runtime.Autograd.Model.Layers.Seq (midShape 2 128 (Tensor.full [2] 32) 2)
      (outShape 2 128 (Tensor.full [2] 32) 2) :=
  Runtime.Autograd.Model.Layers.Seq.cons
    (firstNorm 2 128 (Tensor.full [2] 32) 2 wf_stride2_mid 0.1 1e-5)
    (Runtime.Autograd.Model.Layers.Seq.cons Runtime.Autograd.Model.Layers.relu
      (Runtime.Autograd.Model.Layers.Seq.cons
        (secondConv 2 128 (Tensor.full [2] 32) 2 1 (.uniform (-0.1) 0.1))
        (Runtime.Autograd.Model.Layers.Seq.cons
          (secondNorm 2 128 (Tensor.full [2] 32) 2 wf_stride2_out 0.1 1e-5)
          (Runtime.Autograd.Model.Layers.Seq.id _))))

/-- `stride2Branch` is exactly its prefix followed by its suffix, by the library's
sequential composition. -/
private theorem stride2Branch_eq_comp :
    stride2Branch =
      Runtime.Autograd.Model.Layers.Seq.comp stride2Prefix stride2Suffix :=
  rfl

/-- The twelve node shapes recorded by the prefix, in order (ids 15–26):

- the ReLU;
- the convolution's input reshape and two batch slices;
- for each sample: reshape, convolution, reshape;
- the concatenation and the output reshape. -/
private def stride2PrefixShapes : List Shape :=
  [[2, 64, 32, 32],
    [2, 64, 32, 32], [1, 64, 32, 32], [1, 64, 32, 32],
    [64, 32, 32], [128, 16, 16], [1, 128, 16, 16],
    [64, 32, 32], [128, 16, 16], [1, 128, 16, 16],
    [2, 128, 16, 16], [2, 128, 16, 16]]

/-- The prefix followed by an arbitrary continuation `rest`. Running ReLU and the first
convolution on the actual references from the empty state, then `rest`, is running `rest`
on references 2, … from the recorded prefix state: the twelve prefix nodes, the
prefix output id 26 and the unchanged empty observer array. The graph data recorded by the
prefix is not inspected and stays abstract. -/
private theorem stride2_prefix_then (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode) {τ : Shape}
    (rest : Runtime.Autograd.Model.Layers.Seq (midShape 2 128 (Tensor.full [2] 32) 2) τ) :
    ∃ d, StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂)
          (Runtime.Autograd.Model.Layers.Seq.cons Runtime.Autograd.Model.Layers.relu
            (Runtime.Autograd.Model.Layers.Seq.cons
              (firstConv 2 64 128 (Tensor.full [2] 32) 2 0 (.uniform (-0.1) 0.1)) rest))
          mode (refsFrom _ 0)
          ({ id := 14 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (inputShape 2 64 (Tensor.full [2] 32))))
        Runtime.Autograd.TypedGraph.GraphM.empty =
      StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂) rest mode (refsFrom _ 2)
          ({ id := 26 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (midShape 2 128 (Tensor.full [2] 32) 2)))
        { nodeShapes := stride2PrefixShapes, data := d, bufferUpdates := #[] } := by
  cases mode
  all_goals
    dsimp only [ModernShakeBranches.runBranch, firstConv,
      Runtime.Autograd.Model.Layers.Seq.forwardState,
      Runtime.Autograd.Model.Layers.Layer.forwardRef, Runtime.Autograd.Model.Layers.conv,
      Runtime.Autograd.Model.conv, Runtime.Autograd.Model.map,
      Runtime.Autograd.Torch.mapBatch, Spec.Shape.size]
    first
      | simp only [Runtime.Autograd.mapBatch]
        exact ⟨_, rfl⟩
      | unfold Runtime.Autograd.mapBatch
        unfold Runtime.Autograd.mapBatch
        exact ⟨_, rfl⟩

/-- `.train`: the actual prefix, run from the empty builder state in the context `Γ₂`
with state references 0 and 1 and input 14, succeeds. It records exactly
`stride2PrefixShapes`, returns id 26 and leaves the observer array empty. -/
private theorem stride2_prefix_train (α Δ : Type) [Storage α] [Context α] :
    ∃ d, StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂) stride2Prefix .train
          (refsFrom _ 0)
          ({ id := 14 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (inputShape 2 64 (Tensor.full [2] 32))))
        Runtime.Autograd.TypedGraph.GraphM.empty =
      .ok ({ id := 26 },
        { nodeShapes := stride2PrefixShapes, data := d, bufferUpdates := #[] }) := by
  obtain ⟨d, h⟩ := stride2_prefix_then α Δ .train (Runtime.Autograd.Model.Layers.Seq.id _)
  exact ⟨d, h⟩

/-- `.eval`: the same prefix run gives the same nodes, id and empty observer array. -/
private theorem stride2_prefix_eval (α Δ : Type) [Storage α] [Context α] :
    ∃ d, StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂) stride2Prefix .eval
          (refsFrom _ 0)
          ({ id := 14 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (inputShape 2 64 (Tensor.full [2] 32))))
        Runtime.Autograd.TypedGraph.GraphM.empty =
      .ok ({ id := 26 },
        { nodeShapes := stride2PrefixShapes, data := d, bufferUpdates := #[] }) := by
  obtain ⟨d, h⟩ := stride2_prefix_then α Δ .eval (Runtime.Autograd.Model.Layers.Seq.id _)
  exact ⟨d, h⟩

/-! ### The suffix: first normalization, ReLU, second convolution, final normalization

Node shapes recorded by `Layers.batchNorm` at `[2, 128, 16, 16]`. In `.train` it calls
`Norm.batchNormTrain`, which calls `batchNormTrainStats`. In `.eval` it calls
`Norm.batchNormEval`. Each `Internal.broadcast` of a channel vector records four nodes:
`[128, 1]`, `[128, 256]`, `[1, 128, 256]`, `[2, 128, 256]`. -/

/-- `.train` normalization, 33 nodes:

- reshape to `[2, 128, 256]`;
- the two means;
- broadcast of the mean;
- `sub`, `square`;
- the two variance means;
- `const` zero, `max`, `const` epsilon, `add`, `sqrt`, `inv`;
- broadcast of the inverse;
- `mul`;
- broadcasts of scale and bias;
- `mul`, `add`;
- reshape back. -/
private def stride2NormTrainShapes : List Shape :=
  [[2, 128, 256], [2, 128], [128],
    [128, 1], [128, 256], [1, 128, 256], [2, 128, 256],
    [2, 128, 256], [2, 128, 256], [2, 128], [128],
    [128], [128], [128], [128], [128], [128],
    [128, 1], [128, 256], [1, 128, 256], [2, 128, 256],
    [2, 128, 256],
    [128, 1], [128, 256], [1, 128, 256], [2, 128, 256],
    [128, 1], [128, 256], [1, 128, 256], [2, 128, 256],
    [2, 128, 256], [2, 128, 256], [2, 128, 16, 16]]

/-- `.eval` normalization, 28 nodes:

- reshape;
- broadcast of the running mean;
- `sub`;
- `const` zero, `max`, `const` epsilon, `add`, `sqrt`, `inv`;
- broadcast of the inverse;
- `mul`;
- broadcasts of scale and bias;
- `mul`, `add`;
- reshape back. -/
private def stride2NormEvalShapes : List Shape :=
  [[2, 128, 256],
    [128, 1], [128, 256], [1, 128, 256], [2, 128, 256],
    [2, 128, 256], [128], [128], [128], [128], [128], [128],
    [128, 1], [128, 256], [1, 128, 256], [2, 128, 256],
    [2, 128, 256],
    [128, 1], [128, 256], [1, 128, 256], [2, 128, 256],
    [128, 1], [128, 256], [1, 128, 256], [2, 128, 256],
    [2, 128, 256], [2, 128, 256], [2, 128, 16, 16]]

/-- The second ReLU and the second convolution (16x16, 128 → 128), twelve nodes. -/
private def stride2MidShapes : List Shape :=
  [[2, 128, 16, 16],
    [2, 128, 16, 16], [1, 128, 16, 16], [1, 128, 16, 16],
    [128, 16, 16], [128, 16, 16], [1, 128, 16, 16],
    [128, 16, 16], [128, 16, 16], [1, 128, 16, 16],
    [2, 128, 16, 16], [2, 128, 16, 16]]

/-- `.train`: the first normalization on references 2–6 and input 26, from the prefix
state with any graph data, records 33 nodes, returns id 59 and registers exactly one
observer; then `rest` continues. -/
private theorem stride2_norm1_then_train (α Δ : Type) [Storage α] [Context α] {τ : Shape}
    (rest : Runtime.Autograd.Model.Layers.Seq (midShape 2 128 (Tensor.full [2] 32) 2) τ) :
    ∀ d, ∃ d' bu', StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂)
          (Runtime.Autograd.Model.Layers.Seq.cons
            (firstNorm 2 128 (Tensor.full [2] 32) 2 wf_stride2_mid 0.1 1e-5) rest)
          .train (refsFrom _ 2)
          ({ id := 26 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (midShape 2 128 (Tensor.full [2] 32) 2)))
        { nodeShapes := stride2PrefixShapes, data := d, bufferUpdates := #[] } =
      StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂) rest .train (refsFrom _ 7)
          ({ id := 59 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (midShape 2 128 (Tensor.full [2] 32) 2)))
        { nodeShapes := stride2PrefixShapes ++ stride2NormTrainShapes, data := d',
          bufferUpdates := bu' } ∧
      bu'.size = 1 := by
  intro d
  exact ⟨_, _, rfl, rfl⟩

/-- `.eval`: the first normalization records 28 nodes, returns id 54 and registers no
observer; then `rest` continues. -/
private theorem stride2_norm1_then_eval (α Δ : Type) [Storage α] [Context α] {τ : Shape}
    (rest : Runtime.Autograd.Model.Layers.Seq (midShape 2 128 (Tensor.full [2] 32) 2) τ) :
    ∀ d, ∃ d', StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂)
          (Runtime.Autograd.Model.Layers.Seq.cons
            (firstNorm 2 128 (Tensor.full [2] 32) 2 wf_stride2_mid 0.1 1e-5) rest)
          .eval (refsFrom _ 2)
          ({ id := 26 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (midShape 2 128 (Tensor.full [2] 32) 2)))
        { nodeShapes := stride2PrefixShapes, data := d, bufferUpdates := #[] } =
      StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂) rest .eval (refsFrom _ 7)
          ({ id := 54 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (midShape 2 128 (Tensor.full [2] 32) 2)))
        { nodeShapes := stride2PrefixShapes ++ stride2NormEvalShapes, data := d',
          bufferUpdates := #[] } := by
  intro d
  exact ⟨_, rfl⟩

/-- `.train`: the second ReLU and convolution on references 7–8 and input 59, with any
graph data and observer array, record twelve nodes and return id 71; the observer array is
unchanged. -/
private theorem stride2_mid_then_train (α Δ : Type) [Storage α] [Context α] {τ : Shape}
    (rest : Runtime.Autograd.Model.Layers.Seq (outShape 2 128 (Tensor.full [2] 32) 2) τ) :
    ∀ d bu, ∃ d', StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂)
          (Runtime.Autograd.Model.Layers.Seq.cons Runtime.Autograd.Model.Layers.relu
            (Runtime.Autograd.Model.Layers.Seq.cons
              (secondConv 2 128 (Tensor.full [2] 32) 2 1 (.uniform (-0.1) 0.1)) rest))
          .train (refsFrom _ 7)
          ({ id := 59 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (midShape 2 128 (Tensor.full [2] 32) 2)))
        { nodeShapes := stride2PrefixShapes ++ stride2NormTrainShapes, data := d,
          bufferUpdates := bu } =
      StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂) rest .train (refsFrom _ 9)
          ({ id := 71 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (outShape 2 128 (Tensor.full [2] 32) 2)))
        { nodeShapes := (stride2PrefixShapes ++ stride2NormTrainShapes) ++ stride2MidShapes,
          data := d', bufferUpdates := bu } := by
  intro d bu
  dsimp only [ModernShakeBranches.runBranch, secondConv,
    Runtime.Autograd.Model.Layers.Seq.forwardState,
    Runtime.Autograd.Model.Layers.Layer.forwardRef, Runtime.Autograd.Model.Layers.conv,
    Runtime.Autograd.Model.conv, Runtime.Autograd.Model.map,
    Runtime.Autograd.Torch.mapBatch, Spec.Shape.size]
  first
    | simp only [Runtime.Autograd.mapBatch]
      exact ⟨_, rfl⟩
    | unfold Runtime.Autograd.mapBatch
      unfold Runtime.Autograd.mapBatch
      exact ⟨_, rfl⟩

/-- `.eval`: the second ReLU and convolution on references 7–8 and input 54 record
twelve nodes and return id 66; the observer array is unchanged. -/
private theorem stride2_mid_then_eval (α Δ : Type) [Storage α] [Context α] {τ : Shape}
    (rest : Runtime.Autograd.Model.Layers.Seq (outShape 2 128 (Tensor.full [2] 32) 2) τ) :
    ∀ d bu, ∃ d', StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂)
          (Runtime.Autograd.Model.Layers.Seq.cons Runtime.Autograd.Model.Layers.relu
            (Runtime.Autograd.Model.Layers.Seq.cons
              (secondConv 2 128 (Tensor.full [2] 32) 2 1 (.uniform (-0.1) 0.1)) rest))
          .eval (refsFrom _ 7)
          ({ id := 54 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (midShape 2 128 (Tensor.full [2] 32) 2)))
        { nodeShapes := stride2PrefixShapes ++ stride2NormEvalShapes, data := d,
          bufferUpdates := bu } =
      StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂) rest .eval (refsFrom _ 9)
          ({ id := 66 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (outShape 2 128 (Tensor.full [2] 32) 2)))
        { nodeShapes := (stride2PrefixShapes ++ stride2NormEvalShapes) ++ stride2MidShapes,
          data := d', bufferUpdates := bu } := by
  intro d bu
  dsimp only [ModernShakeBranches.runBranch, secondConv,
    Runtime.Autograd.Model.Layers.Seq.forwardState,
    Runtime.Autograd.Model.Layers.Layer.forwardRef, Runtime.Autograd.Model.Layers.conv,
    Runtime.Autograd.Model.conv, Runtime.Autograd.Model.map,
    Runtime.Autograd.Torch.mapBatch, Spec.Shape.size]
  first
    | simp only [Runtime.Autograd.mapBatch]
      exact ⟨_, rfl⟩
    | unfold Runtime.Autograd.mapBatch
      unfold Runtime.Autograd.mapBatch
      exact ⟨_, rfl⟩

/-- A successful `Except.map` observation comes from a successful result with that
observation. -/
private theorem exists_ok_of_map_eq_ok {ε β γ : Type} {g : β → γ} {x : Except ε β} {c : γ}
    (h : Except.map g x = .ok c) : ∃ r, x = .ok r ∧ g r = c := by
  cases x with
  | error e => cases h
  | ok r =>
    cases h
    exact ⟨r, rfl, rfl⟩

/-- The graph builder's context length over `Γ₂` is the recorded-node count plus the
fifteen graph inputs. This is a definitional equation of the library's `GraphM.ctxLen`,
`(Γ₂ ++ ss).length`; it only changes which form is reduced. -/
private theorem ctxLen_Γ₂ (ss : List Shape) :
    Runtime.Autograd.TypedGraph.GraphM.ctxLen (Γ := Γ₂) ss = ss.length + 15 :=
  rfl

/-- The recorded node shapes after the first `n` nodes of the final `.train` normalization:
the 57 nodes recorded before it, then the first `n` entries of `stride2NormTrainShapes`. -/
private def n2ss (n : Nat) : List Shape :=
  ((stride2PrefixShapes ++ stride2NormTrainShapes) ++ stride2MidShapes) ++
    stride2NormTrainShapes.take n

/-- The first graph operation of the final `.train` normalization, followed by an arbitrary
continuation `k`. The operation is the library `Ops.reshape` of input 71, of shape
`[2, 128, 16, 16]`, to `[2, 128, 256]`, issued after the 57 nodes recorded before this
normalization. The run passes reference 72 to `k`, in the state that also records the
reshaped node and has the same observer array. This holds for any property `Q` of runs and
for whatever graph data the reshape records. -/
private theorem stride2_norm2_reshape_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s₁ s₂ : Shape} (h₁ : s₁ = [2, 128, 16, 16]) (h₂ : s₂ = [2, 128, 256])
    (hsz : Spec.Shape.size s₁ = Spec.Shape.size s₂)
    (k : Runtime.Autograd.TypedGraph.GraphM.Var s₂ →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 72 })
        { nodeShapes := n2ss 1, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.Ops.reshape
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α)
            (s₁ := s₁) (s₂ := s₂)
            ({ id := 71 } : Runtime.Autograd.TypedGraph.GraphM.Var s₁) hsz >>= k)
        { nodeShapes := (stride2PrefixShapes ++ stride2NormTrainShapes) ++ stride2MidShapes,
          data := d, bufferUpdates := bu }) := by
  subst h₁ h₂
  intro d bu hk
  exact hk _

/-- Second graph operation of the final `.train` normalization: the library `reduceMean` of
node 72 (`[2, 128, 256]`) over its last axis, recorded as node 73 (`[2, 128]`), followed by
an arbitrary continuation `k`. -/
private theorem stride2_norm2_mean73_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} {axis : Nat} (hs : s = [2, 128, 256]) (hax : axis = 2)
    (i₁ : Shape.HasNonemptyAxis axis s) (i₂ : Shape.WellFormed s)
    (k : Runtime.Autograd.TypedGraph.GraphM.Var (shapeAfterSum s axis) →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 73 })
        { nodeShapes := n2ss 2, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.reduceMean
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s) axis
            ({ id := 72 } : Runtime.Autograd.TypedGraph.GraphM.Var s) >>= k)
        { nodeShapes := n2ss 1, data := d, bufferUpdates := bu }) := by
  subst hs hax
  intro d bu hk
  exact hk _

/-- Third graph operation: the library `reduceMean` of node 73 (`[2, 128]`) over the batch
axis, recorded as node 74 (`[128]`, the batch mean). -/
private theorem stride2_norm2_mean74_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} {axis : Nat} (hs : s = [2, 128]) (hax : axis = 0)
    (i₁ : Shape.HasNonemptyAxis axis s) (i₂ : Shape.WellFormed s)
    (k : Runtime.Autograd.TypedGraph.GraphM.Var (shapeAfterSum s axis) →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 74 })
        { nodeShapes := n2ss 3, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.reduceMean
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s) axis
            ({ id := 73 } : Runtime.Autograd.TypedGraph.GraphM.Var s) >>= k)
        { nodeShapes := n2ss 2, data := d, bufferUpdates := bu }) := by
  subst hs hax
  intro d bu hk
  exact hk _

/-- Fourth call: the library `Norm.Internal.broadcast` of node 74 (`[128]`) to
`[2, 128, 256]`, recording nodes 75–78. -/
private theorem stride2_norm2_bcast78_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {b c sz : Nat} (hb : b = 2) (hc : c = 128) (hsz : sz = 256)
    (k : Runtime.Autograd.TypedGraph.GraphM.Var
        (Shape.dim b (Shape.dim c (Shape.dim sz Shape.scalar))) →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 78 })
        { nodeShapes := n2ss 7, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Model.Norm.Internal.broadcast
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) b c sz
            ({ id := 74 } : Runtime.Autograd.TypedGraph.GraphM.Var
              (Shape.dim c Shape.scalar)) >>= k)
        { nodeShapes := n2ss 3, data := d, bufferUpdates := bu }) := by
  subst hb hc hsz
  intro d bu hk
  exact hk _

/-- Fifth call: the library `sub` of nodes 72 and 78 (`[2, 128, 256]`), recorded as
node 79, the centred input. -/
private theorem stride2_norm2_sub79_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} (hs : s = [2, 128, 256])
    (k : Runtime.Autograd.TypedGraph.GraphM.Var s →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 79 })
        { nodeShapes := n2ss 8, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.Ops.sub
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s)
            ({ id := 72 } : Runtime.Autograd.TypedGraph.GraphM.Var s)
            ({ id := 78 } : Runtime.Autograd.TypedGraph.GraphM.Var s) >>= k)
        { nodeShapes := n2ss 7, data := d, bufferUpdates := bu }) := by
  subst hs
  intro d bu hk
  exact hk _

/-- Sixth call: the library `F.square` of node 79, recorded as node 80. -/
private theorem stride2_norm2_square80_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} (hs : s = [2, 128, 256])
    (k : Runtime.Autograd.TypedGraph.GraphM.Var s →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 80 })
        { nodeShapes := n2ss 9, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Model.F.square
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s)
            ({ id := 79 } : Runtime.Autograd.TypedGraph.GraphM.Var s) >>= k)
        { nodeShapes := n2ss 8, data := d, bufferUpdates := bu }) := by
  subst hs
  intro d bu hk
  exact hk _

/-- Seventh call: the library `reduceMean` of node 80 over its last axis, recorded as
node 81 (`[2, 128]`). -/
private theorem stride2_norm2_mean81_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} {axis : Nat} (hs : s = [2, 128, 256]) (hax : axis = 2)
    (i₁ : Shape.HasNonemptyAxis axis s) (i₂ : Shape.WellFormed s)
    (k : Runtime.Autograd.TypedGraph.GraphM.Var (shapeAfterSum s axis) →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 81 })
        { nodeShapes := n2ss 10, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.reduceMean
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s) axis
            ({ id := 80 } : Runtime.Autograd.TypedGraph.GraphM.Var s) >>= k)
        { nodeShapes := n2ss 9, data := d, bufferUpdates := bu }) := by
  subst hs hax
  intro d bu hk
  exact hk _

/-- Eighth call: the library `reduceMean` of node 81 over the batch axis, recorded as
node 82 (`[128]`, the batch variance). -/
private theorem stride2_norm2_mean82_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} {axis : Nat} (hs : s = [2, 128]) (hax : axis = 0)
    (i₁ : Shape.HasNonemptyAxis axis s) (i₂ : Shape.WellFormed s)
    (k : Runtime.Autograd.TypedGraph.GraphM.Var (shapeAfterSum s axis) →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 82 })
        { nodeShapes := n2ss 11, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.reduceMean
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s) axis
            ({ id := 81 } : Runtime.Autograd.TypedGraph.GraphM.Var s) >>= k)
        { nodeShapes := n2ss 10, data := d, bufferUpdates := bu }) := by
  subst hs hax
  intro d bu hk
  exact hk _

/-- Ninth call: the library `const` of a `[128]` tensor, recorded as node 83. -/
private theorem stride2_norm2_const83_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} (hs : s = [128]) (t : Tensor α s)
    (k : Runtime.Autograd.TypedGraph.GraphM.Var s →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 83 })
        { nodeShapes := n2ss 12, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.Ops.const
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s) t >>= k)
        { nodeShapes := n2ss 11, data := d, bufferUpdates := bu }) := by
  subst hs
  intro d bu hk
  exact hk _

/-- Tenth call: the library `max` of nodes 82 and 83 (`[128]`), recorded as node 84, the
clamped variance. -/
private theorem stride2_norm2_max84_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} (hs : s = [128])
    (k : Runtime.Autograd.TypedGraph.GraphM.Var s →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 84 })
        { nodeShapes := n2ss 13, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.Ops.max
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s)
            ({ id := 82 } : Runtime.Autograd.TypedGraph.GraphM.Var s)
            ({ id := 83 } : Runtime.Autograd.TypedGraph.GraphM.Var s) >>= k)
        { nodeShapes := n2ss 12, data := d, bufferUpdates := bu }) := by
  subst hs
  intro d bu hk
  exact hk _

/-- Eleventh call: the library `const` of a `[128]` tensor, recorded as node 85. -/
private theorem stride2_norm2_const85_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} (hs : s = [128]) (t : Tensor α s)
    (k : Runtime.Autograd.TypedGraph.GraphM.Var s →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 85 })
        { nodeShapes := n2ss 14, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.Ops.const
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s) t >>= k)
        { nodeShapes := n2ss 13, data := d, bufferUpdates := bu }) := by
  subst hs
  intro d bu hk
  exact hk _

/-- Twelfth call: the library `add` of nodes 84 and 85 (`[128]`), recorded as node 86. -/
private theorem stride2_norm2_add86_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} (hs : s = [128])
    (k : Runtime.Autograd.TypedGraph.GraphM.Var s →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 86 })
        { nodeShapes := n2ss 15, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.Ops.add
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s)
            ({ id := 84 } : Runtime.Autograd.TypedGraph.GraphM.Var s)
            ({ id := 85 } : Runtime.Autograd.TypedGraph.GraphM.Var s) >>= k)
        { nodeShapes := n2ss 14, data := d, bufferUpdates := bu }) := by
  subst hs
  intro d bu hk
  exact hk _

/-- Thirteenth call: the library `sqrt` of node 86 (`[128]`), recorded as node 87. -/
private theorem stride2_norm2_sqrt87_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} (hs : s = [128])
    (k : Runtime.Autograd.TypedGraph.GraphM.Var s →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 87 })
        { nodeShapes := n2ss 16, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.Ops.sqrt
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s)
            ({ id := 86 } : Runtime.Autograd.TypedGraph.GraphM.Var s) >>= k)
        { nodeShapes := n2ss 15, data := d, bufferUpdates := bu }) := by
  subst hs
  intro d bu hk
  exact hk _

/-- Fourteenth call: the library `inv` of node 87 (`[128]`), recorded as node 88. -/
private theorem stride2_norm2_inv88_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} (hs : s = [128])
    (k : Runtime.Autograd.TypedGraph.GraphM.Var s →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 88 })
        { nodeShapes := n2ss 17, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.Ops.inv
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s)
            ({ id := 87 } : Runtime.Autograd.TypedGraph.GraphM.Var s) >>= k)
        { nodeShapes := n2ss 16, data := d, bufferUpdates := bu }) := by
  subst hs
  intro d bu hk
  exact hk _

/-- Fifteenth call: the library `Norm.Internal.broadcast` of node 88 (`[128]`) to
`[2, 128, 256]`, recording nodes 89–92. -/
private theorem stride2_norm2_bcast92_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {b c sz : Nat} (hb : b = 2) (hc : c = 128) (hsz : sz = 256)
    (k : Runtime.Autograd.TypedGraph.GraphM.Var
        (Shape.dim b (Shape.dim c (Shape.dim sz Shape.scalar))) →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 92 })
        { nodeShapes := n2ss 21, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Model.Norm.Internal.broadcast
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) b c sz
            ({ id := 88 } : Runtime.Autograd.TypedGraph.GraphM.Var
              (Shape.dim c Shape.scalar)) >>= k)
        { nodeShapes := n2ss 17, data := d, bufferUpdates := bu }) := by
  subst hb hc hsz
  intro d bu hk
  exact hk _

/-- Sixteenth call: the library `mul` of nodes 79 and 92 (`[2, 128, 256]`), recorded as
node 93, the normalized input. -/
private theorem stride2_norm2_mul93_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} (hs : s = [2, 128, 256])
    (k : Runtime.Autograd.TypedGraph.GraphM.Var s →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 93 })
        { nodeShapes := n2ss 22, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.Ops.mul
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s)
            ({ id := 79 } : Runtime.Autograd.TypedGraph.GraphM.Var s)
            ({ id := 92 } : Runtime.Autograd.TypedGraph.GraphM.Var s) >>= k)
        { nodeShapes := n2ss 21, data := d, bufferUpdates := bu }) := by
  subst hs
  intro d bu hk
  exact hk _

/-- Seventeenth call: the library `Norm.Internal.broadcast` of the scale, state reference 9
(`[128]`), to `[2, 128, 256]`, recording nodes 94–97. -/
private theorem stride2_norm2_bcast97_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {b c sz : Nat} (hb : b = 2) (hc : c = 128) (hsz : sz = 256)
    (k : Runtime.Autograd.TypedGraph.GraphM.Var
        (Shape.dim b (Shape.dim c (Shape.dim sz Shape.scalar))) →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 97 })
        { nodeShapes := n2ss 26, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Model.Norm.Internal.broadcast
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) b c sz
            ({ id := 9 } : Runtime.Autograd.TypedGraph.GraphM.Var
              (Shape.dim c Shape.scalar)) >>= k)
        { nodeShapes := n2ss 22, data := d, bufferUpdates := bu }) := by
  subst hb hc hsz
  intro d bu hk
  exact hk _

/-- Eighteenth call: the library `Norm.Internal.broadcast` of the bias, state reference 10
(`[128]`), to `[2, 128, 256]`, recording nodes 98–101. -/
private theorem stride2_norm2_bcast101_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {b c sz : Nat} (hb : b = 2) (hc : c = 128) (hsz : sz = 256)
    (k : Runtime.Autograd.TypedGraph.GraphM.Var
        (Shape.dim b (Shape.dim c (Shape.dim sz Shape.scalar))) →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 101 })
        { nodeShapes := n2ss 30, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Model.Norm.Internal.broadcast
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) b c sz
            ({ id := 10 } : Runtime.Autograd.TypedGraph.GraphM.Var
              (Shape.dim c Shape.scalar)) >>= k)
        { nodeShapes := n2ss 26, data := d, bufferUpdates := bu }) := by
  subst hb hc hsz
  intro d bu hk
  exact hk _

/-- Nineteenth call: the library `mul` of nodes 93 and 97 (`[2, 128, 256]`), recorded as
node 102. -/
private theorem stride2_norm2_mul102_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} (hs : s = [2, 128, 256])
    (k : Runtime.Autograd.TypedGraph.GraphM.Var s →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 102 })
        { nodeShapes := n2ss 31, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.Ops.mul
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s)
            ({ id := 93 } : Runtime.Autograd.TypedGraph.GraphM.Var s)
            ({ id := 97 } : Runtime.Autograd.TypedGraph.GraphM.Var s) >>= k)
        { nodeShapes := n2ss 30, data := d, bufferUpdates := bu }) := by
  subst hs
  intro d bu hk
  exact hk _

/-- Twentieth call: the library `add` of nodes 102 and 101 (`[2, 128, 256]`), recorded as
node 103. -/
private theorem stride2_norm2_add103_then (α Δ : Type) [Storage α] [Context α] {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s : Shape} (hs : s = [2, 128, 256])
    (k : Runtime.Autograd.TypedGraph.GraphM.Var s →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 103 })
        { nodeShapes := n2ss 32, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.Ops.add
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) (s := s)
            ({ id := 102 } : Runtime.Autograd.TypedGraph.GraphM.Var s)
            ({ id := 101 } : Runtime.Autograd.TypedGraph.GraphM.Var s) >>= k)
        { nodeShapes := n2ss 31, data := d, bufferUpdates := bu }) := by
  subst hs
  intro d bu hk
  exact hk _

/-- Twenty-first call: the library `Ops.reshape` of node 103 (`[2, 128, 256]`) back to
`[2, 128, 16, 16]`, recorded as node 104, the normalization output. -/
private theorem stride2_norm2_reshape104_then (α Δ : Type) [Storage α] [Context α]
    {β : Type}
    (Q : Runtime.Autograd.Result
      (β × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {s₁ s₂ : Shape} (h₁ : s₁ = [2, 128, 256]) (h₂ : s₂ = [2, 128, 16, 16])
    (hsz : Spec.Shape.size s₁ = Spec.Shape.size s₂)
    (k : Runtime.Autograd.TypedGraph.GraphM.Var s₂ →
      Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β) :
    ∀ d bu, (∀ d', Q (StateT.run (k { id := 104 })
        { nodeShapes := n2ss 33, data := d', bufferUpdates := bu })) →
      Q (StateT.run
        (Runtime.Autograd.Torch.Ops.reshape
            (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α)
            (s₁ := s₁) (s₂ := s₂)
            ({ id := 103 } : Runtime.Autograd.TypedGraph.GraphM.Var s₁) hsz >>= k)
        { nodeShapes := n2ss 32, data := d, bufferUpdates := bu }) := by
  subst h₁ h₂
  intro d bu hk
  exact hk _

/-- The asserted outcome of the final normalization's statistics program: success with the
output 104, the mean 74 and the clamped variance 84, the 33 normalization nodes recorded
after the 57 earlier nodes, and the observer array `bu`. -/
private def stride2_norm2_statsOk (α Δ : Type) [Storage α]
    (bu : Array (Runtime.Autograd.TypedGraph.GraphM.BufferUpdate α))
    (e : Runtime.Autograd.Result
      ((Runtime.Autograd.TypedGraph.GraphM.Var (outShape 2 128 (Tensor.full [2] 32) 2) ×
          Runtime.Autograd.TypedGraph.GraphM.Var [128] ×
          Runtime.Autograd.TypedGraph.GraphM.Var [128]) ×
        Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂)) : Prop :=
  ∃ d', e = .ok (({ id := 104 }, { id := 74 }, { id := 84 }),
    { nodeShapes := n2ss 33, data := d', bufferUpdates := bu })

/-- `.train`: the library `Norm.batchNormTrainStats` of the final normalization, on input 71
with scale 9 and bias 10, from the 57 earlier nodes with any graph data and observer array.
It records the 33 normalization nodes and returns the output 104, the mean 74 and the
clamped variance 84, with the observer array unchanged. The 21 library calls are the
operation steps above, in program order. -/
private theorem stride2_norm2_stats_train (α Δ : Type) [Storage α] [Context α] :
    ∀ d bu, stride2_norm2_statsOk α Δ bu
      (StateT.run
        (Runtime.Autograd.Model.Norm.batchNormTrainStats
          (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂) (α := α) wf_stride2_out
          ({ id := 71 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (outShape 2 128 (Tensor.full [2] 32) 2))
          ({ id := 9 } : Runtime.Autograd.TypedGraph.GraphM.Var [128])
          ({ id := 10 } : Runtime.Autograd.TypedGraph.GraphM.Var [128])
          (ε := Context.ofRat (1e-5 : Rat)))
        { nodeShapes := (stride2PrefixShapes ++ stride2NormTrainShapes) ++ stride2MidShapes,
          data := d, bufferUpdates := bu }) := by
  intro d bu
  refine stride2_norm2_reshape_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ _ d bu (fun d₁ => ?_)
  refine stride2_norm2_mean73_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ _ _ d₁ bu (fun d₂ => ?_)
  refine stride2_norm2_mean74_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ _ _ d₂ bu (fun d₃ => ?_)
  refine stride2_norm2_bcast78_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ d₃ bu (fun d₄ => ?_)
  refine stride2_norm2_sub79_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ d₄ bu (fun d₅ => ?_)
  refine stride2_norm2_square80_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ d₅ bu (fun d₆ => ?_)
  refine stride2_norm2_mean81_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ _ _ d₆ bu (fun d₇ => ?_)
  refine stride2_norm2_mean82_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ _ _ d₇ bu (fun d₈ => ?_)
  refine stride2_norm2_const83_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ _ d₈ bu (fun d₉ => ?_)
  refine stride2_norm2_max84_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ d₉ bu (fun d₁₀ => ?_)
  refine stride2_norm2_const85_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ _ d₁₀ bu (fun d₁₁ => ?_)
  refine stride2_norm2_add86_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ d₁₁ bu (fun d₁₂ => ?_)
  refine stride2_norm2_sqrt87_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ d₁₂ bu (fun d₁₃ => ?_)
  refine stride2_norm2_inv88_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ d₁₃ bu (fun d₁₄ => ?_)
  refine stride2_norm2_bcast92_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ d₁₄ bu (fun d₁₅ => ?_)
  refine stride2_norm2_mul93_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ d₁₅ bu (fun d₁₆ => ?_)
  refine stride2_norm2_bcast97_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ d₁₆ bu (fun d₁₇ => ?_)
  refine stride2_norm2_bcast101_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ d₁₇ bu (fun d₁₈ => ?_)
  refine stride2_norm2_mul102_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ d₁₈ bu (fun d₁₉ => ?_)
  refine stride2_norm2_add103_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ d₁₉ bu (fun d₂₀ => ?_)
  refine stride2_norm2_reshape104_then α Δ (stride2_norm2_statsOk α Δ bu)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    (by first | (rw [out_32_stride2, full16_toShape] <;> rfl) | rfl)
    _ _ d₂₀ bu (fun d₂₁ => ?_)
  exact Exists.intro d₂₁ rfl

/-- When the first program of a left-nested bind succeeds from `s` with value `a` and state
`s'`, a property of the whole run is that property of the remaining binds run from `s'`. -/
private theorem run_bind_bind_of_ok {α Δ : Type} [Storage α] {β γ δ : Type}
    (Q : Runtime.Autograd.Result
      (δ × Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂) → Prop)
    {x : Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ β}
    {f : β → Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ γ}
    {g : γ → Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ₂ δ}
    {s s' : Runtime.Autograd.TypedGraph.GraphM.StateWith α Δ Γ₂} {a : β}
    (hx : StateT.run x s = .ok (a, s'))
    (h : Q (StateT.run (f a >>= g) s')) :
    Q (StateT.run ((x >>= f) >>= g) s) := by
  have e : StateT.run ((x >>= f) >>= g) s = StateT.run (f a >>= g) s' := by
    first
      | rewrite [bind_assoc, StateT.run_bind x, hx]; rfl
      | simp only [StateT.run_bind, hx]; rfl
      | simp only [StateT.run_bind, hx]
  rw [e]
  exact h

/-- `.train`: the final normalization on references 9–13 and input 71, with any graph
data and observer array, succeeds and appends exactly one observer to that array.

The run is split at the library's statistics program `Norm.batchNormTrainStats`, whose
outcome is `stride2_norm2_stats_train`. The layer's `pure` and the observer registration
of `Seq.forwardState` then finish the run. -/
private theorem stride2_norm2_final_train (α Δ : Type) [Storage α] [Context α] :
    ∀ d bu, ∃ r obs, StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂)
          (Runtime.Autograd.Model.Layers.Seq.cons
            (secondNorm 2 128 (Tensor.full [2] 32) 2 wf_stride2_out 0.1 1e-5)
            (Runtime.Autograd.Model.Layers.Seq.id _))
          .train (refsFrom _ 9)
          ({ id := 71 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (outShape 2 128 (Tensor.full [2] 32) 2)))
        { nodeShapes := (stride2PrefixShapes ++ stride2NormTrainShapes) ++ stride2MidShapes,
          data := d, bufferUpdates := bu } = .ok r ∧
      r.2.bufferUpdates = bu.push obs := by
  intro d bu
  obtain ⟨d', hst⟩ := stride2_norm2_stats_train α Δ d bu
  refine run_bind_bind_of_ok
    (fun e => ∃ r obs, e = .ok r ∧ r.2.bufferUpdates = bu.push obs) hst ?_
  exact ⟨_, _, rfl, rfl⟩

/-- `.eval`: the final normalization on references 9–13 and input 66 succeeds and leaves
the observer array unchanged. -/
private theorem stride2_norm2_final_eval (α Δ : Type) [Storage α] [Context α] :
    ∀ d bu, Except.map (fun r => r.2.bufferUpdates.size)
        (StateT.run
          (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂)
            (Runtime.Autograd.Model.Layers.Seq.cons
              (secondNorm 2 128 (Tensor.full [2] 32) 2 wf_stride2_out 0.1 1e-5)
              (Runtime.Autograd.Model.Layers.Seq.id _))
            .eval (refsFrom _ 9)
            ({ id := 66 } : Runtime.Autograd.TypedGraph.GraphM.Var
              (outShape 2 128 (Tensor.full [2] 32) 2)))
          { nodeShapes := (stride2PrefixShapes ++ stride2NormEvalShapes) ++ stride2MidShapes,
            data := d, bufferUpdates := bu }) = .ok bu.size := by
  intro d bu
  rfl

/-- Successful construction in `.train` mode: the actual six-layer
`Seq.forwardState`, with state references 0–13 and input 14, succeeds and leaves
exactly two observer registrations, one per batch-normalization layer.

The output reference has the static type
`GraphM.Var (outShape 2 128 (Tensor.full [2] 32) 2)`.

Registration is not execution or persistence of a buffer update.

The proof composes the scoped steps above, each evaluating the actual library
programs of its layers:

1. the prefix (no observer);
2. the first normalization (one observer);
3. the second ReLU and convolution (none);
4. the final normalization (one). -/
theorem stride2_construction_train (α Δ : Type) [Storage α] [Context α] :
    Except.map (fun r => r.2.bufferUpdates.size)
        (Runtime.Autograd.TypedGraph.GraphM.run
          (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂) stride2Branch .train
            (refsFrom _ 0)
            ({ id := 14 } : Runtime.Autograd.TypedGraph.GraphM.Var
              (inputShape 2 64 (Tensor.full [2] 32))))) = .ok 2 := by
  obtain ⟨d₀, h₀⟩ := stride2_prefix_then α Δ .train stride2Suffix
  obtain ⟨d₁, bu₁, h₁, hbu₁⟩ := stride2_norm1_then_train α Δ
    (Runtime.Autograd.Model.Layers.Seq.cons Runtime.Autograd.Model.Layers.relu
      (Runtime.Autograd.Model.Layers.Seq.cons
        (secondConv 2 128 (Tensor.full [2] 32) 2 1 (.uniform (-0.1) 0.1))
        (Runtime.Autograd.Model.Layers.Seq.cons
          (secondNorm 2 128 (Tensor.full [2] 32) 2 wf_stride2_out 0.1 1e-5)
          (Runtime.Autograd.Model.Layers.Seq.id _)))) d₀
  obtain ⟨d₂, h₂⟩ := stride2_mid_then_train α Δ
    (Runtime.Autograd.Model.Layers.Seq.cons
      (secondNorm 2 128 (Tensor.full [2] 32) 2 wf_stride2_out 0.1 1e-5)
      (Runtime.Autograd.Model.Layers.Seq.id _)) d₁ bu₁
  obtain ⟨r, obs, h₃, hbu₃⟩ := stride2_norm2_final_train α Δ d₂ bu₁
  change Except.map (fun r => r.2.bufferUpdates.size)
      (StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂)
          (Runtime.Autograd.Model.Layers.Seq.cons Runtime.Autograd.Model.Layers.relu
            (Runtime.Autograd.Model.Layers.Seq.cons
              (firstConv 2 64 128 (Tensor.full [2] 32) 2 0 (.uniform (-0.1) 0.1))
              stride2Suffix))
          .train (refsFrom _ 0)
          ({ id := 14 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (inputShape 2 64 (Tensor.full [2] 32))))
        Runtime.Autograd.TypedGraph.GraphM.empty) = .ok 2
  rw [h₀]
  unfold stride2Suffix
  rw [h₁, h₂, h₃]
  simp only [Except.map, hbu₃, Array.size_push, hbu₁]

/-- The same construction in `.eval` mode succeeds and registers no observer.
`Seq.forwardState` checks `mode == .train` before consulting the hook. The proof
composes the same scoped steps in `.eval`. -/
theorem stride2_construction_eval (α Δ : Type) [Storage α] [Context α] :
    Except.map (fun r => r.2.bufferUpdates.size)
        (Runtime.Autograd.TypedGraph.GraphM.run
          (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂) stride2Branch .eval
            (refsFrom _ 0)
            ({ id := 14 } : Runtime.Autograd.TypedGraph.GraphM.Var
              (inputShape 2 64 (Tensor.full [2] 32))))) = .ok 0 := by
  obtain ⟨d₀, h₀⟩ := stride2_prefix_then α Δ .eval stride2Suffix
  obtain ⟨d₁, h₁⟩ := stride2_norm1_then_eval α Δ
    (Runtime.Autograd.Model.Layers.Seq.cons Runtime.Autograd.Model.Layers.relu
      (Runtime.Autograd.Model.Layers.Seq.cons
        (secondConv 2 128 (Tensor.full [2] 32) 2 1 (.uniform (-0.1) 0.1))
        (Runtime.Autograd.Model.Layers.Seq.cons
          (secondNorm 2 128 (Tensor.full [2] 32) 2 wf_stride2_out 0.1 1e-5)
          (Runtime.Autograd.Model.Layers.Seq.id _)))) d₀
  obtain ⟨d₂, h₂⟩ := stride2_mid_then_eval α Δ
    (Runtime.Autograd.Model.Layers.Seq.cons
      (secondNorm 2 128 (Tensor.full [2] 32) 2 wf_stride2_out 0.1 1e-5)
      (Runtime.Autograd.Model.Layers.Seq.id _)) d₁ #[]
  change Except.map (fun r => r.2.bufferUpdates.size)
      (StateT.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ₂)
          (Runtime.Autograd.Model.Layers.Seq.cons Runtime.Autograd.Model.Layers.relu
            (Runtime.Autograd.Model.Layers.Seq.cons
              (firstConv 2 64 128 (Tensor.full [2] 32) 2 0 (.uniform (-0.1) 0.1))
              stride2Suffix))
          .eval (refsFrom _ 0)
          ({ id := 14 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (inputShape 2 64 (Tensor.full [2] 32))))
        Runtime.Autograd.TypedGraph.GraphM.empty) = .ok 0
  rw [h₀]
  unfold stride2Suffix
  rw [h₁, h₂]
  exact stride2_norm2_final_eval α Δ d₂ #[]

end ModernShakeConvolutionChecks
