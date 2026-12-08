import ModernShakeConcreteBlock
import ModernShakeConvolutionChecks
import ModernShakeShortcutChecks

/-!
Checks for `ModernShakeConcreteBlock` at the retained 32x32 geometries, batch
two:

- same-shape identity block: `[2, 64, 32, 32]` to `[2, 64, 32, 32]`, stride one;
- stride-one width-changing projection block: `[2, 16, 32, 32]` to
  `[2, 64, 32, 32]`, `halfC = 32`;
- stride-two projection block: `[2, 64, 32, 32]` to `[2, 128, 16, 16]`,
  `halfC = 64`.

The following are check values, not an experiment protocol:

- seeds 0–5;
- the library's uniform `[-0.1, 0.1]` scheme;
- momentum 0.1;
- epsilon `1e-5`.
-/

namespace ModernShakeConcreteBlockChecks

open Spec TorchLean TorchLean.Tensor
open Runtime.Autograd.TypedGraph
open ModernShakeConcreteBlock

/-! ### Check configurations -/

/-- Branch check values; the two convolutions use seeds `seed` and `seed + 1`. -/
def branchCfg (seed : Nat) : BranchConfig :=
  { seed₁ := seed
    seed₂ := seed + 1
    init₁ := .uniform (-0.1) 0.1
    init₂ := .uniform (-0.1) 0.1
    momentum₁ := 0.1
    momentum₂ := 0.1
    eps₁ := 1e-5
    eps₂ := 1e-5 }

/-- Projection-shortcut check values. -/
def shortcutCfg : ShortcutConfig :=
  { seed₁ := 4
    seed₂ := 5
    init₁ := .uniform (-0.1) 0.1
    init₂ := .uniform (-0.1) 0.1
    momentum := 0.1
    eps := 1e-5 }

/-- The state shapes of one convolutional branch with 3×3 kernels,
`inC → outC`: per convolution, its weight and bias, then the batch
normalization's scale, bias, running mean, running variance and momentum. -/
def branchState (inC outC : Nat) : List Shape :=
  [[outC, inC, 3, 3], [outC], [outC], [outC], [outC], [outC], [],
    [outC, outC, 3, 3], [outC], [outC], [outC], [outC], [outC], []]

/-- Gradient flags of one convolutional branch. -/
def branchFlags : Array Bool :=
  #[true, true, true, true, false, false, false,
    true, true, true, true, false, false, false]

/-- The 1×1 kernel extents. -/
theorem kernel1_shape : ModernShakeShortcut.kernel1.to Shape = [1, 1] := by
  first
    | exact ModernShakeShortcutChecks.full_grid_shape 1
    | rfl

/-! ### Alignment discharged at the retained geometries -/

/-- Stride one: the shortcut keeps the 32x32 grid. -/
theorem shortcut_out_32_stride1 :
    ModernShakeShortcut.outSpatial (Tensor.full [2] 32) 1 = Tensor.full [2] 32 := by
  rw [ModernShakeShortcut.outSpatial_eq, ModernShakeShortcutChecks.pooled_32_stride1]

/-- Normalization positivity for the stride-one shortcut. -/
theorem wf_proj1 : (ModernShakeShortcut.projShape 2 32 (Tensor.full [2] 32) 1).wellFormed := by
  show (Shape.dim 2 (Shape.dim (32 + 32)
    ((ModernShakeShortcut.outSpatial (Tensor.full [2] 32) 1).to Shape))).wellFormed
  rw [shortcut_out_32_stride1, ModernShakeShortcutChecks.full_grid_shape]
  first
    | exact ⟨by decide, by decide, by decide, by decide, trivial⟩
    | exact Spec.Shape.wellFormed_of_size_pos (by decide)
    | simp [Spec.Shape.wellFormed]

/-- Stride-one alignment: shortcut and branches both end on 32x32. -/
theorem align_stride1 :
    ModernShakeShortcut.projShape 2 32 (Tensor.full [2] 32) 1 =
      ModernShakeConvolution.outShape 2 (32 + 32) (Tensor.full [2] 32) 1 := by
  show Shape.dim 2 (Shape.dim (32 + 32)
      ((ModernShakeShortcut.outSpatial (Tensor.full [2] 32) 1).to Shape)) =
    Shape.dim 2 (Shape.dim (32 + 32)
      ((ModernShakeConvolution.outSpatial (Tensor.full [2] 32) 1).to Shape))
  rw [shortcut_out_32_stride1, ModernShakeConvolutionChecks.out_32_stride1]

/-- Stride-two alignment: shortcut and branches both end on 16x16. -/
theorem align_stride2 :
    ModernShakeShortcut.projShape 2 64 (Tensor.full [2] 32) 2 =
      ModernShakeConvolution.outShape 2 (64 + 64) (Tensor.full [2] 32) 2 := by
  show Shape.dim 2 (Shape.dim (64 + 64)
      ((ModernShakeShortcut.outSpatial (Tensor.full [2] 32) 2).to Shape)) =
    Shape.dim 2 (Shape.dim (64 + 64)
      ((ModernShakeConvolution.outSpatial (Tensor.full [2] 32) 2).to Shape))
  rw [ModernShakeShortcutChecks.out_32_stride2, ModernShakeConvolutionChecks.out_32_stride2]

/-! ### Concrete paths -/

/-- Identity-block branch: 64 → 64, stride one, 32x32. -/
def idBranch (cfg : BranchConfig) :
    Runtime.Autograd.Model.Layers.Seq
      (ModernShakeConvolution.inputShape 2 64 (Tensor.full [2] 32))
      (ModernShakeConvolution.outShape 2 64 (Tensor.full [2] 32) 1) :=
  convBranch 2 64 64 (Tensor.full [2] 32) 1 cfg
    ModernShakeConvolutionChecks.wf_stride1_mid ModernShakeConvolutionChecks.wf_stride1_out

/-- Stride-one width-changing branch: 16 → 32 + 32, 32x32. -/
def proj1Branch (cfg : BranchConfig) :
    Runtime.Autograd.Model.Layers.Seq
      (ModernShakeConvolution.inputShape 2 16 (Tensor.full [2] 32))
      (ModernShakeConvolution.outShape 2 (32 + 32) (Tensor.full [2] 32) 1) :=
  convBranch 2 16 (32 + 32) (Tensor.full [2] 32) 1 cfg
    ModernShakeConvolutionChecks.wf_stride1_mid ModernShakeConvolutionChecks.wf_stride1_out

/-- Stride-two branch: 64 → 64 + 64, 32x32 → 16x16. -/
def proj2Branch (cfg : BranchConfig) :
    Runtime.Autograd.Model.Layers.Seq
      (ModernShakeConvolution.inputShape 2 64 (Tensor.full [2] 32))
      (ModernShakeConvolution.outShape 2 (64 + 64) (Tensor.full [2] 32) 2) :=
  convBranch 2 64 (64 + 64) (Tensor.full [2] 32) 2 cfg
    ModernShakeConvolutionChecks.wf_stride2_mid ModernShakeConvolutionChecks.wf_stride2_out

/-- Stride-one projection shortcut, aligned: 16 → 32 + 32. -/
def proj1Skip :
    Runtime.Autograd.Model.Layers.Seq
      (ModernShakeConvolution.inputShape 2 16 (Tensor.full [2] 32))
      (ModernShakeConvolution.outShape 2 (32 + 32) (Tensor.full [2] 32) 1) :=
  projectionSkip 2 16 32 32 32 (by decide) (by decide) (Tensor.full [2] 32)
    ModernShakeShortcutChecks.size32 1 shortcutCfg wf_proj1 align_stride1

/-- Stride-two projection shortcut, aligned: 64 → 64 + 64, 32x32 → 16x16. -/
def proj2Skip :
    Runtime.Autograd.Model.Layers.Seq
      (ModernShakeConvolution.inputShape 2 64 (Tensor.full [2] 32))
      (ModernShakeConvolution.outShape 2 (64 + 64) (Tensor.full [2] 32) 2) :=
  projectionSkip 2 64 64 32 32 (by decide) (by decide) (Tensor.full [2] 32)
    ModernShakeShortcutChecks.size32 2 shortcutCfg ModernShakeShortcutChecks.wf_proj
    align_stride2

/-! ### State order of each path -/

theorem idBranch_stateShapes (cfg : BranchConfig) :
    Runtime.Autograd.Model.Layers.Seq.stateShapes (idBranch cfg) = branchState 64 64 := by
  unfold idBranch convBranch
  rw [ModernShakeConvolution.branch_stateShapes, ModernShakeConvolutionChecks.kernel3_shape]
    <;> rfl

theorem proj1Branch_stateShapes (cfg : BranchConfig) :
    Runtime.Autograd.Model.Layers.Seq.stateShapes (proj1Branch cfg) = branchState 16 64 := by
  unfold proj1Branch convBranch
  rw [ModernShakeConvolution.branch_stateShapes, ModernShakeConvolutionChecks.kernel3_shape]
    <;> rfl

theorem proj2Branch_stateShapes (cfg : BranchConfig) :
    Runtime.Autograd.Model.Layers.Seq.stateShapes (proj2Branch cfg) = branchState 64 128 := by
  unfold proj2Branch convBranch
  rw [ModernShakeConvolution.branch_stateShapes, ModernShakeConvolutionChecks.kernel3_shape]
    <;> rfl

/-- Stride-one shortcut state: the two 1×1 projections `[32, 16, 1, 1]` with
their biases, path one first, then normalization over 64 channels. The
alignment adds nothing. -/
theorem proj1Skip_stateShapes :
    Runtime.Autograd.Model.Layers.Seq.stateShapes proj1Skip =
      [[32, 16, 1, 1], [32], [32, 16, 1, 1], [32], [64], [64], [64], [64], []] := by
  unfold proj1Skip
  rw [projectionSkip_stateShapes, ModernShakeShortcut.projection_stateShapes, kernel1_shape]
    <;> rfl

/-- Stride-two shortcut state: `[64, 64, 1, 1]` projections, then normalization
over 128 channels. -/
theorem proj2Skip_stateShapes :
    Runtime.Autograd.Model.Layers.Seq.stateShapes proj2Skip =
      [[64, 64, 1, 1], [64], [64, 64, 1, 1], [64], [128], [128], [128], [128], []] := by
  unfold proj2Skip
  rw [projectionSkip_stateShapes, ModernShakeShortcut.projection_stateShapes, kernel1_shape]
    <;> rfl

/-! ### Block state order: skip first, then the first and second branch -/

/-- Same-shape block: 0 + 14 + 14 state references. -/
theorem identity64_stateShapes :
    Runtime.Autograd.Model.Layers.Seq.stateShapes (identitySkip 2 64 (Tensor.full [2] 32)) ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes (idBranch (branchCfg 0)) ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes (idBranch (branchCfg 2))) =
      [] ++ (branchState 64 64 ++ branchState 64 64) := by
  rw [identitySkip_stateShapes, idBranch_stateShapes, idBranch_stateShapes]

/-- Stride-one width-changing block: 9 + 14 + 14 state references. -/
theorem proj1_stateShapes :
    Runtime.Autograd.Model.Layers.Seq.stateShapes proj1Skip ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes (proj1Branch (branchCfg 0)) ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes (proj1Branch (branchCfg 2))) =
      [[32, 16, 1, 1], [32], [32, 16, 1, 1], [32], [64], [64], [64], [64], []] ++
        (branchState 16 64 ++ branchState 16 64) := by
  rw [proj1Skip_stateShapes, proj1Branch_stateShapes, proj1Branch_stateShapes]

/-- Stride-two block: 9 + 14 + 14 state references. -/
theorem proj2_stateShapes :
    Runtime.Autograd.Model.Layers.Seq.stateShapes proj2Skip ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes (proj2Branch (branchCfg 0)) ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes (proj2Branch (branchCfg 2))) =
      [[64, 64, 1, 1], [64], [64, 64, 1, 1], [64], [128], [128], [128], [128], []] ++
        (branchState 64 128 ++ branchState 64 128) := by
  rw [proj2Skip_stateShapes, proj2Branch_stateShapes, proj2Branch_stateShapes]

/-! ### Block gradient flags, in the same order -/

theorem identity64_requiresGrad :
    blockRequiresGrad (identitySkip 2 64 (Tensor.full [2] 32)) (idBranch (branchCfg 0))
        (idBranch (branchCfg 2)) =
      #[] ++ (branchFlags ++ branchFlags) := by
  first
    | rfl
    | decide

theorem proj1_requiresGrad :
    blockRequiresGrad proj1Skip (proj1Branch (branchCfg 0)) (proj1Branch (branchCfg 2)) =
      #[true, true, true, true, true, true, false, false, false] ++
        (branchFlags ++ branchFlags) := by
  first
    | rfl
    | decide

theorem proj2_requiresGrad :
    blockRequiresGrad proj2Skip (proj2Branch (branchCfg 0)) (proj2Branch (branchCfg 2)) =
      #[true, true, true, true, true, true, false, false, false] ++
        (branchFlags ++ branchFlags) := by
  first
    | rfl
    | decide

/-! ### Failed input index stays an error

Each block receives its state references 0, 1, … from
`ModernShakeConvolutionChecks.refsFrom`, then the invalid input id 99. The
selection function `choose` is arbitrary.

- In the identity block, the aligned identity skip performs no index check. The
  first check is the first branch's ReLU.
- In the projection blocks, the skip runs first. Its ReLU fails before any
  branch runs.

In every case the error is returned unchanged. -/

/-- Graph inputs of the identity block: 28 state tensors, then the input. -/
abbrev Γid : List Shape :=
  (Runtime.Autograd.Model.Layers.Seq.stateShapes (identitySkip 2 64 (Tensor.full [2] 32)) ++
      (Runtime.Autograd.Model.Layers.Seq.stateShapes (idBranch (branchCfg 0)) ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes (idBranch (branchCfg 2)))) ++
    [ModernShakeConvolution.inputShape 2 64 (Tensor.full [2] 32)]

/-- Graph inputs of the stride-one projection block: 37 state tensors, then the
input. -/
abbrev Γp1 : List Shape :=
  (Runtime.Autograd.Model.Layers.Seq.stateShapes proj1Skip ++
      (Runtime.Autograd.Model.Layers.Seq.stateShapes (proj1Branch (branchCfg 0)) ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes (proj1Branch (branchCfg 2)))) ++
    [ModernShakeConvolution.inputShape 2 16 (Tensor.full [2] 32)]

/-- Graph inputs of the stride-two projection block: 37 state tensors, then the
input. -/
abbrev Γp2 : List Shape :=
  (Runtime.Autograd.Model.Layers.Seq.stateShapes proj2Skip ++
      (Runtime.Autograd.Model.Layers.Seq.stateShapes (proj2Branch (branchCfg 0)) ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes (proj2Branch (branchCfg 2)))) ++
    [ModernShakeConvolution.inputShape 2 64 (Tensor.full [2] 32)]

theorem identity64_invalid_input (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α
      (ModernShakeConvolution.outShape 2 64 (Tensor.full [2] 32) 1)) :
    GraphM.run
        (identityBlock (α := α) (Δ := Δ) (Γ := Γid) 2 64 (Tensor.full [2] 32)
          (branchCfg 0) (branchCfg 2)
          ModernShakeConvolutionChecks.wf_stride1_mid ModernShakeConvolutionChecks.wf_stride1_out
          mode choose (ModernShakeConvolutionChecks.refsFrom _ 0)
          ({ id := 99 } : GraphM.Var
            (ModernShakeConvolution.inputShape 2 64 (Tensor.full [2] 32)))) =
      .error "typed GraphM: invalid id=99 for ctxLen=29" := by
  cases mode <;> rfl

theorem proj1_invalid_input (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α
      (ModernShakeConvolution.outShape 2 (32 + 32) (Tensor.full [2] 32) 1)) :
    GraphM.run
        (projectionBlock (α := α) (Δ := Δ) (Γ := Γp1) 2 16 32 32 32 (by decide) (by decide)
          (Tensor.full [2] 32) ModernShakeShortcutChecks.size32 1 shortcutCfg
          (branchCfg 0) (branchCfg 2) wf_proj1 align_stride1
          ModernShakeConvolutionChecks.wf_stride1_mid ModernShakeConvolutionChecks.wf_stride1_out
          mode choose (ModernShakeConvolutionChecks.refsFrom _ 0)
          ({ id := 99 } : GraphM.Var
            (ModernShakeConvolution.inputShape 2 16 (Tensor.full [2] 32)))) =
      .error "typed GraphM: invalid id=99 for ctxLen=38" := by
  cases mode <;> rfl

theorem proj2_invalid_input (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α
      (ModernShakeConvolution.outShape 2 (64 + 64) (Tensor.full [2] 32) 2)) :
    GraphM.run
        (projectionBlock (α := α) (Δ := Δ) (Γ := Γp2) 2 64 64 32 32 (by decide) (by decide)
          (Tensor.full [2] 32) ModernShakeShortcutChecks.size32 2 shortcutCfg
          (branchCfg 0) (branchCfg 2) ModernShakeShortcutChecks.wf_proj align_stride2
          ModernShakeConvolutionChecks.wf_stride2_mid ModernShakeConvolutionChecks.wf_stride2_out
          mode choose (ModernShakeConvolutionChecks.refsFrom _ 0)
          ({ id := 99 } : GraphM.Var
            (ModernShakeConvolution.inputShape 2 64 (Tensor.full [2] 32)))) =
      .error "typed GraphM: invalid id=99 for ctxLen=38" := by
  cases mode <;> rfl

end ModernShakeConcreteBlockChecks
