import ModernShakeConcreteBlock
import NN.API.Neural.Impl

/-!
The retained modern CIFAR-10 classifier: depth 26, width factor four,
two-branch Shake-Shake residual blocks. It is assembled in the pinned
typed-graph builder `GraphM.MWith α Δ Γ` from the frozen definitions of
`ModernShakeConcreteBlock` (blocks), `ModernShakeConvolution` (branches),
`ModernShakeShortcut` (shortcuts), `ModernShakeBranches` (`runBranch`) and
`ModernShakeSelected` (the selected Shake node inside every block).

**Structure.** `tree-0ae5185/models/shakeshake.lua:62-76`, with
`shakeshakeblock.lua` for the block. Depth 26 gives `(26 - 2) / 6 = 4` blocks
per group; width factor four gives the group widths 64, 128 and 256.

1. Stem (`shakeStem`): library `conv` 3 → 16, 3x3, stride one, padding one,
   then library `batchNorm` over 16 channels. There is no stem ReLU.
2. Group one, Lua `layer(block, 16, 64, 4, 1)`: block 0 is a projection block
   16 → 64 at stride one; blocks 1–3 are 64 → 64 identity blocks on 32x32.
3. Group two, `layer(block, 64, 128, 4, 2)`: block 4 is a projection block
   64 → 128 at stride two, 32x32 → 16x16; blocks 5–7 are identity blocks.
4. Group three, `layer(block, 128, 256, 4, 2)`: block 8 is a projection block
   128 → 256 at stride two, 16x16 → 8x8; blocks 9–11 are identity blocks.
5. Head (`shakeHead`): library `relu`; library `avgPool` with an 8x8 kernel,
   stride one and no padding; library `flattenAfter [B]`, one row per
   example; library `linear` from the 256 flattened features to 10 scores.

The first block of each group changes width, so it has the frozen projection
shortcut (`shakeshakeblock.lua:64-88`); the other nine blocks have the
identity shortcut. The library's single-branch ResNet constructor is not used.

**Composition.** `shakeClassifier` runs the stem, `shakeGroup` three times and
the head, in that order, under one explicit `Mode`, threading the builder
state. Equal shapes written differently by consecutive components are
connected by `castVar`, which appends no node and keeps the identifier. The
input is `[B, 3, 32, 32]` and the output is `[B, 10]`.

**Configuration.** `ClassifierConfig` supplies, by block index, every
convolution seed and weight scheme, every normalization momentum and epsilon,
and the head's weight and bias seeds and schemes. No value is chosen here.
Library-fixed initial values remain: convolution biases start at zero (the
historical code removes them), normalization scale and running variance start
at one, normalization bias and running mean start at zero. No scheme is
identified with a historical initializer.

**Coefficient selection.** `BlockSelection` has one selector per block. The
selector of block `k` is the field with index `k` (`block0` … `block11`), and
no other block reads it. Its forward `alpha` and prescribed reverse `beta`
are read from the environment of each later execution. The mode does not fix
the coefficients: in `.eval` the nodes still read the supplied selectors. No
generator, draw schedule, distribution or reuse rule is modeled.

**State.** References are ordered: stem, blocks 0–11 (each with its skip,
first branch and second branch), head. They are divided by the library's
`RefList.split`. `classifierRequiresGrad` and `classifierInitState` are the
library's flags and initial values in the same order; buffers carry `false`.
Builder observers registered in `.train` are deferred closures, not executed
buffer updates, and configuration values are not updated buffers.

**Not included.** Coefficient generation, persistent buffer updates,
`Seq.validate`, a loss, a reverse sweep, a trainer, native arithmetic, and
any equivalence with the historical Lua execution.
-/

namespace ModernShakeClassifier

open Spec TorchLean TorchLean.Tensor
open Runtime.Autograd.TypedGraph

/-! ### Grids and geometry -/

/-- The input grid and the grid of group one, 32x32. -/
abbrev size32 : Tensor Nat [2] := Tensor.full [2] 32

/-- The grid of group two, 16x16. -/
abbrev size16 : Tensor Nat [2] := Tensor.full [2] 16

/-- The grid of group three, 8x8. -/
abbrev size8 : Tensor Nat [2] := Tensor.full [2] 8

/-- The head's average-pooling kernel, 8x8 (`Avg(8, 8, 1, 1)`). -/
abbrev kernel8 : Tensor Nat [2] := Tensor.full [2] 8

/-- A filled two-axis grid reads out as the shape `[n, n]`. -/
theorem grid_to_shape (n : Nat) : (Tensor.full [2] n).to Shape = [n, n] := by
  first
    | (rw [TorchLean.Tensor.to_shape_full] <;> rfl)
    | simp [Spec.Shape.ofList, List.replicate]

/-- Two positive leading extents over a positive filled grid are well formed. -/
theorem wf_grid (B C n : Nat) (hB : 0 < B) (hC : 0 < C) (hn : 0 < n) :
    (Shape.dim B (Shape.dim C ((Tensor.full [2] n).to Shape))).wellFormed := by
  rw [grid_to_shape]
  first
    | exact ⟨hB, hC, hn, hn, trivial⟩
    | simp [Spec.Shape.wellFormed, hB, hC, hn]

/-- Well-formedness over a grid proved equal to a filled grid. -/
theorem wf_of_grid (B C n : Nat) (t : Tensor Nat [2]) (h : t = Tensor.full [2] n)
    (hB : 0 < B) (hC : 0 < C) (hn : 0 < n) :
    (Shape.dim B (Shape.dim C (t.to Shape))).wellFormed := by
  rw [h]
  exact wf_grid B C n hB hC hn

/-- Both branch convolutions at stride one keep the grid (frozen
`outSpatial_eq` and `midSpatial_unit`). -/
theorem out_spatial_one (s : Tensor Nat [2]) :
    ModernShakeConvolution.outSpatial s 1 = s := by
  rw [ModernShakeConvolution.outSpatial_eq, ModernShakeConcreteBlock.midSpatial_unit]

/-- The first branch convolution (3x3, padding one) on a filled grid. -/
theorem mid_spatial_full (n stride : Nat) :
    ModernShakeConvolution.midSpatial (Tensor.full [2] n) stride =
      Tensor.full [2] (Spec.Shape.slidingWindowOutDim n 3 stride 1) := by
  apply TorchLean.Tensor.ext_vector
  intro i
  simp [ModernShakeConvolution.midSpatial, Spec.convOutSpatial,
    ModernShakeConvolution.kernel3, ModernShakeConvolution.strideOf,
    ModernShakeConvolution.pad1]

/-- The shortcut's 1x1, unpadded pooling on a filled grid. -/
theorem pooled_spatial_full (n stride : Nat) :
    ModernShakeShortcut.pooledSpatial (Tensor.full [2] n) stride =
      Tensor.full [2] (Spec.poolOutDim n 1 stride 0) := by
  apply TorchLean.Tensor.ext_vector
  intro i
  simp [ModernShakeShortcut.pooledSpatial, Spec.poolOutSpatialPad,
    ModernShakeShortcut.kernel1, ModernShakeConvolution.strideOf,
    ModernShakeShortcut.pad0]

theorem conv_32_2 : Spec.Shape.slidingWindowOutDim 32 3 2 1 = 16 := by
  first
    | rfl
    | decide
    | simp [Spec.Shape.slidingWindowOutDim]

theorem conv_16_2 : Spec.Shape.slidingWindowOutDim 16 3 2 1 = 8 := by
  first
    | rfl
    | decide
    | simp [Spec.Shape.slidingWindowOutDim]

theorem pool_32_1 : Spec.poolOutDim 32 1 1 0 = 32 := by
  first
    | rfl
    | decide
    | simp [Spec.poolOutDim, Spec.Shape.slidingWindowOutDim]

theorem pool_32_2 : Spec.poolOutDim 32 1 2 0 = 16 := by
  first
    | rfl
    | decide
    | simp [Spec.poolOutDim, Spec.Shape.slidingWindowOutDim]

theorem pool_16_2 : Spec.poolOutDim 16 1 2 0 = 8 := by
  first
    | rfl
    | decide
    | simp [Spec.poolOutDim, Spec.Shape.slidingWindowOutDim]

theorem mid_32_2 : ModernShakeConvolution.midSpatial size32 2 = size16 := by
  rw [mid_spatial_full, conv_32_2]

theorem mid_16_2 : ModernShakeConvolution.midSpatial size16 2 = size8 := by
  rw [mid_spatial_full, conv_16_2]

theorem out_32_2 : ModernShakeConvolution.outSpatial size32 2 = size16 := by
  rw [ModernShakeConvolution.outSpatial_eq, mid_32_2]

theorem out_16_2 : ModernShakeConvolution.outSpatial size16 2 = size8 := by
  rw [ModernShakeConvolution.outSpatial_eq, mid_16_2]

theorem skip_32_1 : ModernShakeShortcut.outSpatial size32 1 = size32 := by
  rw [ModernShakeShortcut.outSpatial_eq, pooled_spatial_full, pool_32_1]

theorem skip_32_2 : ModernShakeShortcut.outSpatial size32 2 = size16 := by
  rw [ModernShakeShortcut.outSpatial_eq, pooled_spatial_full, pool_32_2]

theorem skip_16_2 : ModernShakeShortcut.outSpatial size16 2 = size8 := by
  rw [ModernShakeShortcut.outSpatial_eq, pooled_spatial_full, pool_16_2]

theorem mid_wf (B C : Nat) (s : Tensor Nat [2]) (stride n : Nat)
    (h : ModernShakeConvolution.midSpatial s stride = Tensor.full [2] n)
    (hB : 0 < B) (hC : 0 < C) (hn : 0 < n) :
    (ModernShakeConvolution.midShape B C s stride).wellFormed :=
  wf_of_grid B C n (ModernShakeConvolution.midSpatial s stride) h hB hC hn

theorem out_wf (B C : Nat) (s : Tensor Nat [2]) (stride n : Nat)
    (h : ModernShakeConvolution.outSpatial s stride = Tensor.full [2] n)
    (hB : 0 < B) (hC : 0 < C) (hn : 0 < n) :
    (ModernShakeConvolution.outShape B C s stride).wellFormed :=
  wf_of_grid B C n (ModernShakeConvolution.outSpatial s stride) h hB hC hn

theorem proj_wf (B halfC : Nat) (s : Tensor Nat [2]) (stride n : Nat)
    (h : ModernShakeShortcut.outSpatial s stride = Tensor.full [2] n)
    (hB : 0 < B) (hC : 0 < halfC + halfC) (hn : 0 < n) :
    (ModernShakeShortcut.projShape B halfC s stride).wellFormed :=
  wf_of_grid B (halfC + halfC) n (ModernShakeShortcut.outSpatial s stride) h hB hC hn

/-- The projection shortcut and the branches end on the same grid. -/
theorem proj_align (B halfC : Nat) (s t : Tensor Nat [2]) (stride : Nat)
    (hSkip : ModernShakeShortcut.outSpatial s stride = t)
    (hBranch : ModernShakeConvolution.outSpatial s stride = t) :
    ModernShakeShortcut.projShape B halfC s stride =
      ModernShakeConvolution.outShape B (halfC + halfC) s stride := by
  show Shape.dim B (Shape.dim (halfC + halfC)
      ((ModernShakeShortcut.outSpatial s stride).to Shape)) =
    Shape.dim B (Shape.dim (halfC + halfC)
      ((ModernShakeConvolution.outSpatial s stride).to Shape))
  rw [hSkip, hBranch]

/-- A projection block's output is the input of the identity blocks after it. -/
theorem group_next (B halfC outC : Nat) (s t : Tensor Nat [2]) (stride : Nat)
    (h : ModernShakeConvolution.outSpatial s stride = t) (hC : halfC + halfC = outC) :
    ModernShakeConvolution.outShape B (halfC + halfC) s stride =
      ModernShakeConvolution.inputShape B outC t := by
  show Shape.dim B (Shape.dim (halfC + halfC)
      ((ModernShakeConvolution.outSpatial s stride).to Shape)) =
    ((t.to Shape).prependDim outC).prependDim B
  rw [h, hC]

/-! ### Reference casts -/

/-- Retype a graph reference along a proved shape equality. No node is
appended and the identifier is kept (`castVar_id`); this is the reference-level
form of the frozen `alignLayer` forward. -/
def castVar {s t : Shape} (h : s = t) (v : GraphM.Var s) : GraphM.Var t :=
  h ▸ v

theorem castVar_id {s t : Shape} (h : s = t) (v : GraphM.Var s) :
    (castVar h v).id = v.id := by
  subst h
  rfl

/-! ### Supplied configuration and coefficient selection -/

/-- Stem convolution seed and weight scheme; stem normalization momentum and
epsilon. -/
structure StemConfig where
  seed : Nat
  init : Runtime.Autograd.Torch.Init.Scheme
  momentum : Float
  eps : Rat

/-- The two convolutional branches of one block, first then second. -/
structure BlockConfig where
  first : ModernShakeConcreteBlock.BranchConfig
  second : ModernShakeConcreteBlock.BranchConfig

/-- Seeds and schemes of the head's linear weight and bias. -/
structure HeadConfig where
  weightSeed : Nat
  biasSeed : Nat
  weightInit : Runtime.Autograd.Torch.Init.Scheme
  biasInit : Runtime.Autograd.Torch.Init.Scheme

/-- The complete supplied configuration. `blocks k` configures block `k`;
`shortcuts g` configures the projection shortcut of group `g`, which belongs to
block `4 * g`. -/
structure ClassifierConfig where
  stem : StemConfig
  blocks : Fin 12 → BlockConfig
  shortcuts : Fin 3 → ModernShakeConcreteBlock.ShortcutConfig
  head : HeadConfig

/-- One coefficient selector per block, typed by that block's output shape as
written by the frozen builder. -/
structure BlockSelection (α Δ : Type) [Storage α] (B : Nat) where
  block0 : Δ → ModernShakeGraph.Environment α
    (ModernShakeConvolution.outShape B (32 + 32) size32 1)
  block1 : Δ → ModernShakeGraph.Environment α
    (ModernShakeConvolution.outShape B 64 size32 1)
  block2 : Δ → ModernShakeGraph.Environment α
    (ModernShakeConvolution.outShape B 64 size32 1)
  block3 : Δ → ModernShakeGraph.Environment α
    (ModernShakeConvolution.outShape B 64 size32 1)
  block4 : Δ → ModernShakeGraph.Environment α
    (ModernShakeConvolution.outShape B (64 + 64) size32 2)
  block5 : Δ → ModernShakeGraph.Environment α
    (ModernShakeConvolution.outShape B 128 size16 1)
  block6 : Δ → ModernShakeGraph.Environment α
    (ModernShakeConvolution.outShape B 128 size16 1)
  block7 : Δ → ModernShakeGraph.Environment α
    (ModernShakeConvolution.outShape B 128 size16 1)
  block8 : Δ → ModernShakeGraph.Environment α
    (ModernShakeConvolution.outShape B (128 + 128) size16 2)
  block9 : Δ → ModernShakeGraph.Environment α
    (ModernShakeConvolution.outShape B 256 size8 1)
  block10 : Δ → ModernShakeGraph.Environment α
    (ModernShakeConvolution.outShape B 256 size8 1)
  block11 : Δ → ModernShakeGraph.Environment α
    (ModernShakeConvolution.outShape B 256 size8 1)

/-! ### One group of four blocks -/

/-- Static geometry of one group, as required by the frozen block builders:
`inC` channels on `inSize`, a projection block to `halfC + halfC` channels at
`stride`, then identity blocks of `outC` channels on `outSize`. -/
structure GroupGeometry (B inC halfC outC : Nat) (inSize : Tensor Nat [2]) (stride : Nat)
    (outSize : Tensor Nat [2]) where
  height : Nat
  width : Nat
  height_pos : 0 < height
  width_pos : 0 < width
  size_eq : inSize.to Shape = [height, width]
  wf_proj : (ModernShakeShortcut.projShape B halfC inSize stride).wellFormed
  align : ModernShakeShortcut.projShape B halfC inSize stride =
    ModernShakeConvolution.outShape B (halfC + halfC) inSize stride
  wf_mid : (ModernShakeConvolution.midShape B (halfC + halfC) inSize stride).wellFormed
  wf_out : (ModernShakeConvolution.outShape B (halfC + halfC) inSize stride).wellFormed
  wf_midId : (ModernShakeConvolution.midShape B outC outSize 1).wellFormed
  wf_outId : (ModernShakeConvolution.outShape B outC outSize 1).wellFormed
  next : ModernShakeConvolution.outShape B (halfC + halfC) inSize stride =
    ModernShakeConvolution.inputShape B outC outSize

section Group

variable {B inC halfC outC : Nat} {inSize : Tensor Nat [2]} {stride : Nat}
  {outSize : Tensor Nat [2]}

/-- The aligned projection shortcut of a group's first block. -/
abbrev groupSkip (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) :
    Runtime.Autograd.Model.Layers.Seq (ModernShakeConvolution.inputShape B inC inSize)
      (ModernShakeConvolution.outShape B (halfC + halfC) inSize stride) :=
  ModernShakeConcreteBlock.projectionSkip B inC halfC g.height g.width g.height_pos
    g.width_pos inSize g.size_eq stride cfgS g.wf_proj g.align

/-- A convolutional branch of a group's first block. -/
abbrev groupProjBranch (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfg : ModernShakeConcreteBlock.BranchConfig) :
    Runtime.Autograd.Model.Layers.Seq (ModernShakeConvolution.inputShape B inC inSize)
      (ModernShakeConvolution.outShape B (halfC + halfC) inSize stride) :=
  ModernShakeConcreteBlock.convBranch B inC (halfC + halfC) inSize stride cfg g.wf_mid g.wf_out

/-- A convolutional branch of one of a group's identity blocks. -/
abbrev groupIdBranch (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfg : ModernShakeConcreteBlock.BranchConfig) :
    Runtime.Autograd.Model.Layers.Seq (ModernShakeConvolution.inputShape B outC outSize)
      (ModernShakeConvolution.outShape B outC outSize 1) :=
  ModernShakeConcreteBlock.convBranch B outC outC outSize 1 cfg g.wf_midId g.wf_outId

/-- State of a group's first block, in its reference order: shortcut, first
branch, second branch. -/
abbrev projectionShapes (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg : BlockConfig) : List Shape :=
  Runtime.Autograd.Model.Layers.Seq.stateShapes (groupSkip g cfgS) ++
    (Runtime.Autograd.Model.Layers.Seq.stateShapes (groupProjBranch g cfg.first) ++
      Runtime.Autograd.Model.Layers.Seq.stateShapes (groupProjBranch g cfg.second))

/-- State of one identity block: the empty shortcut state, then both branches. -/
abbrev identityShapes (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfg : BlockConfig) : List Shape :=
  Runtime.Autograd.Model.Layers.Seq.stateShapes
      (ModernShakeConcreteBlock.identitySkip B outC outSize) ++
    (Runtime.Autograd.Model.Layers.Seq.stateShapes (groupIdBranch g cfg.first) ++
      Runtime.Autograd.Model.Layers.Seq.stateShapes (groupIdBranch g cfg.second))

end Group

end ModernShakeClassifier

/-! ### Explicit state lists of the group blocks

The following eight declarations keep the names, statements and proofs they
had in `ModernClassifierStateTransport`. They are declared here, before
`ModernShakeClassifier.groupShapes`, so that the two compiler simplification
lemmas after them can use the equalities before `groupShapes` and its
consumers are compiled. -/

namespace ModernClassifierStateTransport

open Spec TorchLean TorchLean.Tensor
open ModernShakeClassifier

/-- State of one convolutional branch `inC → outC`: the right-hand side of the
frozen `ModernShakeConvolution.branch_stateShapes`. First convolution weight
and bias, first normalization scale, bias, running mean, running variance and
momentum, then the same seven entries for the second convolution and
normalization. -/
abbrev branchStateShapes (inC outC : Nat) : List Shape :=
  [((ModernShakeConvolution.kernel3.to Shape).prependDim inC).prependDim outC, [outC],
    [outC], [outC], [outC], [outC], [],
    ((ModernShakeConvolution.kernel3.to Shape).prependDim outC).prependDim outC, [outC],
    [outC], [outC], [outC], [outC], []]

/-- State of the projection shortcut on `inC` channels with `halfC` channels
per path: the right-hand side of the frozen
`ModernShakeShortcut.projection_stateShapes`. -/
abbrev shortcutStateShapes (inC halfC : Nat) : List Shape :=
  [((ModernShakeShortcut.kernel1.to Shape).prependDim inC).prependDim halfC, [halfC],
    ((ModernShakeShortcut.kernel1.to Shape).prependDim inC).prependDim halfC, [halfC],
    [halfC + halfC], [halfC + halfC], [halfC + halfC], [halfC + halfC], []]

/-- State of a group's first block: shortcut, first branch, second branch. -/
abbrev projectionBlockStateShapes (inC halfC : Nat) : List Shape :=
  shortcutStateShapes inC halfC ++
    (branchStateShapes inC (halfC + halfC) ++ branchStateShapes inC (halfC + halfC))

/-- State of an identity block of width `C`. The identity shortcut owns no
state, so only the two branches remain. -/
abbrev identityBlockStateShapes (C : Nat) : List Shape :=
  branchStateShapes C C ++ branchStateShapes C C

/-- A frozen convolutional branch owns the batch-free branch state. This is
`ModernShakeConvolution.branch_stateShapes`, read through `convBranch`. -/
theorem convBranch_stateShapes (B inC outC : Nat) (inputSize : Tensor Nat [2]) (stride : Nat)
    (cfg : ModernShakeConcreteBlock.BranchConfig)
    (hMid : (ModernShakeConvolution.midShape B outC inputSize stride).wellFormed)
    (hOut : (ModernShakeConvolution.outShape B outC inputSize stride).wellFormed) :
    Runtime.Autograd.Model.Layers.Seq.stateShapes
        (ModernShakeConcreteBlock.convBranch B inC outC inputSize stride cfg hMid hOut) =
      branchStateShapes inC outC :=
  ModernShakeConvolution.branch_stateShapes B inC outC inputSize stride cfg.seed₁ cfg.seed₂
    cfg.init₁ cfg.init₂ cfg.momentum₁ cfg.momentum₂ cfg.eps₁ cfg.eps₂ hMid hOut

section Group

variable {B inC halfC outC : Nat} {inSize : Tensor Nat [2]} {stride : Nat}
  {outSize : Tensor Nat [2]}

/-- The aligned projection shortcut of a group's first block owns the
batch-free shortcut state (`projectionSkip_stateShapes`, then
`projection_stateShapes`). -/
theorem groupSkip_stateShapes (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) :
    Runtime.Autograd.Model.Layers.Seq.stateShapes (groupSkip g cfgS) =
      shortcutStateShapes inC halfC := by
  first
    | rw [ModernShakeConcreteBlock.projectionSkip_stateShapes,
        ModernShakeShortcut.projection_stateShapes, List.append_nil] <;> rfl
    | rfl

/-- A group's first block owns the batch-free projection-block state. -/
theorem projectionShapes_eq (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg : BlockConfig) :
    projectionShapes g cfgS cfg = projectionBlockStateShapes inC halfC := by
  first
    | show Runtime.Autograd.Model.Layers.Seq.stateShapes (groupSkip g cfgS) ++
          (Runtime.Autograd.Model.Layers.Seq.stateShapes (groupProjBranch g cfg.first) ++
            Runtime.Autograd.Model.Layers.Seq.stateShapes (groupProjBranch g cfg.second)) = _
      rw [groupSkip_stateShapes g cfgS, convBranch_stateShapes, convBranch_stateShapes] <;> rfl
    | rfl

/-- An identity block owns the batch-free identity-block state
(`identitySkip_stateShapes`, then both branches). -/
theorem identityShapes_eq (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfg : BlockConfig) :
    identityShapes g cfg = identityBlockStateShapes outC := by
  first
    | show Runtime.Autograd.Model.Layers.Seq.stateShapes
            (ModernShakeConcreteBlock.identitySkip B outC outSize) ++
          (Runtime.Autograd.Model.Layers.Seq.stateShapes (groupIdBranch g cfg.first) ++
            Runtime.Autograd.Model.Layers.Seq.stateShapes (groupIdBranch g cfg.second)) = _
      rw [ModernShakeConcreteBlock.identitySkip_stateShapes, convBranch_stateShapes,
        convBranch_stateShapes, List.nil_append] <;> rfl
    | rfl

end Group

end ModernClassifierStateTransport

namespace ModernShakeClassifier

open Spec TorchLean TorchLean.Tensor
open Runtime.Autograd.TypedGraph

section Group

variable {B inC halfC outC : Nat} {inSize : Tensor Nat [2]} {stride : Nat}
  {outSize : Tensor Nat [2]}

/-! ### Compiled state lists of the group blocks

`projectionShapes` and `identityShapes` read the state lists of constructed
layers. In code compiled after the two `@[csimp]` lemmas below, both are
computed from the explicit lists instead, by the proved equalities
`ModernClassifierStateTransport.projectionShapes_eq` and
`ModernClassifierStateTransport.identityShapes_eq`. The type theory is
unchanged. Code compiled before the lemmas, including `projectionShapes` and
`identityShapes` themselves, keeps its compiled form. -/

/-- The explicit state list of a group's first block,
`ModernClassifierStateTransport.projectionBlockStateShapes inC halfC`, with
the signature of `projectionShapes`. It constructs no layer. -/
def projectionShapesImpl (_g : GroupGeometry B inC halfC outC inSize stride outSize)
    (_cfgS : ModernShakeConcreteBlock.ShortcutConfig) (_cfg : BlockConfig) : List Shape :=
  ModernClassifierStateTransport.projectionBlockStateShapes inC halfC

/-- The explicit state list of an identity block,
`ModernClassifierStateTransport.identityBlockStateShapes outC`, with the
signature of `identityShapes`. It constructs no layer. -/
def identityShapesImpl (_g : GroupGeometry B inC halfC outC inSize stride outSize)
    (_cfg : BlockConfig) : List Shape :=
  ModernClassifierStateTransport.identityBlockStateShapes outC

/-- Code compiled after this lemma computes `projectionShapes` as
`projectionShapesImpl` (`ModernClassifierStateTransport.projectionShapes_eq`). -/
@[csimp] theorem projectionShapes_csimp : @projectionShapes = @projectionShapesImpl := by
  funext _ _ _ _ _ _ _ g cfgS cfg
  exact ModernClassifierStateTransport.projectionShapes_eq g cfgS cfg

/-- Code compiled after this lemma computes `identityShapes` as
`identityShapesImpl` (`ModernClassifierStateTransport.identityShapes_eq`). -/
@[csimp] theorem identityShapes_csimp : @identityShapes = @identityShapesImpl := by
  funext _ _ _ _ _ _ _ g cfg
  exact ModernClassifierStateTransport.identityShapes_eq g cfg

/-- State of a group: its four blocks in order. -/
abbrev groupShapes (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg₀ cfg₁ cfg₂ cfg₃ : BlockConfig) :
    List Shape :=
  projectionShapes g cfgS cfg₀ ++
    (identityShapes g cfg₁ ++ (identityShapes g cfg₂ ++ identityShapes g cfg₃))

/-- The library's split of a group's references into its four blocks. -/
def groupRefs (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg₀ cfg₁ cfg₂ cfg₃ : BlockConfig)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var (groupShapes g cfgS cfg₀ cfg₁ cfg₂ cfg₃)) :
    Runtime.Autograd.Torch.RefList GraphM.Var (projectionShapes g cfgS cfg₀) ×
      Runtime.Autograd.Torch.RefList GraphM.Var (identityShapes g cfg₁) ×
      Runtime.Autograd.Torch.RefList GraphM.Var (identityShapes g cfg₂) ×
      Runtime.Autograd.Torch.RefList GraphM.Var (identityShapes g cfg₃) :=
  let r₀ := Runtime.Autograd.Torch.RefList.split (Ref := GraphM.Var)
    (ss₁ := projectionShapes g cfgS cfg₀)
    (ss₂ := identityShapes g cfg₁ ++ (identityShapes g cfg₂ ++ identityShapes g cfg₃)) ps
  let r₁ := Runtime.Autograd.Torch.RefList.split (Ref := GraphM.Var)
    (ss₁ := identityShapes g cfg₁)
    (ss₂ := identityShapes g cfg₂ ++ identityShapes g cfg₃) r₀.2
  let r₂ := Runtime.Autograd.Torch.RefList.split (Ref := GraphM.Var)
    (ss₁ := identityShapes g cfg₂) (ss₂ := identityShapes g cfg₃) r₁.2
  (r₀.1, r₁.1, r₂.1, r₂.2)

/-- Each block of a group receives exactly its own supplied references. -/
theorem groupRefs_append (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg₀ cfg₁ cfg₂ cfg₃ : BlockConfig)
    (r₀ : Runtime.Autograd.Torch.RefList GraphM.Var (projectionShapes g cfgS cfg₀))
    (r₁ : Runtime.Autograd.Torch.RefList GraphM.Var (identityShapes g cfg₁))
    (r₂ : Runtime.Autograd.Torch.RefList GraphM.Var (identityShapes g cfg₂))
    (r₃ : Runtime.Autograd.Torch.RefList GraphM.Var (identityShapes g cfg₃)) :
    groupRefs g cfgS cfg₀ cfg₁ cfg₂ cfg₃
        (Runtime.Autograd.Torch.RefList.append r₀
          (Runtime.Autograd.Torch.RefList.append r₁
            (Runtime.Autograd.Torch.RefList.append r₂ r₃))) =
      (r₀, r₁, r₂, r₃) := by
  first
    | simp only [groupRefs, Runtime.Autograd.Torch.RefList.split_append]
    | simp [groupRefs]

/-- Gradient flags of a group, in its reference order (library
`Seq.requiresGrad`, joined by the frozen `blockRequiresGrad`). -/
def groupRequiresGrad (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg₀ cfg₁ cfg₂ cfg₃ : BlockConfig) :
    Array Bool :=
  ModernShakeConcreteBlock.blockRequiresGrad (groupSkip g cfgS)
      (groupProjBranch g cfg₀.first) (groupProjBranch g cfg₀.second) ++
    (ModernShakeConcreteBlock.blockRequiresGrad
        (ModernShakeConcreteBlock.identitySkip B outC outSize)
        (groupIdBranch g cfg₁.first) (groupIdBranch g cfg₁.second) ++
      (ModernShakeConcreteBlock.blockRequiresGrad
          (ModernShakeConcreteBlock.identitySkip B outC outSize)
          (groupIdBranch g cfg₂.first) (groupIdBranch g cfg₂.second) ++
        ModernShakeConcreteBlock.blockRequiresGrad
          (ModernShakeConcreteBlock.identitySkip B outC outSize)
          (groupIdBranch g cfg₃.first) (groupIdBranch g cfg₃.second)))

/-- Library initial values of a group's state, in its reference order (frozen
`blockInitState`, joined by `TensorPack.append`). -/
def groupInitState (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg₀ cfg₁ cfg₂ cfg₃ : BlockConfig) :
    TorchLean.TensorPack Float (groupShapes g cfgS cfg₀ cfg₁ cfg₂ cfg₃) :=
  TorchLean.TensorPack.append
    (ModernShakeConcreteBlock.blockInitState (groupSkip g cfgS)
      (groupProjBranch g cfg₀.first) (groupProjBranch g cfg₀.second))
    (TorchLean.TensorPack.append
      (ModernShakeConcreteBlock.blockInitState
        (ModernShakeConcreteBlock.identitySkip B outC outSize)
        (groupIdBranch g cfg₁.first) (groupIdBranch g cfg₁.second))
      (TorchLean.TensorPack.append
        (ModernShakeConcreteBlock.blockInitState
          (ModernShakeConcreteBlock.identitySkip B outC outSize)
          (groupIdBranch g cfg₂.first) (groupIdBranch g cfg₂.second))
        (ModernShakeConcreteBlock.blockInitState
          (ModernShakeConcreteBlock.identitySkip B outC outSize)
          (groupIdBranch g cfg₃.first) (groupIdBranch g cfg₃.second))))

/-- One group, as Lua `layer(block, inC, outC, 4, stride)`: the frozen
projection block (`inC → halfC + halfC` at `stride`), then three frozen
identity blocks of width `outC`. Each block reads only its own selector and its
own block of references. -/
def shakeGroup {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg₀ cfg₁ cfg₂ cfg₃ : BlockConfig)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose₀ : Δ → ModernShakeGraph.Environment α
      (ModernShakeConvolution.outShape B (halfC + halfC) inSize stride))
    (choose₁ choose₂ choose₃ : Δ → ModernShakeGraph.Environment α
      (ModernShakeConvolution.outShape B outC outSize 1))
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var (groupShapes g cfgS cfg₀ cfg₁ cfg₂ cfg₃))
    (x : GraphM.Var (ModernShakeConvolution.inputShape B inC inSize)) :
    GraphM.MWith α Δ Γ (GraphM.Var (ModernShakeConvolution.inputShape B outC outSize)) := do
  let refs := groupRefs g cfgS cfg₀ cfg₁ cfg₂ cfg₃ ps
  let y₀ ← ModernShakeConcreteBlock.projectionBlock (α := α) (Δ := Δ) (Γ := Γ) B inC halfC
    g.height g.width g.height_pos g.width_pos inSize g.size_eq stride cfgS cfg₀.first
    cfg₀.second g.wf_proj g.align g.wf_mid g.wf_out mode choose₀ refs.1 x
  let y₁ ← ModernShakeConcreteBlock.identityBlock (α := α) (Δ := Δ) (Γ := Γ) B outC outSize
    cfg₁.first cfg₁.second g.wf_midId g.wf_outId mode choose₁ refs.2.1 (castVar g.next y₀)
  let y₂ ← ModernShakeConcreteBlock.identityBlock (α := α) (Δ := Δ) (Γ := Γ) B outC outSize
    cfg₂.first cfg₂.second g.wf_midId g.wf_outId mode choose₂ refs.2.2.1
    (castVar (ModernShakeConcreteBlock.identity_alignment B outC outSize).symm y₁)
  let y₃ ← ModernShakeConcreteBlock.identityBlock (α := α) (Δ := Δ) (Γ := Γ) B outC outSize
    cfg₃.first cfg₃.second g.wf_midId g.wf_outId mode choose₃ refs.2.2.2
    (castVar (ModernShakeConcreteBlock.identity_alignment B outC outSize).symm y₂)
  pure (castVar (ModernShakeConcreteBlock.identity_alignment B outC outSize).symm y₃)

/-- Exact state-threaded decomposition of a group: the projection block from
the given state, then the three identity blocks, each from the state left by
the previous block, each on its own references and selector. -/
theorem shakeGroup_run {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg₀ cfg₁ cfg₂ cfg₃ : BlockConfig)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose₀ : Δ → ModernShakeGraph.Environment α
      (ModernShakeConvolution.outShape B (halfC + halfC) inSize stride))
    (choose₁ choose₂ choose₃ : Δ → ModernShakeGraph.Environment α
      (ModernShakeConvolution.outShape B outC outSize 1))
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var (groupShapes g cfgS cfg₀ cfg₁ cfg₂ cfg₃))
    (x : GraphM.Var (ModernShakeConvolution.inputShape B inC inSize))
    (state : GraphM.StateWith α Δ Γ) :
    StateT.run (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) g cfgS cfg₀ cfg₁ cfg₂ cfg₃ mode
        choose₀ choose₁ choose₂ choose₃ ps x) state =
      Except.bind
        (StateT.run (ModernShakeConcreteBlock.projectionBlock (α := α) (Δ := Δ) (Γ := Γ)
          B inC halfC g.height g.width g.height_pos g.width_pos inSize g.size_eq stride cfgS
          cfg₀.first cfg₀.second g.wf_proj g.align g.wf_mid g.wf_out mode choose₀
          (groupRefs g cfgS cfg₀ cfg₁ cfg₂ cfg₃ ps).1 x) state)
        (fun p₀ => Except.bind
          (StateT.run (ModernShakeConcreteBlock.identityBlock (α := α) (Δ := Δ) (Γ := Γ)
            B outC outSize cfg₁.first cfg₁.second g.wf_midId g.wf_outId mode choose₁
            (groupRefs g cfgS cfg₀ cfg₁ cfg₂ cfg₃ ps).2.1 (castVar g.next p₀.1)) p₀.2)
          (fun p₁ => Except.bind
            (StateT.run (ModernShakeConcreteBlock.identityBlock (α := α) (Δ := Δ) (Γ := Γ)
              B outC outSize cfg₂.first cfg₂.second g.wf_midId g.wf_outId mode choose₂
              (groupRefs g cfgS cfg₀ cfg₁ cfg₂ cfg₃ ps).2.2.1
              (castVar (ModernShakeConcreteBlock.identity_alignment B outC outSize).symm
                p₁.1)) p₁.2)
            (fun p₂ => Except.bind
              (StateT.run (ModernShakeConcreteBlock.identityBlock (α := α) (Δ := Δ)
                (Γ := Γ) B outC outSize cfg₃.first cfg₃.second g.wf_midId g.wf_outId mode
                choose₃ (groupRefs g cfgS cfg₀ cfg₁ cfg₂ cfg₃ ps).2.2.2
                (castVar (ModernShakeConcreteBlock.identity_alignment B outC outSize).symm
                  p₂.1)) p₂.2)
              (fun p₃ => Except.ok
                (castVar (ModernShakeConcreteBlock.identity_alignment B outC outSize).symm
                  p₃.1, p₃.2))))) := by
  rfl

end Group

/-! ### The three groups of the retained geometry -/

/-- Group one, Lua `layer(block, 16, 64, 4, 1)`: blocks 0–3 on 32x32. -/
def geometry₁ (B : Nat) (hB : 0 < B) : GroupGeometry B 16 32 64 size32 1 size32 where
  height := 32
  width := 32
  height_pos := by decide
  width_pos := by decide
  size_eq := grid_to_shape 32
  wf_proj := proj_wf B 32 size32 1 32 skip_32_1 hB (by decide) (by decide)
  align := proj_align B 32 size32 size32 1 skip_32_1 (out_spatial_one size32)
  wf_mid := mid_wf B (32 + 32) size32 1 32 (ModernShakeConcreteBlock.midSpatial_unit size32)
    hB (by decide) (by decide)
  wf_out := out_wf B (32 + 32) size32 1 32 (out_spatial_one size32) hB (by decide) (by decide)
  wf_midId := mid_wf B 64 size32 1 32 (ModernShakeConcreteBlock.midSpatial_unit size32)
    hB (by decide) (by decide)
  wf_outId := out_wf B 64 size32 1 32 (out_spatial_one size32) hB (by decide) (by decide)
  next := group_next B 32 64 size32 size32 1 (out_spatial_one size32) (by decide)

/-- Group two, Lua `layer(block, 64, 128, 4, 2)`: blocks 4–7, 32x32 → 16x16. -/
def geometry₂ (B : Nat) (hB : 0 < B) : GroupGeometry B 64 64 128 size32 2 size16 where
  height := 32
  width := 32
  height_pos := by decide
  width_pos := by decide
  size_eq := grid_to_shape 32
  wf_proj := proj_wf B 64 size32 2 16 skip_32_2 hB (by decide) (by decide)
  align := proj_align B 64 size32 size16 2 skip_32_2 out_32_2
  wf_mid := mid_wf B (64 + 64) size32 2 16 mid_32_2 hB (by decide) (by decide)
  wf_out := out_wf B (64 + 64) size32 2 16 out_32_2 hB (by decide) (by decide)
  wf_midId := mid_wf B 128 size16 1 16 (ModernShakeConcreteBlock.midSpatial_unit size16)
    hB (by decide) (by decide)
  wf_outId := out_wf B 128 size16 1 16 (out_spatial_one size16) hB (by decide) (by decide)
  next := group_next B 64 128 size32 size16 2 out_32_2 (by decide)

/-- Group three, Lua `layer(block, 128, 256, 4, 2)`: blocks 8–11, 16x16 → 8x8. -/
def geometry₃ (B : Nat) (hB : 0 < B) : GroupGeometry B 128 128 256 size16 2 size8 where
  height := 16
  width := 16
  height_pos := by decide
  width_pos := by decide
  size_eq := grid_to_shape 16
  wf_proj := proj_wf B 128 size16 2 8 skip_16_2 hB (by decide) (by decide)
  align := proj_align B 128 size16 size8 2 skip_16_2 out_16_2
  wf_mid := mid_wf B (128 + 128) size16 2 8 mid_16_2 hB (by decide) (by decide)
  wf_out := out_wf B (128 + 128) size16 2 8 out_16_2 hB (by decide) (by decide)
  wf_midId := mid_wf B 256 size8 1 8 (ModernShakeConcreteBlock.midSpatial_unit size8)
    hB (by decide) (by decide)
  wf_outId := out_wf B 256 size8 1 8 (out_spatial_one size8) hB (by decide) (by decide)
  next := group_next B 128 256 size16 size8 2 out_16_2 (by decide)

/-! ### Stem and head -/

/-- Positivity of the stem's normalized shape. -/
theorem stem_wf (B : Nat) (hB : 0 < B) :
    (ModernShakeConvolution.midShape B 16 size32 1).wellFormed :=
  mid_wf B 16 size32 1 32 (ModernShakeConcreteBlock.midSpatial_unit size32) hB (by decide)
    (by decide)

/-- Stem, `shakeshake.lua:68-69`: library `conv` 3 → 16 (3x3, stride one,
padding one, through `ModernShakeConvolution.firstConv`), then library
`batchNorm` over 16 channels (`ModernShakeConvolution.firstNorm`). No ReLU. -/
def shakeStem (B : Nat) (hB : 0 < B) (cfg : StemConfig) :
    Runtime.Autograd.Model.Layers.Seq (ModernShakeConvolution.inputShape B 3 size32)
      (ModernShakeConvolution.midShape B 16 size32 1) :=
  Runtime.Autograd.Model.Layers.Seq.cons
    (ModernShakeConvolution.firstConv B 3 16 size32 1 cfg.seed cfg.init)
    (Runtime.Autograd.Model.Layers.Seq.cons
      (ModernShakeConvolution.firstNorm B 16 size32 1 (stem_wf B hB) cfg.momentum cfg.eps)
      (Runtime.Autograd.Model.Layers.Seq.id _))

/-- The stem output is the input of group one. -/
theorem stem_next (B : Nat) :
    ModernShakeConvolution.midShape B 16 size32 1 =
      ModernShakeConvolution.inputShape B 16 size32 := by
  show Shape.dim B (Shape.dim 16 ((ModernShakeConvolution.midSpatial size32 1).to Shape)) =
    ((size32.to Shape).prependDim 16).prependDim B
  rw [ModernShakeConcreteBlock.midSpatial_unit]

/-- The 8x8 head pooling at stride one is global: it leaves one position per
axis (library `Spec.poolOutSpatialPad_global`). -/
theorem head_pooled :
    Spec.poolOutSpatialPad size8 kernel8 (ModernShakeConvolution.strideOf 1)
      ModernShakeShortcut.pad0 = Tensor.full [2] 1 := by
  first
    | exact Spec.poolOutSpatialPad_global size8 (fun i => by simp [size8])
    | apply TorchLean.Tensor.ext_vector
      intro i
      simp [Spec.poolOutSpatialPad, Spec.poolOutDim, Spec.Shape.slidingWindowOutDim,
        ModernShakeConvolution.strideOf, ModernShakeShortcut.pad0]

/-- The pooled head output, viewed as the library's `[B] ++ [256, 1, 1]`. -/
theorem pooled_flat (B : Nat) :
    (((Spec.poolOutSpatialPad size8 kernel8 (ModernShakeConvolution.strideOf 1)
        ModernShakeShortcut.pad0).to Shape).prependDim 256).prependDim B =
      Spec.Shape.concat [B] [256, 1, 1] := by
  rw [head_pooled, grid_to_shape] <;> rfl

/-- The batched linear output is one ten-score row per example. -/
theorem head_out (B : Nat) : Spec.Shape.appendDim [B] 10 = [B, 10] := by
  first
    | rfl
    | simp [Spec.Shape.appendDim]

/-- Head, `shakeshake.lua:73-76`: library `relu`; library `avgPool` (8x8
kernel, stride one, no padding); the proved pooled shape; library
`flattenAfter [B]` (`View(256)` per example); library `linear` from the
`Shape.size [256, 1, 1] = 256` flattened features to 10 scores, with the
supplied weight and bias initializers; the proved output shape. -/
def shakeHead (B : Nat) (cfg : HeadConfig) :
    Runtime.Autograd.Model.Layers.Seq (ModernShakeConvolution.inputShape B 256 size8) [B, 10] :=
  Runtime.Autograd.Model.Layers.Seq.cons Runtime.Autograd.Model.Layers.relu
    (Runtime.Autograd.Model.Layers.Seq.cons
      (Runtime.Autograd.Model.Layers.avgPool B 2 256 kernel8
        (ModernShakeConvolution.strideOf 1) ModernShakeShortcut.pad0 size8)
      (Runtime.Autograd.Model.Layers.Seq.cons
        (ModernShakeConcreteBlock.alignLayer (pooled_flat B))
        (Runtime.Autograd.Model.Layers.Seq.comp
          (TorchLean.nn.Impl.flattenAfter [B] (shape := [256, 1, 1]))
          (Runtime.Autograd.Model.Layers.Seq.comp
            (TorchLean.nn.Impl.linear (Spec.Shape.size [256, 1, 1]) 10 cfg.weightSeed
              cfg.biasSeed (batchShape := [B])
              (config := { weightInitialization? := some cfg.weightInit,
                           biasInitialization := cfg.biasInit }))
            (Runtime.Autograd.Model.Layers.Seq.fromLayer
              (ModernShakeConcreteBlock.alignLayer (head_out B)))))))

/-! ### The classifier -/

/-- State of the stem. -/
abbrev stemShapes (B : Nat) (hB : 0 < B) (cfg : StemConfig) : List Shape :=
  Runtime.Autograd.Model.Layers.Seq.stateShapes (shakeStem B hB cfg)

/-- State of group one, blocks 0–3. -/
abbrev group₁Shapes (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) : List Shape :=
  groupShapes (geometry₁ B hB) (cfg.shortcuts 0) (cfg.blocks 0) (cfg.blocks 1)
    (cfg.blocks 2) (cfg.blocks 3)

/-- State of group two, blocks 4–7. -/
abbrev group₂Shapes (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) : List Shape :=
  groupShapes (geometry₂ B hB) (cfg.shortcuts 1) (cfg.blocks 4) (cfg.blocks 5)
    (cfg.blocks 6) (cfg.blocks 7)

/-- State of group three, blocks 8–11. -/
abbrev group₃Shapes (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) : List Shape :=
  groupShapes (geometry₃ B hB) (cfg.shortcuts 2) (cfg.blocks 8) (cfg.blocks 9)
    (cfg.blocks 10) (cfg.blocks 11)

/-- State of the head. -/
abbrev headShapes (B : Nat) (cfg : HeadConfig) : List Shape :=
  Runtime.Autograd.Model.Layers.Seq.stateShapes (shakeHead B cfg)

/-- All classifier state, in reference order: stem, groups one to three
(blocks 0–11 in order), head. -/
abbrev classifierShapes (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) : List Shape :=
  stemShapes B hB cfg.stem ++
    (group₁Shapes B hB cfg ++
      (group₂Shapes B hB cfg ++ (group₃Shapes B hB cfg ++ headShapes B cfg.head)))

/-- The library's split of the classifier references into stem, three groups
and head. -/
def classifierRefs (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var (classifierShapes B hB cfg)) :
    Runtime.Autograd.Torch.RefList GraphM.Var (stemShapes B hB cfg.stem) ×
      Runtime.Autograd.Torch.RefList GraphM.Var (group₁Shapes B hB cfg) ×
      Runtime.Autograd.Torch.RefList GraphM.Var (group₂Shapes B hB cfg) ×
      Runtime.Autograd.Torch.RefList GraphM.Var (group₃Shapes B hB cfg) ×
      Runtime.Autograd.Torch.RefList GraphM.Var (headShapes B cfg.head) :=
  let r₀ := Runtime.Autograd.Torch.RefList.split (Ref := GraphM.Var)
    (ss₁ := stemShapes B hB cfg.stem)
    (ss₂ := group₁Shapes B hB cfg ++
      (group₂Shapes B hB cfg ++ (group₃Shapes B hB cfg ++ headShapes B cfg.head))) ps
  let r₁ := Runtime.Autograd.Torch.RefList.split (Ref := GraphM.Var)
    (ss₁ := group₁Shapes B hB cfg)
    (ss₂ := group₂Shapes B hB cfg ++ (group₃Shapes B hB cfg ++ headShapes B cfg.head)) r₀.2
  let r₂ := Runtime.Autograd.Torch.RefList.split (Ref := GraphM.Var)
    (ss₁ := group₂Shapes B hB cfg) (ss₂ := group₃Shapes B hB cfg ++ headShapes B cfg.head) r₁.2
  let r₃ := Runtime.Autograd.Torch.RefList.split (Ref := GraphM.Var)
    (ss₁ := group₃Shapes B hB cfg) (ss₂ := headShapes B cfg.head) r₂.2
  (r₀.1, r₁.1, r₂.1, r₃.1, r₃.2)

/-- Each component receives exactly its own supplied references. -/
theorem classifierRefs_append (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig)
    (r₀ : Runtime.Autograd.Torch.RefList GraphM.Var (stemShapes B hB cfg.stem))
    (r₁ : Runtime.Autograd.Torch.RefList GraphM.Var (group₁Shapes B hB cfg))
    (r₂ : Runtime.Autograd.Torch.RefList GraphM.Var (group₂Shapes B hB cfg))
    (r₃ : Runtime.Autograd.Torch.RefList GraphM.Var (group₃Shapes B hB cfg))
    (r₄ : Runtime.Autograd.Torch.RefList GraphM.Var (headShapes B cfg.head)) :
    classifierRefs B hB cfg
        (Runtime.Autograd.Torch.RefList.append r₀
          (Runtime.Autograd.Torch.RefList.append r₁
            (Runtime.Autograd.Torch.RefList.append r₂
              (Runtime.Autograd.Torch.RefList.append r₃ r₄)))) =
      (r₀, r₁, r₂, r₃, r₄) := by
  first
    | simp only [classifierRefs, Runtime.Autograd.Torch.RefList.split_append]
    | simp [classifierRefs]

/-- The split drops and reorders no reference. -/
theorem classifierRefs_append_split (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var (classifierShapes B hB cfg)) :
    Runtime.Autograd.Torch.RefList.append (classifierRefs B hB cfg ps).1
        (Runtime.Autograd.Torch.RefList.append (classifierRefs B hB cfg ps).2.1
          (Runtime.Autograd.Torch.RefList.append (classifierRefs B hB cfg ps).2.2.1
            (Runtime.Autograd.Torch.RefList.append (classifierRefs B hB cfg ps).2.2.2.1
              (classifierRefs B hB cfg ps).2.2.2.2))) = ps := by
  first
    | simp only [classifierRefs, Runtime.Autograd.Torch.RefList.append_split]
    | simp [classifierRefs]

/-- The classifier in the typed-graph builder: stem, group one (blocks 0–3),
group two (blocks 4–7), group three (blocks 8–11), head, under one `mode`.
Block `k` receives `cfg.blocks k` and `sel.block` with index `k`; the
projection shortcut of block `4 * g` receives `cfg.shortcuts g`. -/
def shakeClassifier {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig)
    (mode : Runtime.Autograd.Model.Layers.Mode) (sel : BlockSelection α Δ B)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var (classifierShapes B hB cfg))
    (x : GraphM.Var (ModernShakeConvolution.inputShape B 3 size32)) :
    GraphM.MWith α Δ Γ (GraphM.Var [B, 10]) := do
  let refs := classifierRefs B hB cfg ps
  let y₀ ← ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ) (shakeStem B hB cfg.stem)
    mode refs.1 x
  let y₁ ← shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₁ B hB) (cfg.shortcuts 0)
    (cfg.blocks 0) (cfg.blocks 1) (cfg.blocks 2) (cfg.blocks 3) mode
    sel.block0 sel.block1 sel.block2 sel.block3 refs.2.1 (castVar (stem_next B) y₀)
  let y₂ ← shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₂ B hB) (cfg.shortcuts 1)
    (cfg.blocks 4) (cfg.blocks 5) (cfg.blocks 6) (cfg.blocks 7) mode
    sel.block4 sel.block5 sel.block6 sel.block7 refs.2.2.1 y₁
  let y₃ ← shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₃ B hB) (cfg.shortcuts 2)
    (cfg.blocks 8) (cfg.blocks 9) (cfg.blocks 10) (cfg.blocks 11) mode
    sel.block8 sel.block9 sel.block10 sel.block11 refs.2.2.2.1 y₂
  ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ) (shakeHead B cfg.head) mode
    refs.2.2.2.2 y₃

/-- Exact state-threaded decomposition: the stem from the given state, then
each group from the state left by the previous component, then the head. -/
theorem shakeClassifier_run {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig)
    (mode : Runtime.Autograd.Model.Layers.Mode) (sel : BlockSelection α Δ B)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var (classifierShapes B hB cfg))
    (x : GraphM.Var (ModernShakeConvolution.inputShape B 3 size32))
    (state : GraphM.StateWith α Δ Γ) :
    StateT.run (shakeClassifier (α := α) (Δ := Δ) (Γ := Γ) B hB cfg mode sel ps x) state =
      Except.bind
        (StateT.run (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ)
          (shakeStem B hB cfg.stem) mode (classifierRefs B hB cfg ps).1 x) state)
        (fun p₀ => Except.bind
          (StateT.run (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₁ B hB)
            (cfg.shortcuts 0) (cfg.blocks 0) (cfg.blocks 1) (cfg.blocks 2) (cfg.blocks 3) mode
            sel.block0 sel.block1 sel.block2 sel.block3 (classifierRefs B hB cfg ps).2.1
            (castVar (stem_next B) p₀.1)) p₀.2)
          (fun p₁ => Except.bind
            (StateT.run (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₂ B hB)
              (cfg.shortcuts 1) (cfg.blocks 4) (cfg.blocks 5) (cfg.blocks 6) (cfg.blocks 7)
              mode sel.block4 sel.block5 sel.block6 sel.block7
              (classifierRefs B hB cfg ps).2.2.1 p₁.1) p₁.2)
            (fun p₂ => Except.bind
              (StateT.run (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₃ B hB)
                (cfg.shortcuts 2) (cfg.blocks 8) (cfg.blocks 9) (cfg.blocks 10)
                (cfg.blocks 11) mode sel.block8 sel.block9 sel.block10 sel.block11
                (classifierRefs B hB cfg ps).2.2.2.1 p₂.1) p₂.2)
              (fun p₃ => StateT.run (ModernShakeBranches.runBranch (α := α) (Δ := Δ)
                (Γ := Γ) (shakeHead B cfg.head) mode (classifierRefs B hB cfg ps).2.2.2.2
                p₃.1) p₃.2)))) := by
  rfl

/-- A failed stem returns its own error; no block runs. -/
theorem shakeClassifier_stem_error {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig)
    (mode : Runtime.Autograd.Model.Layers.Mode) (sel : BlockSelection α Δ B)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var (classifierShapes B hB cfg))
    (x : GraphM.Var (ModernShakeConvolution.inputShape B 3 size32))
    (state : GraphM.StateWith α Δ Γ) (message : String)
    (hstem : StateT.run (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ)
      (shakeStem B hB cfg.stem) mode (classifierRefs B hB cfg ps).1 x) state =
        .error message) :
    StateT.run (shakeClassifier (α := α) (Δ := Δ) (Γ := Γ) B hB cfg mode sel ps x) state =
      .error message := by
  rw [shakeClassifier_run B hB cfg mode sel ps x state, hstem] <;> rfl

/-- Gradient flags of the classifier state, in reference order. Buffers
(running statistics and momenta) carry `false`. -/
def classifierRequiresGrad (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) : Array Bool :=
  Runtime.Autograd.Model.Layers.Seq.requiresGrad (shakeStem B hB cfg.stem) ++
    (groupRequiresGrad (geometry₁ B hB) (cfg.shortcuts 0) (cfg.blocks 0) (cfg.blocks 1)
        (cfg.blocks 2) (cfg.blocks 3) ++
      (groupRequiresGrad (geometry₂ B hB) (cfg.shortcuts 1) (cfg.blocks 4) (cfg.blocks 5)
          (cfg.blocks 6) (cfg.blocks 7) ++
        (groupRequiresGrad (geometry₃ B hB) (cfg.shortcuts 2) (cfg.blocks 8) (cfg.blocks 9)
            (cfg.blocks 10) (cfg.blocks 11) ++
          Runtime.Autograd.Model.Layers.Seq.requiresGrad (shakeHead B cfg.head))))

/-- Library initial values of the classifier state, in reference order. These
are the library initializers under the supplied seeds and schemes. -/
def classifierInitState (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) :
    TorchLean.TensorPack Float (classifierShapes B hB cfg) :=
  TorchLean.TensorPack.append
    (Runtime.Autograd.Model.Layers.Seq.initState (shakeStem B hB cfg.stem))
    (TorchLean.TensorPack.append
      (groupInitState (geometry₁ B hB) (cfg.shortcuts 0) (cfg.blocks 0) (cfg.blocks 1)
        (cfg.blocks 2) (cfg.blocks 3))
      (TorchLean.TensorPack.append
        (groupInitState (geometry₂ B hB) (cfg.shortcuts 1) (cfg.blocks 4) (cfg.blocks 5)
          (cfg.blocks 6) (cfg.blocks 7))
        (TorchLean.TensorPack.append
          (groupInitState (geometry₃ B hB) (cfg.shortcuts 2) (cfg.blocks 8) (cfg.blocks 9)
            (cfg.blocks 10) (cfg.blocks 11))
          (Runtime.Autograd.Model.Layers.Seq.initState (shakeHead B cfg.head)))))

/-- Graph inputs: every state tensor in reference order, then the image batch. -/
abbrev classifierInputs (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) : List Shape :=
  classifierShapes B hB cfg ++ [ModernShakeConvolution.inputShape B 3 size32]

/-- Consecutive graph references `start, start + 1, …`, one per listed shape. -/
def refsFrom : (ss : List Shape) → Nat → Runtime.Autograd.Torch.RefList GraphM.Var ss
  | [], _ => .nil
  | _ :: ss, start => .cons { id := start } (refsFrom ss (start + 1))

/-- The designated builder run: state references `0, …, n - 1` in reference
order and the image batch at `n`, from the empty builder state. -/
def build {α Δ : Type} [Storage α] [Context α] (B : Nat) (hB : 0 < B)
    (cfg : ClassifierConfig) (mode : Runtime.Autograd.Model.Layers.Mode)
    (sel : BlockSelection α Δ B) :
    Runtime.Autograd.Result
      (GraphM.Var [B, 10] × GraphM.StateWith α Δ (classifierInputs B hB cfg)) :=
  GraphM.run (shakeClassifier (α := α) (Δ := Δ) (Γ := classifierInputs B hB cfg) B hB cfg
    mode sel (refsFrom (classifierShapes B hB cfg) 0)
    { id := (classifierShapes B hB cfg).length })

end ModernShakeClassifier
