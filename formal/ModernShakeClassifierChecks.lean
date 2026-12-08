import ModernShakeClassifier

/-!
Checks for `ModernShakeClassifier`, derived from its definitions. The batch
size is a parameter `B` throughout, except in the invalid-input check, where
batch two is a check value only. No network is evaluated numerically and no
path success is assumed.

- **Shapes read from the actual definitions.** `stepInput`, `stepOutput`,
  `selectorShape`, `seqInput`, `seqOutput` and `layerOutputs` return shape
  indices of their argument's type. They are applied to:
  - the actual `shakeClassifier`;
  - `shakeGroup` at the actual values `geometry₁`, `geometry₂` and
    `geometry₃`, with the classifier's configuration and the `BlockSelection`
    fields of the corresponding blocks;
  - the twelve `BlockSelection` fields;
  - the actual `shakeStem` and `shakeHead`.

  These statements do not restate a frozen shape formula; the concrete lists
  on their right-hand sides are proved from what the definitions declare.
- **Layer traversals of the actual stem and head `Seq` values.** Layer kinds
  and per-layer state counts show that the stem has no ReLU and that the head
  starts with exactly one. They are labels and state metadata, a structural
  regression only; they say nothing about numerical semantics.
- **State and flags.**
  - Stem and head state shapes and flags, paired entry by entry.
  - The flags of both block kinds.
  - `classifierRequiresGrad` composed from those component equations.
  - Its size equals the length of `classifierShapes`, for the whole classifier
    and for each component.
- **Composition.** An invalid image reference is reported unchanged by the
  whole classifier.
-/

namespace ModernShakeClassifierChecks

open Spec TorchLean TorchLean.Tensor
open Runtime.Autograd.TypedGraph
open ModernShakeClassifier

/-! ### Frozen shape formulas at filled grids -/

/-- The frozen `inputShape` formula on a filled `n × n` grid. -/
theorem grid_shape (B C n : Nat) :
    ModernShakeConvolution.inputShape B C (Tensor.full [2] n) = [B, C, n, n] := by
  show (((Tensor.full [2] n).to Shape).prependDim C).prependDim B = [B, C, n, n]
  rw [grid_to_shape] <;> rfl

/-- The frozen `outShape` formula on a grid proved equal to a filled grid. -/
theorem out_shape_of (B C n : Nat) (s : Tensor Nat [2]) (stride : Nat)
    (h : ModernShakeConvolution.outSpatial s stride = Tensor.full [2] n) :
    ModernShakeConvolution.outShape B C s stride = [B, C, n, n] := by
  show Shape.dim B (Shape.dim C ((ModernShakeConvolution.outSpatial s stride).to Shape)) =
    [B, C, n, n]
  rw [h, grid_to_shape] <;> rfl

/-- Properties of the frozen branch-geometry function only: stride one keeps a
grid, and stride two changes the 32x32 and 16x16 grids. The stride each group
actually uses is fixed by `group₁_io`, `group₂_io` and `group₃_io`. -/
theorem strides_discriminate :
    ModernShakeConvolution.outSpatial size32 1 = size32 ∧
      ModernShakeConvolution.outSpatial size32 2 ≠ size32 ∧
      ModernShakeConvolution.outSpatial size16 2 ≠ size16 := by
  refine ⟨out_spatial_one size32, ?_, ?_⟩
  · rw [out_32_2]
    intro h
    have h0 := congrArg (fun t => TorchLean.Tensor.getScalar t 0) h
    simp [size16, size32] at h0
  · rw [out_16_2]
    intro h
    have h0 := congrArg (fun t => TorchLean.Tensor.getScalar t 0) h
    simp [size8, size16] at h0

/-! ### Readers of shape indices and layer traversals -/

/-- The reference shape a builder step consumes, read from its type. -/
abbrev stepInput {α Δ : Type} [Storage α] {Γ : List Shape} {s t : Shape}
    (_step : GraphM.Var s → GraphM.MWith α Δ Γ (GraphM.Var t)) : Shape :=
  s

/-- The reference shape a builder step returns, read from its type. -/
abbrev stepOutput {α Δ : Type} [Storage α] {Γ : List Shape} {s t : Shape}
    (_step : GraphM.Var s → GraphM.MWith α Δ Γ (GraphM.Var t)) : Shape :=
  t

/-- The coefficient shape a selector reads, read from its type. -/
abbrev selectorShape {α Δ : Type} [Storage α] {s : Shape}
    (_choose : Δ → ModernShakeGraph.Environment α s) : Shape :=
  s

/-- The input shape of a sequential model, read from its type. -/
abbrev seqInput {σ τ : Shape} (_model : Runtime.Autograd.Model.Layers.Seq σ τ) : Shape :=
  σ

/-- The output shape of a sequential model, read from its type. -/
abbrev seqOutput {σ τ : Shape} (_model : Runtime.Autograd.Model.Layers.Seq σ τ) : Shape :=
  τ

/-- The output shape of every layer of a sequential model, in order. -/
def layerOutputs : {σ τ : Shape} → Runtime.Autograd.Model.Layers.Seq σ τ → List Shape
  | _, _, .id _ => []
  | _, _, .cons _ rest => seqInput rest :: layerOutputs rest

/-- The `kind` label of every layer of a sequential model, in order. -/
def layerKinds : {σ τ : Shape} → Runtime.Autograd.Model.Layers.Seq σ τ → List String
  | _, _, .id _ => []
  | _, _, .cons l rest => l.kind :: layerKinds rest

/-- The number of state entries each layer of a sequential model owns, in order. -/
def layerStateCounts : {σ τ : Shape} → Runtime.Autograd.Model.Layers.Seq σ τ → List Nat
  | _, _, .id _ => []
  | _, _, .cons l rest => l.stateShapes.length :: layerStateCounts rest

/-! ### Shapes of the actual classifier, groups, selectors, stem and head -/

/-- The classifier, read from `shakeClassifier`'s own type: the image batch
`[B, 3, 32, 32]` in, one ten-score row per example out. -/
theorem classifier_io {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig)
    (mode : Runtime.Autograd.Model.Layers.Mode) (sel : BlockSelection α Δ B)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var (classifierShapes B hB cfg)) :
    stepInput (shakeClassifier (α := α) (Δ := Δ) (Γ := Γ) B hB cfg mode sel ps) =
        [B, 3, 32, 32] ∧
      stepOutput (shakeClassifier (α := α) (Δ := Δ) (Γ := Γ) B hB cfg mode sel ps) =
        [B, 10] :=
  ⟨grid_shape B 3 32, rfl⟩

/-- The classifier's ends are the stem's input and the head's output. -/
theorem classifier_ends {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig)
    (mode : Runtime.Autograd.Model.Layers.Mode) (sel : BlockSelection α Δ B)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var (classifierShapes B hB cfg)) :
    stepInput (shakeClassifier (α := α) (Δ := Δ) (Γ := Γ) B hB cfg mode sel ps) =
        seqInput (shakeStem B hB cfg.stem) ∧
      stepOutput (shakeClassifier (α := α) (Δ := Δ) (Γ := Γ) B hB cfg mode sel ps) =
        seqOutput (shakeHead B cfg.head) :=
  ⟨rfl, rfl⟩

/-- Group one, blocks 0–3, read from `shakeGroup` at the actual `geometry₁`,
called as the classifier calls it (`cfg.shortcuts 0`, `cfg.blocks 0..3`,
`sel.block0..3`): 16 → 64 channels on 32x32. The statement elaborates only if
those four `BlockSelection` fields have the selector types `shakeGroup`
requires at this geometry. -/
theorem group₁_io {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig)
    (mode : Runtime.Autograd.Model.Layers.Mode) (sel : BlockSelection α Δ B)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var (group₁Shapes B hB cfg)) :
    stepInput (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₁ B hB) (cfg.shortcuts 0)
        (cfg.blocks 0) (cfg.blocks 1) (cfg.blocks 2) (cfg.blocks 3) mode
        sel.block0 sel.block1 sel.block2 sel.block3 ps) = [B, 16, 32, 32] ∧
      stepOutput (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₁ B hB) (cfg.shortcuts 0)
        (cfg.blocks 0) (cfg.blocks 1) (cfg.blocks 2) (cfg.blocks 3) mode
        sel.block0 sel.block1 sel.block2 sel.block3 ps) = [B, 64, 32, 32] :=
  ⟨grid_shape B 16 32, grid_shape B 64 32⟩

/-- Group two, blocks 4–7, read from `shakeGroup` at the actual `geometry₂`:
64 → 128 channels, 32x32 → 16x16. -/
theorem group₂_io {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig)
    (mode : Runtime.Autograd.Model.Layers.Mode) (sel : BlockSelection α Δ B)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var (group₂Shapes B hB cfg)) :
    stepInput (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₂ B hB) (cfg.shortcuts 1)
        (cfg.blocks 4) (cfg.blocks 5) (cfg.blocks 6) (cfg.blocks 7) mode
        sel.block4 sel.block5 sel.block6 sel.block7 ps) = [B, 64, 32, 32] ∧
      stepOutput (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₂ B hB) (cfg.shortcuts 1)
        (cfg.blocks 4) (cfg.blocks 5) (cfg.blocks 6) (cfg.blocks 7) mode
        sel.block4 sel.block5 sel.block6 sel.block7 ps) = [B, 128, 16, 16] :=
  ⟨grid_shape B 64 32, grid_shape B 128 16⟩

/-- Group three, blocks 8–11, read from `shakeGroup` at the actual `geometry₃`:
128 → 256 channels, 16x16 → 8x8. -/
theorem group₃_io {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig)
    (mode : Runtime.Autograd.Model.Layers.Mode) (sel : BlockSelection α Δ B)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var (group₃Shapes B hB cfg)) :
    stepInput (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₃ B hB) (cfg.shortcuts 2)
        (cfg.blocks 8) (cfg.blocks 9) (cfg.blocks 10) (cfg.blocks 11) mode
        sel.block8 sel.block9 sel.block10 sel.block11 ps) = [B, 128, 16, 16] ∧
      stepOutput (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₃ B hB) (cfg.shortcuts 2)
        (cfg.blocks 8) (cfg.blocks 9) (cfg.blocks 10) (cfg.blocks 11) mode
        sel.block8 sel.block9 sel.block10 sel.block11 ps) = [B, 256, 8, 8] :=
  ⟨grid_shape B 128 16, grid_shape B 256 8⟩

/-- Consecutive stages meet, with every shape read from the actual
definitions:
- the stem's output is group one's input, by `stem_next`;
- each group's output is the next group's input;
- group three's output is the head's input. -/
theorem stage_junctions {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig)
    (mode : Runtime.Autograd.Model.Layers.Mode) (sel : BlockSelection α Δ B)
    (ps₁ : Runtime.Autograd.Torch.RefList GraphM.Var (group₁Shapes B hB cfg))
    (ps₂ : Runtime.Autograd.Torch.RefList GraphM.Var (group₂Shapes B hB cfg))
    (ps₃ : Runtime.Autograd.Torch.RefList GraphM.Var (group₃Shapes B hB cfg)) :
    seqOutput (shakeStem B hB cfg.stem) =
        stepInput (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₁ B hB) (cfg.shortcuts 0)
          (cfg.blocks 0) (cfg.blocks 1) (cfg.blocks 2) (cfg.blocks 3) mode
          sel.block0 sel.block1 sel.block2 sel.block3 ps₁) ∧
      stepOutput (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₁ B hB) (cfg.shortcuts 0)
          (cfg.blocks 0) (cfg.blocks 1) (cfg.blocks 2) (cfg.blocks 3) mode
          sel.block0 sel.block1 sel.block2 sel.block3 ps₁) =
        stepInput (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₂ B hB) (cfg.shortcuts 1)
          (cfg.blocks 4) (cfg.blocks 5) (cfg.blocks 6) (cfg.blocks 7) mode
          sel.block4 sel.block5 sel.block6 sel.block7 ps₂) ∧
      stepOutput (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₂ B hB) (cfg.shortcuts 1)
          (cfg.blocks 4) (cfg.blocks 5) (cfg.blocks 6) (cfg.blocks 7) mode
          sel.block4 sel.block5 sel.block6 sel.block7 ps₂) =
        stepInput (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₃ B hB) (cfg.shortcuts 2)
          (cfg.blocks 8) (cfg.blocks 9) (cfg.blocks 10) (cfg.blocks 11) mode
          sel.block8 sel.block9 sel.block10 sel.block11 ps₃) ∧
      stepOutput (shakeGroup (α := α) (Δ := Δ) (Γ := Γ) (geometry₃ B hB) (cfg.shortcuts 2)
          (cfg.blocks 8) (cfg.blocks 9) (cfg.blocks 10) (cfg.blocks 11) mode
          sel.block8 sel.block9 sel.block10 sel.block11 ps₃) =
        seqInput (shakeHead B cfg.head) :=
  ⟨stem_next B, rfl, rfl, rfl⟩

/-- The coefficient shape of every block, read from the actual `BlockSelection`
fields in block order.

`group₁_io` to `group₃_io` pass these same fields to `shakeGroup`. There, the
frozen block builders type each selector by that block's output shape. -/
theorem selection_shapes {α Δ : Type} [Storage α] (B : Nat) (sel : BlockSelection α Δ B) :
    [selectorShape sel.block0, selectorShape sel.block1, selectorShape sel.block2,
        selectorShape sel.block3, selectorShape sel.block4, selectorShape sel.block5,
        selectorShape sel.block6, selectorShape sel.block7, selectorShape sel.block8,
        selectorShape sel.block9, selectorShape sel.block10, selectorShape sel.block11] =
      [[B, 64, 32, 32], [B, 64, 32, 32], [B, 64, 32, 32], [B, 64, 32, 32],
        [B, 128, 16, 16], [B, 128, 16, 16], [B, 128, 16, 16], [B, 128, 16, 16],
        [B, 256, 8, 8], [B, 256, 8, 8], [B, 256, 8, 8], [B, 256, 8, 8]] := by
  have h₀ : selectorShape sel.block0 = [B, 64, 32, 32] :=
    out_shape_of B (32 + 32) 32 size32 1 (out_spatial_one size32)
  have h₁ : selectorShape sel.block1 = [B, 64, 32, 32] :=
    out_shape_of B 64 32 size32 1 (out_spatial_one size32)
  have h₂ : selectorShape sel.block2 = [B, 64, 32, 32] :=
    out_shape_of B 64 32 size32 1 (out_spatial_one size32)
  have h₃ : selectorShape sel.block3 = [B, 64, 32, 32] :=
    out_shape_of B 64 32 size32 1 (out_spatial_one size32)
  have h₄ : selectorShape sel.block4 = [B, 128, 16, 16] :=
    out_shape_of B (64 + 64) 16 size32 2 out_32_2
  have h₅ : selectorShape sel.block5 = [B, 128, 16, 16] :=
    out_shape_of B 128 16 size16 1 (out_spatial_one size16)
  have h₆ : selectorShape sel.block6 = [B, 128, 16, 16] :=
    out_shape_of B 128 16 size16 1 (out_spatial_one size16)
  have h₇ : selectorShape sel.block7 = [B, 128, 16, 16] :=
    out_shape_of B 128 16 size16 1 (out_spatial_one size16)
  have h₈ : selectorShape sel.block8 = [B, 256, 8, 8] :=
    out_shape_of B (128 + 128) 8 size16 2 out_16_2
  have h₉ : selectorShape sel.block9 = [B, 256, 8, 8] :=
    out_shape_of B 256 8 size8 1 (out_spatial_one size8)
  have h₁₀ : selectorShape sel.block10 = [B, 256, 8, 8] :=
    out_shape_of B 256 8 size8 1 (out_spatial_one size8)
  have h₁₁ : selectorShape sel.block11 = [B, 256, 8, 8] :=
    out_shape_of B 256 8 size8 1 (out_spatial_one size8)
  simp only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁]

/-- The actual stem `Seq`: input `[B, 3, 32, 32]`; the convolution and the
normalization both output `[B, 16, 32, 32]`. -/
theorem stem_layer_outputs (B : Nat) (hB : 0 < B) (cfg : StemConfig) :
    seqInput (shakeStem B hB cfg) = [B, 3, 32, 32] ∧
      layerOutputs (shakeStem B hB cfg) = [[B, 16, 32, 32], [B, 16, 32, 32]] := by
  have h : layerOutputs (shakeStem B hB cfg) =
      [ModernShakeConvolution.midShape B 16 size32 1,
        ModernShakeConvolution.midShape B 16 size32 1] := rfl
  refine ⟨grid_shape B 3 32, ?_⟩
  rw [h, stem_next, grid_shape B 16 32]

/-- The actual head `Seq`: input `[B, 256, 8, 8]`. Its layers output, in order:
- the first layer keeps `[B, 256, 8, 8]`;
- pooling gives `[B, 256, 1, 1]`;
- the shape cast keeps `[B, 256, 1, 1]`;
- per-example flattening gives `[B, 256]`;
- the linear map gives `[B, 10]`;
- the final shape cast keeps `[B, 10]`. -/
theorem head_layer_outputs (B : Nat) (cfg : HeadConfig) :
    seqInput (shakeHead B cfg) = [B, 256, 8, 8] ∧
      layerOutputs (shakeHead B cfg) =
        [[B, 256, 8, 8], [B, 256, 1, 1], [B, 256, 1, 1], [B, 256], [B, 10], [B, 10]] := by
  have h : layerOutputs (shakeHead B cfg) =
      [ModernShakeConvolution.inputShape B 256 size8,
        (((Spec.poolOutSpatialPad size8 kernel8 (ModernShakeConvolution.strideOf 1)
          ModernShakeShortcut.pad0).to Shape).prependDim 256).prependDim B,
        Spec.Shape.concat [B] [256, 1, 1],
        Spec.Shape.appendDim [B] (Spec.Shape.size [256, 1, 1]),
        Spec.Shape.appendDim [B] 10,
        [B, 10]] := rfl
  refine ⟨grid_shape B 256 8, ?_⟩
  rw [h, grid_shape B 256 8, head_pooled, grid_to_shape] <;> rfl

/-! ### Layer traversals: ReLU placement

These traversals read labels and state counts of the actual `Seq` values. They
are a structural regression only and say nothing about numerical semantics. -/

/-- Both stem layers own state (convolution weight and bias; five
normalization entries). A ReLU owns no state, so a stem ReLU anywhere would
add a `0` entry. -/
theorem stem_layer_state_counts (B : Nat) (hB : 0 < B) (cfg : StemConfig) :
    layerStateCounts (shakeStem B hB cfg) = [2, 5] := by
  first
    | rfl
    | decide

/-- The stem's layers are the library convolution and batch normalization. -/
theorem stem_kinds (B : Nat) (hB : 0 < B) (cfg : StemConfig) :
    layerKinds (shakeStem B hB cfg) = ["Conv(rank=2, in=3, out=16)", "BatchNorm"] := by
  first
    | rfl
    | decide
    | simp [layerKinds, shakeStem, ModernShakeConvolution.firstConv,
        ModernShakeConvolution.firstNorm, Runtime.Autograd.Model.Layers.conv,
        Runtime.Autograd.Model.Layers.batchNorm]

/-- The stem has no ReLU layer. -/
theorem stem_has_no_relu (B : Nat) (hB : 0 < B) (cfg : StemConfig) :
    "ReLU" ∉ layerKinds (shakeStem B hB cfg) := by
  rw [stem_kinds]
  first
    | decide
    | simp

/-- Only the head's linear layer owns state. -/
theorem head_layer_state_counts (B : Nat) (cfg : HeadConfig) :
    layerStateCounts (shakeHead B cfg) = [0, 0, 0, 0, 2, 0] := by
  first
    | rfl
    | decide

/-- The head's first layer is the library ReLU. Only the first label is
evaluated, so this does not depend on the later labels. -/
theorem head_first_layer_relu (B : Nat) (cfg : HeadConfig) :
    (layerKinds (shakeHead B cfg)).head? = some "ReLU" :=
  rfl

/-- All head layers, in order. -/
theorem head_kinds (B : Nat) (cfg : HeadConfig) :
    layerKinds (shakeHead B cfg) =
      ["ReLU", "AvgPool(rank=2)", "Align", "FlattenAfter", "Linear(256, 10)", "Align"] := by
  first
    | rfl
    | decide
    | simp [layerKinds, shakeHead, Runtime.Autograd.Model.Layers.relu,
        Runtime.Autograd.Model.Layers.avgPool, ModernShakeConcreteBlock.alignLayer,
        TorchLean.nn.Impl.flattenAfter, TorchLean.nn.Impl.linear,
        Runtime.Autograd.Model.Layers.Seq.comp, Runtime.Autograd.Model.Layers.Seq.fromLayer]

/-- The head has exactly one ReLU layer. -/
theorem head_relu_count (B : Nat) (cfg : HeadConfig) :
    (layerKinds (shakeHead B cfg)).count "ReLU" = 1 := by
  rw [head_kinds] <;>
    first
      | decide
      | rfl

/-! ### State shapes and gradient flags of the components -/

/-- Stem state: convolution weight `[16, 3, 3, 3]` and bias, then
normalization scale, bias, running mean, running variance and momentum. -/
theorem stem_shapes (B : Nat) (hB : 0 < B) (cfg : StemConfig) :
    stemShapes B hB cfg = [[16, 3, 3, 3], [16], [16], [16], [16], [16], []] := by
  have hk : ModernShakeConvolution.kernel3 = Tensor.full [2] 3 := by
    apply TorchLean.Tensor.ext_vector
    intro i
    simp [ModernShakeConvolution.kernel3]
  have h : stemShapes B hB cfg =
      [((ModernShakeConvolution.kernel3.to Shape).prependDim 3).prependDim 16, [16],
        [16], [16], [16], [16], []] := rfl
  rw [h, hk, grid_to_shape] <;> rfl

/-- Stem flags: parameters, then the three buffers. -/
theorem stem_flags (B : Nat) (hB : 0 < B) (cfg : StemConfig) :
    Runtime.Autograd.Model.Layers.Seq.requiresGrad (shakeStem B hB cfg) =
      #[true, true, true, true, false, false, false] := by
  first
    | rfl
    | decide

/-- Each stem state entry with its flag: the running statistics `[16]` and the
momentum `[]` are the buffers. -/
theorem stem_state_flags (B : Nat) (hB : 0 < B) (cfg : StemConfig) :
    (stemShapes B hB cfg).zip
        (Runtime.Autograd.Model.Layers.Seq.requiresGrad (shakeStem B hB cfg)).toList =
      [([16, 3, 3, 3], true), ([16], true), ([16], true), ([16], true),
        ([16], false), ([16], false), ([], false)] := by
  rw [stem_shapes, stem_flags] <;> rfl

/-- Head state: the linear weight `[10, 256]` and bias `[10]`; the ReLU,
pooling, flattening and both shape casts own no state. -/
theorem head_shapes (B : Nat) (cfg : HeadConfig) :
    headShapes B cfg = [[10, 256], [10]] := by
  first
    | rfl
    | decide

theorem head_flags (B : Nat) (cfg : HeadConfig) :
    Runtime.Autograd.Model.Layers.Seq.requiresGrad (shakeHead B cfg) = #[true, true] := by
  first
    | rfl
    | decide

/-- Each head state entry with its flag. -/
theorem head_state_flags (B : Nat) (cfg : HeadConfig) :
    (headShapes B cfg).zip
        (Runtime.Autograd.Model.Layers.Seq.requiresGrad (shakeHead B cfg)).toList =
      [([10, 256], true), ([10], true)] := by
  rw [head_shapes, head_flags] <;> rfl

/-- Flags of one convolutional branch: per convolution its weight and bias;
per normalization its scale and bias, then running mean, running variance and
momentum. -/
abbrev branchFlags : Array Bool :=
  #[true, true, true, true, false, false, false, true, true, true, true, false, false, false]

/-! The library's `Seq.requiresGrad` through the frozen `aligned` shortcut. The
alignment layer owns no state, so it adds no flag. -/

/-- The library accumulator over the library's sequential composition: the left
sequence's flags, then the right one's. By induction on the actual `Seq.comp`. -/
private theorem requiresGradAux_comp {σ ρ τ : Shape}
    (s : Runtime.Autograd.Model.Layers.Seq σ ρ) :
    ∀ (t : Runtime.Autograd.Model.Layers.Seq ρ τ) (flags : Array Bool),
      Runtime.Autograd.Model.Layers.Seq.Internal.requiresGradAux
          (Runtime.Autograd.Model.Layers.Seq.comp s t) flags =
        Runtime.Autograd.Model.Layers.Seq.Internal.requiresGradAux t
          (Runtime.Autograd.Model.Layers.Seq.Internal.requiresGradAux s flags) := by
  induction s with
  | id _ =>
      intro t flags
      rfl
  | cons l rest ih =>
      intro t flags
      exact ih t (flags ++ l.requiresGrad)

/-- An aligned shortcut has the flags of the shortcut it wraps, followed by the
alignment layer's empty flags. -/
private theorem requiresGrad_aligned {σ ρ τ : Shape}
    (s : Runtime.Autograd.Model.Layers.Seq σ ρ) (h : ρ = τ) :
    Runtime.Autograd.Model.Layers.Seq.requiresGrad (ModernShakeConcreteBlock.aligned s h) =
      Runtime.Autograd.Model.Layers.Seq.requiresGrad s ++ #[] :=
  requiresGradAux_comp s
    (Runtime.Autograd.Model.Layers.Seq.fromLayer (ModernShakeConcreteBlock.alignLayer h)) #[]

/-- Flags of a group's first block: the projection shortcut's two 1x1
convolutions and its normalization, then both branches. The shortcut's flags
are the compiled `ModernShakeShortcut.projection_requiresGrad` through the
alignment; each branch's are `ModernShakeConvolution.branch_requiresGrad`. -/
theorem projection_flags {B inC halfC outC : Nat} {inSize : Tensor Nat [2]} {stride : Nat}
    {outSize : Tensor Nat [2]} (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg : BlockConfig) :
    ModernShakeConcreteBlock.blockRequiresGrad (groupSkip g cfgS)
        (groupProjBranch g cfg.first) (groupProjBranch g cfg.second) =
      #[true, true, true, true, true, true, false, false, false] ++
        (branchFlags ++ branchFlags) := by
  have hSkip : Runtime.Autograd.Model.Layers.Seq.requiresGrad (groupSkip g cfgS) =
      #[true, true, true, true, true, true, false, false, false] := by
    have h := requiresGrad_aligned (ModernShakeShortcut.projection B inC halfC g.height g.width
      g.height_pos g.width_pos inSize g.size_eq stride cfgS.seed₁ cfgS.seed₂ cfgS.init₁
      cfgS.init₂ cfgS.momentum cfgS.eps g.wf_proj) g.align
    rw [ModernShakeShortcut.projection_requiresGrad] at h
    exact h
  have hBranch : ∀ c : ModernShakeConcreteBlock.BranchConfig,
      Runtime.Autograd.Model.Layers.Seq.requiresGrad (groupProjBranch g c) = branchFlags :=
    fun c => ModernShakeConvolution.branch_requiresGrad B inC (halfC + halfC) inSize stride
      c.seed₁ c.seed₂ c.init₁ c.init₂ c.momentum₁ c.momentum₂ c.eps₁ c.eps₂ g.wf_mid g.wf_out
  simp only [ModernShakeConcreteBlock.blockRequiresGrad, hSkip, hBranch]

/-- Flags of an identity block: no shortcut flags, then both branches. The
aligned identity shortcut is the library's empty sequence; each branch's flags
are `ModernShakeConvolution.branch_requiresGrad`. -/
theorem identity_flags {B inC halfC outC : Nat} {inSize : Tensor Nat [2]} {stride : Nat}
    {outSize : Tensor Nat [2]} (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfg : BlockConfig) :
    ModernShakeConcreteBlock.blockRequiresGrad
        (ModernShakeConcreteBlock.identitySkip B outC outSize)
        (groupIdBranch g cfg.first) (groupIdBranch g cfg.second) =
      #[] ++ (branchFlags ++ branchFlags) := by
  have hSkip : Runtime.Autograd.Model.Layers.Seq.requiresGrad
      (ModernShakeConcreteBlock.identitySkip B outC outSize) = #[] :=
    requiresGrad_aligned
      (ModernShakeShortcut.identity (ModernShakeConvolution.inputShape B outC outSize))
      (ModernShakeConcreteBlock.identity_alignment B outC outSize)
  have hBranch : ∀ c : ModernShakeConcreteBlock.BranchConfig,
      Runtime.Autograd.Model.Layers.Seq.requiresGrad (groupIdBranch g c) = branchFlags :=
    fun c => ModernShakeConvolution.branch_requiresGrad B outC outC outSize 1
      c.seed₁ c.seed₂ c.init₁ c.init₂ c.momentum₁ c.momentum₂ c.eps₁ c.eps₂
      g.wf_midId g.wf_outId
  simp only [ModernShakeConcreteBlock.blockRequiresGrad, hSkip, hBranch]

/-! ### The composed classifier flags -/

/-- Flags of a group, assembled from the two block equations: the projection
block, then three identity blocks. -/
abbrev groupFlags : Array Bool :=
  (#[true, true, true, true, true, true, false, false, false] ++
      (branchFlags ++ branchFlags)) ++
    ((#[] ++ (branchFlags ++ branchFlags)) ++
      ((#[] ++ (branchFlags ++ branchFlags)) ++ (#[] ++ (branchFlags ++ branchFlags))))

/-- The actual `groupRequiresGrad`, rewritten with `projection_flags` and three
uses of `identity_flags`. -/
theorem group_flags {B inC halfC outC : Nat} {inSize : Tensor Nat [2]} {stride : Nat}
    {outSize : Tensor Nat [2]} (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg₀ cfg₁ cfg₂ cfg₃ : BlockConfig) :
    groupRequiresGrad g cfgS cfg₀ cfg₁ cfg₂ cfg₃ = groupFlags := by
  first
    | unfold groupRequiresGrad
      rw [projection_flags, identity_flags, identity_flags, identity_flags] <;> rfl
    | rfl

/-- The actual `classifierRequiresGrad`, rewritten with `stem_flags`, three uses
of `group_flags` and `head_flags`: stem, groups one to three, head, in the
reference order of `classifierShapes`. The equation detects a change to the
resulting flag sequence. It does not distinguish permutations of equal flags
or components with identical flag sequences. -/
theorem classifierRequiresGrad_eq (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) :
    classifierRequiresGrad B hB cfg =
      #[true, true, true, true, false, false, false] ++
        (groupFlags ++ (groupFlags ++ (groupFlags ++ #[true, true]))) := by
  first
    | unfold classifierRequiresGrad
      rw [stem_flags, group_flags, group_flags, group_flags, head_flags] <;> rfl
    | rfl

/-- The exact classifier flags in reference order, without constructing initialized layers. -/
def classifierRequiresGradImpl (B : Nat) (_hB : 0 < B) (_cfg : ClassifierConfig) : Array Bool :=
  #[true, true, true, true, false, false, false] ++
    (groupFlags ++ (groupFlags ++ (groupFlags ++ #[true, true])))

/-- Code compiled with this theorem available uses the proved constant flag array. -/
@[csimp] theorem classifierRequiresGrad_csimp :
    @classifierRequiresGrad = @classifierRequiresGradImpl := by
  funext B hB cfg
  exact classifierRequiresGrad_eq B hB cfg

/-! ### Lengths of the reference blocks -/

theorem stem_length (B : Nat) (hB : 0 < B) (cfg : StemConfig) :
    (stemShapes B hB cfg).length = 7 := by
  rw [stem_shapes] <;> rfl

theorem projection_length {B inC halfC outC : Nat} {inSize : Tensor Nat [2]} {stride : Nat}
    {outSize : Tensor Nat [2]} (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg : BlockConfig) :
    (projectionShapes g cfgS cfg).length = 37 := by
  first
    | rfl
    | decide

theorem identity_length {B inC halfC outC : Nat} {inSize : Tensor Nat [2]} {stride : Nat}
    {outSize : Tensor Nat [2]} (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfg : BlockConfig) :
    (identityShapes g cfg).length = 28 := by
  first
    | rfl
    | decide

theorem length_four (a b c d : List Shape) :
    (a ++ (b ++ (c ++ d))).length = a.length + (b.length + (c.length + d.length)) := by
  simp only [List.length_append]

theorem length_five (a b c d e : List Shape) :
    (a ++ (b ++ (c ++ (d ++ e)))).length =
      a.length + (b.length + (c.length + (d.length + e.length))) := by
  simp only [List.length_append]

/-- One group: 37 + 3 × 28 references. -/
theorem group_length {B inC halfC outC : Nat} {inSize : Tensor Nat [2]} {stride : Nat}
    {outSize : Tensor Nat [2]} (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg₀ cfg₁ cfg₂ cfg₃ : BlockConfig) :
    (groupShapes g cfgS cfg₀ cfg₁ cfg₂ cfg₃).length = 121 := by
  calc (groupShapes g cfgS cfg₀ cfg₁ cfg₂ cfg₃).length
      = (projectionShapes g cfgS cfg₀).length + ((identityShapes g cfg₁).length +
          ((identityShapes g cfg₂).length + (identityShapes g cfg₃).length)) :=
        length_four _ _ _ _
    _ = 37 + (28 + (28 + 28)) := by
        rw [projection_length, identity_length, identity_length, identity_length]
    _ = 121 := rfl

/-- The whole classifier: 7 + 3 × 121 + 2 references. -/
theorem classifier_length (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) :
    (classifierShapes B hB cfg).length = 372 := by
  have hHead : (headShapes B cfg.head).length = 2 := by
    rw [head_shapes] <;> rfl
  calc (classifierShapes B hB cfg).length
      = (stemShapes B hB cfg.stem).length + ((group₁Shapes B hB cfg).length +
          ((group₂Shapes B hB cfg).length + ((group₃Shapes B hB cfg).length +
            (headShapes B cfg.head).length))) :=
        length_five _ _ _ _ _
    _ = 7 + (121 + (121 + (121 + 2))) := by
        rw [stem_length, hHead, group_length, group_length, group_length]
    _ = 372 := rfl

/-- `build` places the image batch at id 372, after the 372 state references. -/
theorem inputs_length (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) :
    (classifierInputs B hB cfg).length = 373 := by
  show (classifierShapes B hB cfg ++ [ModernShakeConvolution.inputShape B 3 size32]).length =
    373
  rw [List.length_append, classifier_length] <;> rfl

/-! ### Flags and state have the same length, component by component -/

theorem stem_flags_size (B : Nat) (hB : 0 < B) (cfg : StemConfig) :
    (Runtime.Autograd.Model.Layers.Seq.requiresGrad (shakeStem B hB cfg)).size =
      (stemShapes B hB cfg).length := by
  rw [stem_flags, stem_length] <;> rfl

theorem projection_flags_size {B inC halfC outC : Nat} {inSize : Tensor Nat [2]}
    {stride : Nat} {outSize : Tensor Nat [2]}
    (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg : BlockConfig) :
    (ModernShakeConcreteBlock.blockRequiresGrad (groupSkip g cfgS)
        (groupProjBranch g cfg.first) (groupProjBranch g cfg.second)).size =
      (projectionShapes g cfgS cfg).length := by
  rw [projection_flags, projection_length] <;>
    first
      | (simp only [Array.size_append] <;> rfl)
      | rfl
      | decide

theorem identity_flags_size {B inC halfC outC : Nat} {inSize : Tensor Nat [2]}
    {stride : Nat} {outSize : Tensor Nat [2]}
    (g : GroupGeometry B inC halfC outC inSize stride outSize) (cfg : BlockConfig) :
    (ModernShakeConcreteBlock.blockRequiresGrad
        (ModernShakeConcreteBlock.identitySkip B outC outSize)
        (groupIdBranch g cfg.first) (groupIdBranch g cfg.second)).size =
      (identityShapes g cfg).length := by
  rw [identity_flags, identity_length] <;>
    first
      | (simp only [Array.size_append] <;> rfl)
      | rfl
      | decide

theorem group_flags_size {B inC halfC outC : Nat} {inSize : Tensor Nat [2]} {stride : Nat}
    {outSize : Tensor Nat [2]} (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg₀ cfg₁ cfg₂ cfg₃ : BlockConfig) :
    (groupRequiresGrad g cfgS cfg₀ cfg₁ cfg₂ cfg₃).size =
      (groupShapes g cfgS cfg₀ cfg₁ cfg₂ cfg₃).length := by
  rw [group_flags, group_length] <;>
    first
      | (simp only [Array.size_append] <;> rfl)
      | rfl
      | decide

theorem head_flags_size (B : Nat) (cfg : HeadConfig) :
    (Runtime.Autograd.Model.Layers.Seq.requiresGrad (shakeHead B cfg)).size =
      (headShapes B cfg).length := by
  rw [head_flags, head_shapes] <;> rfl

/-- The actual `classifierRequiresGrad` has exactly one flag per entry of
`classifierShapes`. Together with `classifierRequiresGrad_eq` and the
component sizes above, the flags align with the state, component by component
and in the same order. -/
theorem classifier_flags_size (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) :
    (classifierRequiresGrad B hB cfg).size = (classifierShapes B hB cfg).length := by
  rw [classifierRequiresGrad_eq, classifier_length] <;>
    first
      | (simp only [Array.size_append] <;> rfl)
      | rfl
      | decide

/-! ### Composition: an invalid image reference stays an error

State references 0–371 are valid; the image reference is 999. The first index
check of the whole classifier is the stem convolution's reshape of its input,
so the classifier returns that check's error unchanged, in either mode and for
every configuration and selection. -/

theorem invalid_input (α Δ : Type) [Storage α] [Context α] (cfg : ClassifierConfig)
    (mode : Runtime.Autograd.Model.Layers.Mode) (sel : BlockSelection α Δ 2) :
    GraphM.run
        (shakeClassifier (α := α) (Δ := Δ) (Γ := classifierInputs 2 (by decide) cfg) 2
          (by decide) cfg mode sel (refsFrom (classifierShapes 2 (by decide) cfg) 0)
          ({ id := 999 } : GraphM.Var (ModernShakeConvolution.inputShape 2 3 size32))) =
      .error "typed GraphM: invalid id=999 for ctxLen=373" := by
  have hpos : (0 : Nat) < 2 := by decide
  -- The context length at the first check is the compiled `inputs_length`. The
  -- context mentions the free `cfg`, so `whnf` does not fold this length to a
  -- numeral by itself.
  have hlen : GraphM.ctxLen (Γ := classifierInputs 2 hpos cfg) [] = 373 := by
    show (classifierInputs 2 hpos cfg ++ []).length = 373
    rw [List.append_nil, inputs_length]
  -- The expected literal is the library's `mkIdx` message at that length.
  have hmsg :
      s!"typed GraphM: invalid id={(999 : Nat)} for ctxLen={GraphM.ctxLen (Γ := classifierInputs 2 hpos cfg) []}" =
        "typed GraphM: invalid id=999 for ctxLen=373" := by
    rw [hlen]
    rfl
  rw [← hmsg]
  apply shakeClassifier_stem_error
  cases mode <;> rfl

end ModernShakeClassifierChecks
