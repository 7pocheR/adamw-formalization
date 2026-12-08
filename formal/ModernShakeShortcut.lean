import ModernShakeConvolution
import NN.API.Neural.Blocks

/-!
The shortcut of the retained modern Shake-Shake block, built from the pinned
library. It is a distinct Lean-native program, not a proof about the historical
Lua execution.

**Identity.** `identity σ` is the library's empty sequence. It preserves the
complete input shape. This is the historical `nn.Identity` case, where input and
output planes agree.

**Projection.** `projection` follows `shakeshakeblock.lua:66-87`:

1. library `relu`;
2. two paths on the same post-ReLU input, combined by the library's
   `Layer.combineBranches` with path one first:
   - path one: library `avgPool` (1×1, block stride, no padding), then library
     `conv` (1×1, stride 1, no padding) to `halfC` channels;
   - path two: `shiftLayer`, then the same pooling and convolution;
3. `channelConcat`, concatenating along the channel axis of
   `[batch, channels, spatial…]`;
4. library `batchNorm` on `halfC + halfC` channels.

The historical comment calls `JoinTable(2)` the "width" dimension. In the
batched layout it is the channel axis, and that is what is implemented here.

**The shift.** `shiftLayer` moves the content right and down by one pixel. Zeros
enter at the top row and left column; the last row and column are dropped. It
is composed narrowly from the library's `Ops` operations `swapAdjacentAtDepth`,
`slice`, `const` and `concat`, following the library's own
`Fourier.padFrequencies` idiom (`const` zeros, `concat`, then a type cast). It
is not a general padding library.

**Explicit conditions.** All of the following are explicit parameters or
hypotheses:

- seeds and `Init.Scheme`s, momentum and epsilon;
- `hSize : inputSize.to Shape = [H, W]`, because the library layers type
  spatial inputs by `inputSize.to Shape`;
- `0 < H` and `0 < W`;
- the batch-normalization positivity condition.

The modern differences are kept, as in `ModernShakeConvolution`:

- library `conv` owns a trainable, zero-initialized bias;
- no scheme is identified with the historical initializer;
- epsilon is a rational converted by `Context.ofRat`;
- `Seq.validate` is not run;
- buffer-update declarations are not registrations, and registrations are not
  persistent updates.
-/

namespace ModernShakeShortcut

open Spec TorchLean TorchLean.Tensor

/-! ### Identity -/

/-- Identity shortcut: the library's empty sequence. -/
def identity (σ : Shape) : Runtime.Autograd.Model.Layers.Seq σ σ :=
  Runtime.Autograd.Model.Layers.Seq.id σ

/-- No state, no gradient flags, no buffer-update declaration. -/
theorem identity_state (σ : Shape) :
    Runtime.Autograd.Model.Layers.Seq.stateShapes (identity σ) = [] ∧
    Runtime.Autograd.Model.Layers.Seq.requiresGrad (identity σ) = #[] ∧
    Runtime.Autograd.Model.Layers.Seq.hasBufferUpdates (identity σ) = false :=
  ⟨rfl, rfl, rfl⟩

/-! ### The right/down shift on `[B, C, H, W]` -/

section Shift

variable {α : Type} [Storage α] [Context α] {m : Type → Type} [Monad m]
  [Runtime.Autograd.Torch.Ops (m := m) (α := α)]

/-- Shift down by one row: a zero row on top, the last row dropped. The height
axis is brought to the front by two adjacent swaps and restored afterwards. -/
def shiftDown (B C H W : Nat) (hH : 0 < H)
    (x : Runtime.Autograd.Torch.Ref (m := m) (α := α) [B, C, H, W]) :
    m (Runtime.Autograd.Torch.Ref (m := m) (α := α) [B, C, H, W]) := do
  let x₁ ← Runtime.Autograd.Torch.swapAdjacentAtDepth (m := m) (α := α) 1 x
  let x₂ ← Runtime.Autograd.Torch.swapAdjacentAtDepth (m := m) (α := α) 0 x₁
  let kept ← Runtime.Autograd.Torch.slice (m := m) (α := α) (nDim := H) (s := [B, C, W])
    0 (H - 1) (by omega) x₂
  let zero ← Runtime.Autograd.Torch.const (m := m) (α := α) (s := [1, B, C, W])
    (Tensor.zeros (α := α) [1, B, C, W])
  let joined ← Runtime.Autograd.Torch.concat (m := m) (α := α) (nDim := 1) (mDim := H - 1)
    (s := [B, C, W]) zero kept
  have hRows : 1 + (H - 1) = H := by omega
  let shifted : Runtime.Autograd.Torch.Ref (m := m) (α := α)
      (Spec.Shape.prependDim [B, C, W] H) :=
    hRows ▸ joined
  let y₁ ← Runtime.Autograd.Torch.swapAdjacentAtDepth (m := m) (α := α) 0 shifted
  Runtime.Autograd.Torch.swapAdjacentAtDepth (m := m) (α := α) 1 y₁

/-- Shift right by one column: a zero column on the left, the last column
dropped. -/
def shiftRight (B C H W : Nat) (hW : 0 < W)
    (x : Runtime.Autograd.Torch.Ref (m := m) (α := α) [B, C, H, W]) :
    m (Runtime.Autograd.Torch.Ref (m := m) (α := α) [B, C, H, W]) := do
  let x₁ ← Runtime.Autograd.Torch.swapAdjacentAtDepth (m := m) (α := α) 2 x
  let x₂ ← Runtime.Autograd.Torch.swapAdjacentAtDepth (m := m) (α := α) 1 x₁
  let x₃ ← Runtime.Autograd.Torch.swapAdjacentAtDepth (m := m) (α := α) 0 x₂
  let kept ← Runtime.Autograd.Torch.slice (m := m) (α := α) (nDim := W) (s := [B, C, H])
    0 (W - 1) (by omega) x₃
  let zero ← Runtime.Autograd.Torch.const (m := m) (α := α) (s := [1, B, C, H])
    (Tensor.zeros (α := α) [1, B, C, H])
  let joined ← Runtime.Autograd.Torch.concat (m := m) (α := α) (nDim := 1) (mDim := W - 1)
    (s := [B, C, H]) zero kept
  have hCols : 1 + (W - 1) = W := by omega
  let shifted : Runtime.Autograd.Torch.Ref (m := m) (α := α)
      (Spec.Shape.prependDim [B, C, H] W) :=
    hCols ▸ joined
  let y₁ ← Runtime.Autograd.Torch.swapAdjacentAtDepth (m := m) (α := α) 0 shifted
  let y₂ ← Runtime.Autograd.Torch.swapAdjacentAtDepth (m := m) (α := α) 1 y₁
  Runtime.Autograd.Torch.swapAdjacentAtDepth (m := m) (α := α) 2 y₂

/-- The historical `SpatialZeroPadding(1, -1, 1, -1)`: down, then right. -/
def shiftRightDown (B C H W : Nat) (hH : 0 < H) (hW : 0 < W)
    (x : Runtime.Autograd.Torch.Ref (m := m) (α := α) [B, C, H, W]) :
    m (Runtime.Autograd.Torch.Ref (m := m) (α := α) [B, C, H, W]) := do
  let y ← shiftDown (m := m) (α := α) B C H W hH x
  shiftRight (m := m) (α := α) B C H W hW y

end Shift

/-- The library layers type a spatial input by `inputSize.to Shape`. Under
`hSize`, that is the explicit `[B, C, H, W]`. -/
theorem shapeBridge (B C : Nat) (inputSize : Tensor Nat [2]) (H W : Nat)
    (hSize : inputSize.to Shape = [H, W]) :
    ((inputSize.to Shape).prependDim C).prependDim B = [B, C, H, W] := by
  rw [hSize] <;> rfl

/-- Input shape of the shortcut, as typed by library `avgPool`. -/
abbrev inShape (B C : Nat) (inputSize : Tensor Nat [2]) : Shape :=
  ((inputSize.to Shape).prependDim C).prependDim B

/-- The shift as a stateless layer on the library-typed input shape. -/
def shiftLayer (B C H W : Nat) (hH : 0 < H) (hW : 0 < W) (inputSize : Tensor Nat [2])
    (hSize : inputSize.to Shape = [H, W]) :
    Runtime.Autograd.Model.Layers.Layer (inShape B C inputSize) (inShape B C inputSize) :=
  { kind := "ShiftRightDown"
    stateShapes := []
    initState := .nil
    forward := fun _ {α} _ _ =>
      fun {m} _ _ =>
        fun input =>
          show m (Runtime.Autograd.Torch.Ref (m := m) (α := α) (inShape B C inputSize)) from do
            let x : Runtime.Autograd.Torch.Ref (m := m) (α := α) [B, C, H, W] :=
              (shapeBridge B C inputSize H W hSize) ▸ input
            let y ← shiftRightDown (m := m) (α := α) B C H W hH hW x
            let z : Runtime.Autograd.Torch.Ref (m := m) (α := α)
                (((inputSize.to Shape).prependDim C).prependDim B) :=
              (shapeBridge B C inputSize H W hSize).symm ▸ y
            pure z }

/-! ### The two paths -/

/-- 1×1 kernel. -/
def kernel1 : Tensor Nat [2] := Tensor.full [2] 1

/-- No padding. -/
def pad0 : Tensor Nat [2] := Tensor.full [2] 0

/-- Spatial extent after the 1×1 average pooling at the block stride. -/
def pooledSpatial (inputSize : Tensor Nat [2]) (stride : Nat) : Tensor Nat [2] :=
  Spec.poolOutSpatialPad inputSize kernel1 (ModernShakeConvolution.strideOf stride) pad0

/-- Spatial extent after the 1×1 convolution: unit stride, no padding. -/
def outSpatial (inputSize : Tensor Nat [2]) (stride : Nat) : Tensor Nat [2] :=
  Spec.convOutSpatial (pooledSpatial inputSize stride) kernel1
    (ModernShakeConvolution.strideOf 1) pad0

/-- The 1×1 convolution preserves the pooled extent. This is the library lemma
`Spec.convOutSpatial_unit`. -/
theorem outSpatial_eq (inputSize : Tensor Nat [2]) (stride : Nat) :
    outSpatial inputSize stride = pooledSpatial inputSize stride :=
  Spec.convOutSpatial_unit (pooledSpatial inputSize stride)

/-- Output shape of either path: `halfC` channels on the pooled grid. -/
abbrev halfShape (B halfC : Nat) (inputSize : Tensor Nat [2]) (stride : Nat) : Shape :=
  Shape.dim B (Shape.dim halfC ((outSpatial inputSize stride).to Shape))

/-- Library `avgPool`, 1×1, at the block stride, no padding. -/
def pool (B C : Nat) (inputSize : Tensor Nat [2]) (stride : Nat) :
    Runtime.Autograd.Model.Layers.Layer (inShape B C inputSize)
      (Shape.dim B (Shape.dim C ((pooledSpatial inputSize stride).to Shape))) :=
  Runtime.Autograd.Model.Layers.avgPool B 2 C kernel1
    (ModernShakeConvolution.strideOf stride) pad0 inputSize

/-- Library `conv`, 1×1, unit stride, no padding, `C → halfC`. -/
def project (B C halfC : Nat) (inputSize : Tensor Nat [2]) (stride seed : Nat)
    (init : Runtime.Autograd.Torch.Init.Scheme) :
    Runtime.Autograd.Model.Layers.Layer
      (Shape.dim B (Shape.dim C ((pooledSpatial inputSize stride).to Shape)))
      (halfShape B halfC inputSize stride) :=
  Runtime.Autograd.Model.Layers.conv B 2 C halfC kernel1
    (ModernShakeConvolution.strideOf 1) pad0 (pooledSpatial inputSize stride) seed init

/-- Path one: pooling, then projection. -/
def pathOne (B C halfC : Nat) (inputSize : Tensor Nat [2]) (stride seed : Nat)
    (init : Runtime.Autograd.Torch.Init.Scheme) :
    Runtime.Autograd.Model.Layers.Seq (inShape B C inputSize)
      (halfShape B halfC inputSize stride) :=
  Runtime.Autograd.Model.Layers.Seq.cons (pool B C inputSize stride)
    (Runtime.Autograd.Model.Layers.Seq.cons (project B C halfC inputSize stride seed init)
      (Runtime.Autograd.Model.Layers.Seq.id _))

/-- Path two: shift, then pooling, then projection. -/
def pathTwo (B C halfC H W : Nat) (hH : 0 < H) (hW : 0 < W) (inputSize : Tensor Nat [2])
    (hSize : inputSize.to Shape = [H, W]) (stride seed : Nat)
    (init : Runtime.Autograd.Torch.Init.Scheme) :
    Runtime.Autograd.Model.Layers.Seq (inShape B C inputSize)
      (halfShape B halfC inputSize stride) :=
  Runtime.Autograd.Model.Layers.Seq.cons (shiftLayer B C H W hH hW inputSize hSize)
    (Runtime.Autograd.Model.Layers.Seq.cons (pool B C inputSize stride)
      (Runtime.Autograd.Model.Layers.Seq.cons (project B C halfC inputSize stride seed init)
        (Runtime.Autograd.Model.Layers.Seq.id _)))

/-- Channel concatenation of `[B, c₁, spatial…]` and `[B, c₂, spatial…]`, first
operand first. It swaps the batch and channel axes, concatenates on the leading
axis, then swaps back. Only library `Ops` operations are used, so it is defined
for every backend, as `Layer.combineBranches` requires. -/
def channelConcat (B c₁ c₂ : Nat) (spatial : Shape) :
    ∀ {α : Type}, [Storage α] → [Context α] →
      ∀ {m : Type → Type}, [Monad m] → [Runtime.Autograd.Torch.Ops (m := m) (α := α)] →
        TorchLean.Runtime.ValueRef (m := m) (α := α) (Shape.dim B (Shape.dim c₁ spatial)) →
        TorchLean.Runtime.ValueRef (m := m) (α := α) (Shape.dim B (Shape.dim c₂ spatial)) →
        m (TorchLean.Runtime.ValueRef (m := m) (α := α)
          (Shape.dim B (Shape.dim (c₁ + c₂) spatial))) :=
  fun {α} _ _ {m} _ _ a b => do
    let a' ← Runtime.Autograd.Torch.swapAdjacentAtDepth (m := m) (α := α) 0 a
    let b' ← Runtime.Autograd.Torch.swapAdjacentAtDepth (m := m) (α := α) 0 b
    let joined ← Runtime.Autograd.Torch.concat (m := m) (α := α) (nDim := c₁) (mDim := c₂)
      (s := Shape.dim B spatial) a' b'
    Runtime.Autograd.Torch.swapAdjacentAtDepth (m := m) (α := α) 0 joined

/-- Output shape of the projection shortcut. -/
abbrev projShape (B halfC : Nat) (inputSize : Tensor Nat [2]) (stride : Nat) : Shape :=
  Shape.dim B (Shape.dim (halfC + halfC) ((outSpatial inputSize stride).to Shape))

/-- The projection shortcut: ReLU, the two paths with channel concatenation,
then batch normalization. -/
def projection (B C halfC H W : Nat) (hH : 0 < H) (hW : 0 < W)
    (inputSize : Tensor Nat [2]) (hSize : inputSize.to Shape = [H, W]) (stride : Nat)
    (seed₁ seed₂ : Nat) (init₁ init₂ : Runtime.Autograd.Torch.Init.Scheme)
    (momentum : Float) (eps : Rat)
    (hNorm : (projShape B halfC inputSize stride).wellFormed) :
    Runtime.Autograd.Model.Layers.Seq (inShape B C inputSize)
      (projShape B halfC inputSize stride) :=
  Runtime.Autograd.Model.Layers.Seq.cons Runtime.Autograd.Model.Layers.relu
    (Runtime.Autograd.Model.Layers.Seq.cons
      (TorchLean.nn.Layer.combineBranches "ShakeShortcut"
        (pathOne B C halfC inputSize stride seed₁ init₁)
        (pathTwo B C halfC H W hH hW inputSize hSize stride seed₂ init₂)
        (channelConcat B halfC halfC ((outSpatial inputSize stride).to Shape)))
      (Runtime.Autograd.Model.Layers.Seq.cons
        (Runtime.Autograd.Model.Layers.batchNorm B (halfC + halfC)
          ((outSpatial inputSize stride).to Shape) hNorm momentum eps)
        (Runtime.Autograd.Model.Layers.Seq.id _)))

/-- State order:

- the path-one convolution's weight and bias;
- the path-two convolution's weight and bias;
- batch normalization's scale, bias, running mean, running variance and
  momentum.

The ReLU, shift and pooling layers own no state. -/
theorem projection_stateShapes (B C halfC H W : Nat) (hH : 0 < H) (hW : 0 < W)
    (inputSize : Tensor Nat [2]) (hSize : inputSize.to Shape = [H, W]) (stride : Nat)
    (seed₁ seed₂ : Nat) (init₁ init₂ : Runtime.Autograd.Torch.Init.Scheme)
    (momentum : Float) (eps : Rat)
    (hNorm : (projShape B halfC inputSize stride).wellFormed) :
    Runtime.Autograd.Model.Layers.Seq.stateShapes
        (projection B C halfC H W hH hW inputSize hSize stride seed₁ seed₂ init₁ init₂
          momentum eps hNorm) =
      [((kernel1.to Shape).prependDim C).prependDim halfC, [halfC],
        ((kernel1.to Shape).prependDim C).prependDim halfC, [halfC],
        [halfC + halfC], [halfC + halfC], [halfC + halfC], [halfC + halfC], []] :=
  rfl

/-! Each layer's own `requiresGrad` field, read from the library constructor
that `projection` uses. The `combineBranches` field is stated for arbitrary
branches, because `projection_requiresGrad` unfolds `pathOne` and `pathTwo` in
the same simplification. -/

private theorem flags_relu (s : Shape) :
    (Runtime.Autograd.Model.Layers.relu (s := s)).requiresGrad = #[] :=
  rfl

private theorem flags_shiftLayer (B C H W : Nat) (hH : 0 < H) (hW : 0 < W)
    (inputSize : Tensor Nat [2]) (hSize : inputSize.to Shape = [H, W]) :
    (shiftLayer B C H W hH hW inputSize hSize).requiresGrad = #[] :=
  rfl

private theorem flags_pool (B C : Nat) (inputSize : Tensor Nat [2]) (stride : Nat) :
    (pool B C inputSize stride).requiresGrad = #[] :=
  rfl

private theorem flags_project (B C halfC : Nat) (inputSize : Tensor Nat [2])
    (stride seed : Nat) (init : Runtime.Autograd.Torch.Init.Scheme) :
    (project B C halfC inputSize stride seed init).requiresGrad = #[true, true] :=
  rfl

private theorem flags_batchNorm (batch channels : Nat) (spatial : Shape)
    (hWellFormed : (Shape.dim batch (Shape.dim channels spatial)).wellFormed)
    (momentum : Float) (eps : Rat) :
    (Runtime.Autograd.Model.Layers.batchNorm batch channels spatial hWellFormed momentum
      eps).requiresGrad = #[true, true, false, false, false] :=
  rfl

private theorem flags_combineBranches {σ τ₁ τ₂ υ : Shape} (kind : String)
    (f : Runtime.Autograd.Model.Layers.Seq σ τ₁) (g : Runtime.Autograd.Model.Layers.Seq σ τ₂)
    (combine : ∀ {α : Type}, [Storage α] → [Context α] →
      ∀ {m : Type → Type}, [Monad m] → [Runtime.Autograd.Torch.Ops (m := m) (α := α)] →
        TorchLean.Runtime.ValueRef (m := m) (α := α) τ₁ →
        TorchLean.Runtime.ValueRef (m := m) (α := α) τ₂ →
        m (TorchLean.Runtime.ValueRef (m := m) (α := α) υ)) :
    Runtime.Autograd.Model.Layers.Layer.requiresGrad
        (TorchLean.nn.Layer.combineBranches kind f g combine) =
      Runtime.Autograd.Model.Layers.Seq.requiresGrad f ++
        Runtime.Autograd.Model.Layers.Seq.requiresGrad g :=
  rfl

/-- Gradient flags in the same order. The four convolution parameters and the
normalization scale and bias are trainable. Running statistics and momentum are
buffers. -/
theorem projection_requiresGrad (B C halfC H W : Nat) (hH : 0 < H) (hW : 0 < W)
    (inputSize : Tensor Nat [2]) (hSize : inputSize.to Shape = [H, W]) (stride : Nat)
    (seed₁ seed₂ : Nat) (init₁ init₂ : Runtime.Autograd.Torch.Init.Scheme)
    (momentum : Float) (eps : Rat)
    (hNorm : (projShape B halfC inputSize stride).wellFormed) :
    Runtime.Autograd.Model.Layers.Seq.requiresGrad
        (projection B C halfC H W hH hW inputSize hSize stride seed₁ seed₂ init₁ init₂
          momentum eps hNorm) =
      #[true, true, true, true, true, true, false, false, false] := by
  apply Array.ext'
  simp only [projection, pathOne, pathTwo, Runtime.Autograd.Model.Layers.Seq.requiresGrad,
    Runtime.Autograd.Model.Layers.Seq.Internal.requiresGradAux, Array.toList_append,
    flags_relu, flags_combineBranches, flags_shiftLayer, flags_pool, flags_project,
    flags_batchNorm]
  all_goals
    first
      | rfl
      | decide

/-- At least one layer of the projection shortcut declares buffer updates. This
Boolean disjunction alone proves neither which layers declare updates nor how
many. It is a static declaration, not a registration and not an update. -/
theorem projection_hasBufferUpdates (B C halfC H W : Nat) (hH : 0 < H) (hW : 0 < W)
    (inputSize : Tensor Nat [2]) (hSize : inputSize.to Shape = [H, W]) (stride : Nat)
    (seed₁ seed₂ : Nat) (init₁ init₂ : Runtime.Autograd.Torch.Init.Scheme)
    (momentum : Float) (eps : Rat)
    (hNorm : (projShape B halfC inputSize stride).wellFormed) :
    Runtime.Autograd.Model.Layers.Seq.hasBufferUpdates
        (projection B C halfC H W hH hW inputSize hSize stride seed₁ seed₂ init₁ init₂
          momentum eps hNorm) = true :=
  rfl

end ModernShakeShortcut
