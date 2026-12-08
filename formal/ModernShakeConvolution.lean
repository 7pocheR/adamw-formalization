import ModernShakeBranches
import NN.Runtime.Autograd.Model.Layers.Activations
import NN.Runtime.Autograd.Model.Layers.ConvPool
import NN.Runtime.Autograd.Model.Layers.Normalization
import NN.Spec.Layers.Conv
import NN.Tensor.Conversion

/-!
The convolutional branch of the retained modern Shake-Shake block. It is built
only from the pinned library's existing constructors, in this order:

1. `Layers.relu`;
2. `Layers.conv`, 3x3, at the block stride, padding one;
3. `Layers.batchNorm`;
4. `Layers.relu`;
5. `Layers.conv`, 3x3, stride one, padding one;
6. `Layers.batchNorm`.

The first convolution changes the channel width and possibly the spatial
extent. The second keeps the width, and `outSpatial_eq` (from the library lemma
`Spec.convOutSpatial_same`) shows it keeps its input's spatial extent.

**Explicit parameters.** Batch size, channels, input spatial size, stride,
both weight-initialization schemes and seeds, and both batch-normalization
momenta and epsilons are explicit parameters. No experiment protocol is
selected here. The batch-normalization `wellFormed` positivity proofs are
explicit hypotheses.

**Differences kept visible.**

- Library `conv` owns a trainable bias, initialized to zero. The historical
  code removes it when cuDNN is at least version 4.
- The weight scheme is supplied explicitly rather than inherited from
  library `conv`'s default argument, and no scheme is identified with the historical
  `normal(0, sqrt(2/n))` initializer.
- Epsilon is a rational configuration value converted by `Context.ofRat`.
  Positivity of the rational does not imply positivity after conversion to a
  machine format.

Nothing here proves seed-independence, identity with the historical
initializer, native arithmetic equivalence, or a translation of Lua or Python
code.

**Buffer updates.** The batch-normalization layers declare `updateBuffers`.
This module does not prove that any callback is registered. `Seq.forwardState`
registers one only when all of these hold:

- the layer's forward has succeeded;
- the mode is `.train`;
- `updatesBuffersInForward` is false;
- the backend's optional `Ops.updateBuffers?` is present.

Earlier operations may fail first. Registration, where it happens, is not
execution or persistence of an update.

**Validation.** The positivity hypotheses `hMid` and `hOut` are only the
type-level arguments of `batchNorm`. They do not replace the library's
value-level `Seq.validate` checks on channels, stride and kernel, epsilon,
momentum and the initialization scheme, which this module does not run.
Constructing `branch` is not protocol validation.
-/

namespace ModernShakeConvolution

open Spec TorchLean TorchLean.Tensor

/-- The 3x3 kernel. Each axis has the odd extent `2 * 1 + 1`, the form used by
the library lemma `Spec.convOutSpatial_same`. -/
def kernel3 : Tensor Nat [2] := (Tensor.full [2] 1).map (fun p => 2 * p + 1)

/-- Padding one on both spatial axes. -/
def pad1 : Tensor Nat [2] := Tensor.full [2] 1

/-- The same stride on both spatial axes. -/
def strideOf (stride : Nat) : Tensor Nat [2] := Tensor.full [2] stride

/-- Spatial extent after the first convolution. -/
def midSpatial (inputSize : Tensor Nat [2]) (stride : Nat) : Tensor Nat [2] :=
  Spec.convOutSpatial inputSize kernel3 (strideOf stride) pad1

/-- Spatial extent after the second convolution: stride one, padding one. -/
def outSpatial (inputSize : Tensor Nat [2]) (stride : Nat) : Tensor Nat [2] :=
  Spec.convOutSpatial (midSpatial inputSize stride) kernel3 (strideOf 1) pad1

/-- Input shape `[batch, inC, spatial...]`, as typed by library `conv`. -/
abbrev inputShape (batch inC : Nat) (inputSize : Tensor Nat [2]) : Shape :=
  ((inputSize.to Shape).prependDim inC).prependDim batch

/-- Shape after the first convolution. -/
abbrev midShape (batch outC : Nat) (inputSize : Tensor Nat [2]) (stride : Nat) : Shape :=
  Shape.dim batch (Shape.dim outC ((midSpatial inputSize stride).to Shape))

/-- Shape after the second convolution. -/
abbrev outShape (batch outC : Nat) (inputSize : Tensor Nat [2]) (stride : Nat) : Shape :=
  Shape.dim batch (Shape.dim outC ((outSpatial inputSize stride).to Shape))

/-- The second convolution preserves its input's spatial extent. This is the
library lemma `Spec.convOutSpatial_same` with radius one. -/
theorem outSpatial_eq (inputSize : Tensor Nat [2]) (stride : Nat) :
    outSpatial inputSize stride = midSpatial inputSize stride :=
  Spec.convOutSpatial_same (midSpatial inputSize stride) (Tensor.full [2] 1)

/-- Layer 2: library `conv`, 3x3, at the block stride, padding one. -/
def firstConv (batch inC outC : Nat) (inputSize : Tensor Nat [2]) (stride seed : Nat)
    (init : Runtime.Autograd.Torch.Init.Scheme) :
    Runtime.Autograd.Model.Layers.Layer (inputShape batch inC inputSize)
      (midShape batch outC inputSize stride) :=
  Runtime.Autograd.Model.Layers.conv batch 2 inC outC kernel3 (strideOf stride) pad1
    inputSize seed init

/-- Layer 3: library `batchNorm` over the first convolution's output. -/
def firstNorm (batch outC : Nat) (inputSize : Tensor Nat [2]) (stride : Nat)
    (hMid : (midShape batch outC inputSize stride).wellFormed)
    (momentum : Float) (eps : Rat) :
    Runtime.Autograd.Model.Layers.Layer (midShape batch outC inputSize stride)
      (midShape batch outC inputSize stride) :=
  Runtime.Autograd.Model.Layers.batchNorm batch outC
    ((midSpatial inputSize stride).to Shape) hMid momentum eps

/-- Layer 5: library `conv`, 3x3, stride one, padding one, width `outC`. -/
def secondConv (batch outC : Nat) (inputSize : Tensor Nat [2]) (stride seed : Nat)
    (init : Runtime.Autograd.Torch.Init.Scheme) :
    Runtime.Autograd.Model.Layers.Layer (midShape batch outC inputSize stride)
      (outShape batch outC inputSize stride) :=
  Runtime.Autograd.Model.Layers.conv batch 2 outC outC kernel3 (strideOf 1) pad1
    (midSpatial inputSize stride) seed init

/-- Layer 6: library `batchNorm` over the second convolution's output. -/
def secondNorm (batch outC : Nat) (inputSize : Tensor Nat [2]) (stride : Nat)
    (hOut : (outShape batch outC inputSize stride).wellFormed)
    (momentum : Float) (eps : Rat) :
    Runtime.Autograd.Model.Layers.Layer (outShape batch outC inputSize stride)
      (outShape batch outC inputSize stride) :=
  Runtime.Autograd.Model.Layers.batchNorm batch outC
    ((outSpatial inputSize stride).to Shape) hOut momentum eps

/-- The six-layer branch as a library `Seq`, in source order. -/
def branch (batch inC outC : Nat) (inputSize : Tensor Nat [2]) (stride : Nat)
    (seed₁ seed₂ : Nat) (init₁ init₂ : Runtime.Autograd.Torch.Init.Scheme)
    (momentum₁ momentum₂ : Float) (eps₁ eps₂ : Rat)
    (hMid : (midShape batch outC inputSize stride).wellFormed)
    (hOut : (outShape batch outC inputSize stride).wellFormed) :
    Runtime.Autograd.Model.Layers.Seq (inputShape batch inC inputSize)
      (outShape batch outC inputSize stride) :=
  Runtime.Autograd.Model.Layers.Seq.cons Runtime.Autograd.Model.Layers.relu
    (Runtime.Autograd.Model.Layers.Seq.cons
      (firstConv batch inC outC inputSize stride seed₁ init₁)
      (Runtime.Autograd.Model.Layers.Seq.cons
        (firstNorm batch outC inputSize stride hMid momentum₁ eps₁)
        (Runtime.Autograd.Model.Layers.Seq.cons Runtime.Autograd.Model.Layers.relu
          (Runtime.Autograd.Model.Layers.Seq.cons
            (secondConv batch outC inputSize stride seed₂ init₂)
            (Runtime.Autograd.Model.Layers.Seq.cons
              (secondNorm batch outC inputSize stride hOut momentum₂ eps₂)
              (Runtime.Autograd.Model.Layers.Seq.id _))))))

/-- The branch is the library's left-to-right sequential composition (`>>>`)
of the six one-layer sequences. -/
theorem branch_comp (batch inC outC : Nat) (inputSize : Tensor Nat [2]) (stride : Nat)
    (seed₁ seed₂ : Nat) (init₁ init₂ : Runtime.Autograd.Torch.Init.Scheme)
    (momentum₁ momentum₂ : Float) (eps₁ eps₂ : Rat)
    (hMid : (midShape batch outC inputSize stride).wellFormed)
    (hOut : (outShape batch outC inputSize stride).wellFormed) :
    branch batch inC outC inputSize stride seed₁ seed₂ init₁ init₂ momentum₁ momentum₂
        eps₁ eps₂ hMid hOut =
      Runtime.Autograd.Model.Layers.Seq.comp
        (Runtime.Autograd.Model.Layers.Seq.fromLayer Runtime.Autograd.Model.Layers.relu)
        (Runtime.Autograd.Model.Layers.Seq.comp
          (Runtime.Autograd.Model.Layers.Seq.fromLayer
            (firstConv batch inC outC inputSize stride seed₁ init₁))
          (Runtime.Autograd.Model.Layers.Seq.comp
            (Runtime.Autograd.Model.Layers.Seq.fromLayer
              (firstNorm batch outC inputSize stride hMid momentum₁ eps₁))
            (Runtime.Autograd.Model.Layers.Seq.comp
              (Runtime.Autograd.Model.Layers.Seq.fromLayer
                Runtime.Autograd.Model.Layers.relu)
              (Runtime.Autograd.Model.Layers.Seq.comp
                (Runtime.Autograd.Model.Layers.Seq.fromLayer
                  (secondConv batch outC inputSize stride seed₂ init₂))
                (Runtime.Autograd.Model.Layers.Seq.fromLayer
                  (secondNorm batch outC inputSize stride hOut momentum₂ eps₂)))))) :=
  rfl

/-- State order, in source order: the first convolution's weight and bias, the
first batch normalization's scale, bias, running mean, running variance and
momentum, then the same seven entries for the second convolution and batch
normalization. The ReLU layers own no state. -/
theorem branch_stateShapes (batch inC outC : Nat) (inputSize : Tensor Nat [2])
    (stride : Nat) (seed₁ seed₂ : Nat) (init₁ init₂ : Runtime.Autograd.Torch.Init.Scheme)
    (momentum₁ momentum₂ : Float) (eps₁ eps₂ : Rat)
    (hMid : (midShape batch outC inputSize stride).wellFormed)
    (hOut : (outShape batch outC inputSize stride).wellFormed) :
    Runtime.Autograd.Model.Layers.Seq.stateShapes
        (branch batch inC outC inputSize stride seed₁ seed₂ init₁ init₂
          momentum₁ momentum₂ eps₁ eps₂ hMid hOut) =
      [((kernel3.to Shape).prependDim inC).prependDim outC, [outC],
        [outC], [outC], [outC], [outC], [],
        ((kernel3.to Shape).prependDim outC).prependDim outC, [outC],
        [outC], [outC], [outC], [outC], []] :=
  rfl

/-! Each layer's own `requiresGrad` field, read from the library constructor
that `branch` uses. -/

private theorem flags_relu (s : Shape) :
    (Runtime.Autograd.Model.Layers.relu (s := s)).requiresGrad = #[] :=
  rfl

private theorem flags_firstConv (batch inC outC : Nat) (inputSize : Tensor Nat [2])
    (stride seed : Nat) (init : Runtime.Autograd.Torch.Init.Scheme) :
    (firstConv batch inC outC inputSize stride seed init).requiresGrad = #[true, true] :=
  rfl

private theorem flags_firstNorm (batch outC : Nat) (inputSize : Tensor Nat [2])
    (stride : Nat) (hMid : (midShape batch outC inputSize stride).wellFormed)
    (momentum : Float) (eps : Rat) :
    (firstNorm batch outC inputSize stride hMid momentum eps).requiresGrad =
      #[true, true, false, false, false] :=
  rfl

private theorem flags_secondConv (batch outC : Nat) (inputSize : Tensor Nat [2])
    (stride seed : Nat) (init : Runtime.Autograd.Torch.Init.Scheme) :
    (secondConv batch outC inputSize stride seed init).requiresGrad = #[true, true] :=
  rfl

private theorem flags_secondNorm (batch outC : Nat) (inputSize : Tensor Nat [2])
    (stride : Nat) (hOut : (outShape batch outC inputSize stride).wellFormed)
    (momentum : Float) (eps : Rat) :
    (secondNorm batch outC inputSize stride hOut momentum eps).requiresGrad =
      #[true, true, false, false, false] :=
  rfl

/-- Gradient flags in the same order. Convolution weights and biases and
normalization scales and biases are trainable. Running statistics and momentum
are non-trainable buffers. -/
theorem branch_requiresGrad (batch inC outC : Nat) (inputSize : Tensor Nat [2])
    (stride : Nat) (seed₁ seed₂ : Nat) (init₁ init₂ : Runtime.Autograd.Torch.Init.Scheme)
    (momentum₁ momentum₂ : Float) (eps₁ eps₂ : Rat)
    (hMid : (midShape batch outC inputSize stride).wellFormed)
    (hOut : (outShape batch outC inputSize stride).wellFormed) :
    Runtime.Autograd.Model.Layers.Seq.requiresGrad
        (branch batch inC outC inputSize stride seed₁ seed₂ init₁ init₂
          momentum₁ momentum₂ eps₁ eps₂ hMid hOut) =
      #[true, true, true, true, false, false, false,
        true, true, true, true, false, false, false] := by
  apply Array.ext'
  simp only [branch, Runtime.Autograd.Model.Layers.Seq.requiresGrad,
    Runtime.Autograd.Model.Layers.Seq.Internal.requiresGradAux, Array.toList_append,
    flags_relu, flags_firstConv, flags_firstNorm, flags_secondConv, flags_secondNorm]
  all_goals
    first
      | rfl
      | decide

/-- At least one layer in the sequence declares a buffer update.
This is a static declaration only, not a count of such layers.

It does not prove that any backend registers an observer callback.
`Seq.forwardState` registers one only after a successful layer forward, in
`.train` mode, with `updatesBuffersInForward` false and the backend's optional
`Ops.updateBuffers?` present. -/
theorem branch_hasBufferUpdates (batch inC outC : Nat) (inputSize : Tensor Nat [2])
    (stride : Nat) (seed₁ seed₂ : Nat) (init₁ init₂ : Runtime.Autograd.Torch.Init.Scheme)
    (momentum₁ momentum₂ : Float) (eps₁ eps₂ : Rat)
    (hMid : (midShape batch outC inputSize stride).wellFormed)
    (hOut : (outShape batch outC inputSize stride).wellFormed) :
    Runtime.Autograd.Model.Layers.Seq.hasBufferUpdates
        (branch batch inC outC inputSize stride seed₁ seed₂ init₁ init₂
          momentum₁ momentum₂ eps₁ eps₂ hMid hOut) = true :=
  rfl

end ModernShakeConvolution
