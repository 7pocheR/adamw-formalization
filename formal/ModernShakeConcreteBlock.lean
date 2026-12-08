import ModernShakeResidual
import ModernShakeConvolution
import ModernShakeShortcut

/-!
Concrete Shake-Shake residual blocks. They instantiate
`ModernShakeResidual.residual` with:

- the actual convolutional branch, `ModernShakeConvolution.branch`, for both
  branches;
- the actual identity or projection shortcut from `ModernShakeShortcut`.

`residual` already fixes the run order and the association:

- the skip runs first;
- then the two branches, on the same input reference and mode, joined by the
  selected Shake node;
- then `GraphM.add skip shake`.

State references keep `residual`'s order: the skip's block first, then the
first branch's, then the second branch's. Coefficients are selected from the
supplied environment by `choose`.

**Shape alignment.** The shortcut's output type must equal the branches'
output type.

- **Identity block.** `identity_alignment` proves this in general from the
  existing geometry: the second convolution preserves extent
  (`ModernShakeConvolution.outSpatial_eq`), and a 3×3, stride-1, padding-1
  convolution preserves extent (`Spec.convOutSpatial_same`).
- **Projection block.** The alignment is an explicit hypothesis, `hAlign`.

The equality is applied by `alignLayer`, a stateless layer whose forward is
`pure (h ▸ x)`. It appends no graph node.

**Configuration.** Seeds, initialization schemes, momenta and epsilons are
explicit parameters, grouped in `BranchConfig` and `ShortcutConfig`. Nothing
here selects a seeded draw history or an experimental protocol.
-/

namespace ModernShakeConcreteBlock

open Spec TorchLean TorchLean.Tensor
open Runtime.Autograd.TypedGraph

/-! ### Alignment -/

/-- A stateless layer that carries its input reference along a proved shape
equality. Its forward is `pure (h ▸ x)`, so it appends no graph node. -/
def alignLayer {σ τ : Shape} (h : σ = τ) : Runtime.Autograd.Model.Layers.Layer σ τ :=
  { kind := "Align"
    stateShapes := []
    initState := .nil
    forward := fun _ {α} _ _ => fun {m} _ _ => fun x => pure (f := m) (h ▸ x) }

/-- A shortcut followed by the alignment, by library sequential composition. -/
def aligned {σ ρ τ : Shape} (shortcut : Runtime.Autograd.Model.Layers.Seq σ ρ)
    (h : ρ = τ) : Runtime.Autograd.Model.Layers.Seq σ τ :=
  Runtime.Autograd.Model.Layers.Seq.comp shortcut
    (Runtime.Autograd.Model.Layers.Seq.fromLayer (alignLayer h))

/-- A 3×3, stride-1, padding-1 convolution preserves the spatial extent. This
is the library lemma `Spec.convOutSpatial_same` with radius one. -/
theorem midSpatial_unit (inputSize : Tensor Nat [2]) :
    ModernShakeConvolution.midSpatial inputSize 1 = inputSize :=
  Spec.convOutSpatial_same inputSize (Tensor.full [2] 1)

/-- Identity-block alignment: at stride one with equal channels, the branch
output shape is the input shape. -/
theorem identity_alignment (B C : Nat) (inputSize : Tensor Nat [2]) :
    ModernShakeConvolution.inputShape B C inputSize =
      ModernShakeConvolution.outShape B C inputSize 1 := by
  show ((inputSize.to Shape).prependDim C).prependDim B =
    Shape.dim B (Shape.dim C ((ModernShakeConvolution.outSpatial inputSize 1).to Shape))
  rw [ModernShakeConvolution.outSpatial_eq, midSpatial_unit] <;> rfl

/-! ### Explicit configuration -/

/-- Configuration of one convolutional branch. -/
structure BranchConfig where
  seed₁ : Nat
  seed₂ : Nat
  init₁ : Runtime.Autograd.Torch.Init.Scheme
  init₂ : Runtime.Autograd.Torch.Init.Scheme
  momentum₁ : Float
  momentum₂ : Float
  eps₁ : Rat
  eps₂ : Rat

/-- Configuration of the projection shortcut. -/
structure ShortcutConfig where
  seed₁ : Nat
  seed₂ : Nat
  init₁ : Runtime.Autograd.Torch.Init.Scheme
  init₂ : Runtime.Autograd.Torch.Init.Scheme
  momentum : Float
  eps : Rat

/-! ### Components -/

/-- The actual convolutional branch with a supplied configuration. -/
def convBranch (B inC outC : Nat) (inputSize : Tensor Nat [2]) (stride : Nat)
    (cfg : BranchConfig)
    (hMid : (ModernShakeConvolution.midShape B outC inputSize stride).wellFormed)
    (hOut : (ModernShakeConvolution.outShape B outC inputSize stride).wellFormed) :
    Runtime.Autograd.Model.Layers.Seq (ModernShakeConvolution.inputShape B inC inputSize)
      (ModernShakeConvolution.outShape B outC inputSize stride) :=
  ModernShakeConvolution.branch B inC outC inputSize stride cfg.seed₁ cfg.seed₂
    cfg.init₁ cfg.init₂ cfg.momentum₁ cfg.momentum₂ cfg.eps₁ cfg.eps₂ hMid hOut

/-- The identity shortcut, aligned to the branch output shape. -/
def identitySkip (B C : Nat) (inputSize : Tensor Nat [2]) :
    Runtime.Autograd.Model.Layers.Seq (ModernShakeConvolution.inputShape B C inputSize)
      (ModernShakeConvolution.outShape B C inputSize 1) :=
  aligned (ModernShakeShortcut.identity (ModernShakeConvolution.inputShape B C inputSize))
    (identity_alignment B C inputSize)

/-- The projection shortcut, aligned to the branch output shape under
`hAlign`. -/
def projectionSkip (B C halfC H W : Nat) (hH : 0 < H) (hW : 0 < W)
    (inputSize : Tensor Nat [2]) (hSize : inputSize.to Shape = [H, W]) (stride : Nat)
    (cfg : ShortcutConfig)
    (hNorm : (ModernShakeShortcut.projShape B halfC inputSize stride).wellFormed)
    (hAlign : ModernShakeShortcut.projShape B halfC inputSize stride =
      ModernShakeConvolution.outShape B (halfC + halfC) inputSize stride) :
    Runtime.Autograd.Model.Layers.Seq (ModernShakeConvolution.inputShape B C inputSize)
      (ModernShakeConvolution.outShape B (halfC + halfC) inputSize stride) :=
  aligned
    (ModernShakeShortcut.projection B C halfC H W hH hW inputSize hSize stride
      cfg.seed₁ cfg.seed₂ cfg.init₁ cfg.init₂ cfg.momentum cfg.eps hNorm)
    hAlign

/-! ### Blocks -/

/-- Same-shape block: identity shortcut, two `C → C` branches at stride one. -/
def identityBlock {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    (B C : Nat) (inputSize : Tensor Nat [2]) (cfgF cfgG : BranchConfig)
    (hMid : (ModernShakeConvolution.midShape B C inputSize 1).wellFormed)
    (hOut : (ModernShakeConvolution.outShape B C inputSize 1).wellFormed)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α
      (ModernShakeConvolution.outShape B C inputSize 1))
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes (identitySkip B C inputSize) ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes
            (convBranch B C C inputSize 1 cfgF hMid hOut) ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes
            (convBranch B C C inputSize 1 cfgG hMid hOut))))
    (x : GraphM.Var (ModernShakeConvolution.inputShape B C inputSize)) :
    GraphM.MWith α Δ Γ (GraphM.Var (ModernShakeConvolution.outShape B C inputSize 1)) :=
  ModernShakeResidual.residual (Γ := Γ) (identitySkip B C inputSize)
    (convBranch B C C inputSize 1 cfgF hMid hOut)
    (convBranch B C C inputSize 1 cfgG hMid hOut) mode choose ps x

/-- Width-changing block: projection shortcut, two `C → halfC + halfC`
branches at the block stride. -/
def projectionBlock {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    (B C halfC H W : Nat) (hH : 0 < H) (hW : 0 < W)
    (inputSize : Tensor Nat [2]) (hSize : inputSize.to Shape = [H, W]) (stride : Nat)
    (cfgS : ShortcutConfig) (cfgF cfgG : BranchConfig)
    (hNorm : (ModernShakeShortcut.projShape B halfC inputSize stride).wellFormed)
    (hAlign : ModernShakeShortcut.projShape B halfC inputSize stride =
      ModernShakeConvolution.outShape B (halfC + halfC) inputSize stride)
    (hMid : (ModernShakeConvolution.midShape B (halfC + halfC) inputSize stride).wellFormed)
    (hOut : (ModernShakeConvolution.outShape B (halfC + halfC) inputSize stride).wellFormed)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α
      (ModernShakeConvolution.outShape B (halfC + halfC) inputSize stride))
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes
          (projectionSkip B C halfC H W hH hW inputSize hSize stride cfgS hNorm hAlign) ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes
            (convBranch B C (halfC + halfC) inputSize stride cfgF hMid hOut) ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes
            (convBranch B C (halfC + halfC) inputSize stride cfgG hMid hOut))))
    (x : GraphM.Var (ModernShakeConvolution.inputShape B C inputSize)) :
    GraphM.MWith α Δ Γ
      (GraphM.Var (ModernShakeConvolution.outShape B (halfC + halfC) inputSize stride)) :=
  ModernShakeResidual.residual (Γ := Γ)
    (projectionSkip B C halfC H W hH hW inputSize hSize stride cfgS hNorm hAlign)
    (convBranch B C (halfC + halfC) inputSize stride cfgF hMid hOut)
    (convBranch B C (halfC + halfC) inputSize stride cfgG hMid hOut) mode choose ps x

/-! ### State, flags and initial values, in reference order -/

/-- The aligned identity shortcut owns no state. -/
theorem identitySkip_stateShapes (B C : Nat) (inputSize : Tensor Nat [2]) :
    Runtime.Autograd.Model.Layers.Seq.stateShapes (identitySkip B C inputSize) = [] :=
  rfl

/-- The alignment adds no state to the projection shortcut. -/
theorem projectionSkip_stateShapes (B C halfC H W : Nat) (hH : 0 < H) (hW : 0 < W)
    (inputSize : Tensor Nat [2]) (hSize : inputSize.to Shape = [H, W]) (stride : Nat)
    (cfg : ShortcutConfig)
    (hNorm : (ModernShakeShortcut.projShape B halfC inputSize stride).wellFormed)
    (hAlign : ModernShakeShortcut.projShape B halfC inputSize stride =
      ModernShakeConvolution.outShape B (halfC + halfC) inputSize stride) :
    Runtime.Autograd.Model.Layers.Seq.stateShapes
        (projectionSkip B C halfC H W hH hW inputSize hSize stride cfg hNorm hAlign) =
      Runtime.Autograd.Model.Layers.Seq.stateShapes
        (ModernShakeShortcut.projection B C halfC H W hH hW inputSize hSize stride
          cfg.seed₁ cfg.seed₂ cfg.init₁ cfg.init₂ cfg.momentum cfg.eps hNorm) ++ [] :=
  rfl

/-- Gradient flags of a block, in its reference order, from the library's
`Seq.requiresGrad`. -/
def blockRequiresGrad {σ τ : Shape} (skip f g : Runtime.Autograd.Model.Layers.Seq σ τ) :
    Array Bool :=
  Runtime.Autograd.Model.Layers.Seq.requiresGrad skip ++
    (Runtime.Autograd.Model.Layers.Seq.requiresGrad f ++
      Runtime.Autograd.Model.Layers.Seq.requiresGrad g)

/-- Initial values of a block's state, in its reference order, from the
library's `Seq.initState`. These are the library initializers under the
supplied seeds and schemes, not a historical draw. -/
def blockInitState {σ τ : Shape} (skip f g : Runtime.Autograd.Model.Layers.Seq σ τ) :
    TorchLean.TensorPack Float
      (Runtime.Autograd.Model.Layers.Seq.stateShapes skip ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes g)) :=
  TorchLean.TensorPack.append (Runtime.Autograd.Model.Layers.Seq.initState skip)
    (TorchLean.TensorPack.append (Runtime.Autograd.Model.Layers.Seq.initState f)
      (Runtime.Autograd.Model.Layers.Seq.initState g))

/-! ### Exact composition of the identity skip -/

/-- From any state, the aligned identity shortcut's actual `Seq.forwardState`
returns the input reference, transported by `identity_alignment`. The state is
unchanged: no node and no observer. -/
theorem identitySkip_run {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    (B C : Nat) (inputSize : Tensor Nat [2]) (mode : Runtime.Autograd.Model.Layers.Mode)
    (x : GraphM.Var (ModernShakeConvolution.inputShape B C inputSize))
    (state : GraphM.StateWith α Δ Γ) :
    StateT.run (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γ)
        (identitySkip B C inputSize) mode .nil x) state =
      .ok ((identity_alignment B C inputSize) ▸ x, state) := by
  cases mode <;> rfl

end ModernShakeConcreteBlock
