import AdamW.Optimizer
import NN.Runtime.Optim.Optimizers
import NN.Tensor.Coordinate

/-!
Exact-real correspondence for arbitrary TorchLean tensor shapes. The application
functions below call the pinned runtime optimizer operations. They are new
application definitions: they supply a learning-rate-scaled input direction to
`MomentumSGD.update` with runtime learning rate one. This makes its stored buffer
the paper's scaled velocity, including when the paper rate changes between calls.
It is not the ordinary TorchLean momentum configuration with a changing runtime
learning rate. Decay placement remains explicit and no machine arithmetic,
gradient identity, or training-program correspondence is asserted.
-/

noncomputable section

namespace ModernMomentumTensor

open Spec TorchLean TorchLean.Tensor

abbrev Weight (shape : Shape) := Tensor ℝ shape
abbrev RuntimeState (shape : Shape) := Optim.MomentumSGD.State ℝ shape
abbrev RuntimeStep (shape : Shape) := Optim.Step ℝ shape (RuntimeState shape)

/-- Row-major coordinates retain every entry of an arbitrary tensor shape. -/
def toVec {shape : Shape} (x : Weight shape) : AdamW.Vec shape.size :=
  fun i => x (Shape.Coord.unlinearize i)

/-- The inverse coordinate construction uses the pinned tensor representation. -/
def fromVec {shape : Shape} (x : AdamW.Vec shape.size) : Weight shape :=
  TorchLean.Tensor.Internal.Rep.ofFn fun coordinate =>
    x (Shape.Coord.linearize coordinate)

@[simp] theorem toVec_fromVec {shape : Shape} (x : AdamW.Vec shape.size) :
    toVec (fromVec x) = x := by
  funext i
  simp [toVec, fromVec]

@[simp] theorem fromVec_toVec {shape : Shape} (x : Weight shape) :
    fromVec (toVec x) = x := by
  apply TorchLean.Tensor.Internal.Rep.ext
  intro coordinate
  simp [fromVec, toVec]

@[simp] theorem toVec_full {shape : Shape} (a : ℝ) (i : Fin shape.size) :
    toVec (Tensor.full shape a) i = a := by
  simp [toVec, Tensor.full]

@[simp] theorem toVec_add {shape : Shape} (x y : Weight shape)
    (i : Fin shape.size) :
    toVec (addSpec x y) i = toVec x i + toVec y i := by
  simp [toVec, addSpec, map2Spec]

@[simp] theorem toVec_sub {shape : Shape} (x y : Weight shape)
    (i : Fin shape.size) :
    toVec (subSpec x y) i = toVec x i - toVec y i := by
  simp [toVec, subSpec, map2Spec]

@[simp] theorem toVec_scale {shape : Shape} (x : Weight shape)
    (a : ℝ) (i : Fin shape.size) :
    toVec (scaleSpec x a) i = toVec x i * a := by
  simp [toVec, scaleSpec, Tensor.map]

@[simp] theorem toVec_leftMul {shape : Shape} (x : Weight shape)
    (a : ℝ) (i : Fin shape.size) :
    toVec (mulSpec (Tensor.full shape a) x) i = a * toVec x i := by
  simp [toVec, mulSpec, map2Spec, Tensor.full]

/-- The paper state contains the parameter and the complete scaled velocity. -/
def toPaperState {shape : Shape} (state : RuntimeState shape)
    (parameters : Weight shape) : AdamW.MomentumState shape.size :=
  ⟨toVec parameters, toVec state.momentumBuffer⟩

def initialPaperState {shape : Shape} (parameters : Weight shape) :
    AdamW.MomentumState shape.size :=
  ⟨toVec parameters, fun _ => 0⟩

private theorem paperState_ext {n : ℕ} (a b : AdamW.MomentumState n)
    (hParam : a.param = b.param) (hMomentum : a.momentum = b.momentum) :
    a = b := by
  cases a with
  | mk ap am =>
    cases b with
    | mk bp bm =>
      cases hParam
      cases hMomentum
      rfl

/-- The source initializer has unit runtime rate and a zero velocity tensor. -/
theorem init_toPaperState {shape : Shape} (β : ℝ) (parameters : Weight shape) :
    toPaperState (Optim.MomentumSGD.init 1 β parameters) parameters =
      initialPaperState parameters := by
  apply paperState_ext
  · rfl
  · funext i
    simp [toPaperState, initialPaperState, Optim.MomentumSGD.init]

/-- New application function. Coupled regularization is added to the actual
input direction before the pinned momentum update. Scalar factors retain their
written order for carriers whose multiplication is not commutative. -/
def applyPaperSGD {R : Type} [TorchLean.Storage R] [Add R] [Sub R] [Mul R]
    {shape : Shape} (α lam η : R) (state : Optim.MomentumSGD.State R shape)
    (parameters gradients : Tensor R shape) :
    Optim.Step R shape (Optim.MomentumSGD.State R shape) :=
  Optim.MomentumSGD.update state parameters
    (scaleSpec
      (addSpec gradients (mulSpec (Tensor.full shape lam) parameters))
      (η * α))

/-- New application function. The pinned momentum update uses the raw gradient
direction; the separate subtraction applies decay to the old parameter tensor. -/
def applyPaperSGDW {R : Type} [TorchLean.Storage R] [Add R] [Sub R] [Mul R]
    {shape : Shape} (α lam η : R) (state : Optim.MomentumSGD.State R shape)
    (parameters gradients : Tensor R shape) :
    Optim.Step R shape (Optim.MomentumSGD.State R shape) :=
  let core := Optim.MomentumSGD.update state parameters (scaleSpec gradients (η * α))
  { optimizerState := core.optimizerState
    parameters := subSpec core.parameters
      (mulSpec (Tensor.full shape (η * lam)) parameters) }

/-- The literal source buffer equation, independent of paper interpretation. -/
theorem source_buffer {shape : Shape} (state : RuntimeState shape)
    (parameters gradients : Weight shape) (i : Fin shape.size) :
    toVec (Optim.MomentumSGD.update state parameters gradients).optimizerState.momentumBuffer i =
      toVec state.momentumBuffer i * state.momentum + toVec gradients i := by
  change toVec (Optim.updateMomentumBuffer state.momentumBuffer state.momentum gradients) i = _
  simp [Optim.updateMomentumBuffer]

/-- The literal source parameter equation retains right multiplication by the runtime rate. -/
theorem source_parameter {shape : Shape} (state : RuntimeState shape)
    (parameters gradients : Weight shape) (i : Fin shape.size) :
    toVec (Optim.MomentumSGD.update state parameters gradients).parameters i =
      toVec parameters i -
        (toVec state.momentumBuffer i * state.momentum + toVec gradients i) *
          state.learningRate := by
  change toVec (subSpec parameters
    (scaleSpec (Optim.updateMomentumBuffer state.momentumBuffer state.momentum gradients)
      state.learningRate)) i = _
  simp [Optim.updateMomentumBuffer]

/-- Complete paper state for a coupled step, at any paper schedule multiplier.
The runtime coefficient requirements are explicit and are preserved by update. -/
theorem applyPaperSGD_toPaperState {shape : Shape} (α β lam η : ℝ)
    (state : RuntimeState shape) (parameters gradients : Weight shape)
    (hRate : state.learningRate = 1) (hMomentum : state.momentum = β) :
    toPaperState
        (applyPaperSGD α lam η state parameters gradients).optimizerState
        (applyPaperSGD α lam η state parameters gradients).parameters =
      AdamW.paperSGDStep α β lam η (toPaperState state parameters) (toVec gradients) := by
  apply paperState_ext
  · funext i
    simp [toPaperState, applyPaperSGD, Optim.MomentumSGD.update,
      Optim.updateMomentumBuffer, AdamW.paperSGDStep, AdamW.paperMomentumStep,
      hRate, hMomentum] <;> (simp [toVec, Tensor.map] <;> ring)
  · funext i
    simp [toPaperState, applyPaperSGD, Optim.MomentumSGD.update,
      Optim.updateMomentumBuffer, AdamW.paperSGDStep, AdamW.paperMomentumStep,
      hMomentum] <;> (simp [toVec, Tensor.map] <;> ring)

/-- Complete paper state for decoupled decay, with the decay subtraction after
the pinned optimizer's parameter update. -/
theorem applyPaperSGDW_toPaperState {shape : Shape} (α β lam η : ℝ)
    (state : RuntimeState shape) (parameters gradients : Weight shape)
    (hRate : state.learningRate = 1) (hMomentum : state.momentum = β) :
    toPaperState
        (applyPaperSGDW α lam η state parameters gradients).optimizerState
        (applyPaperSGDW α lam η state parameters gradients).parameters =
      AdamW.paperSGDWStep α β lam η (toPaperState state parameters) (toVec gradients) := by
  apply paperState_ext
  · funext i
    simp [toPaperState, applyPaperSGDW, Optim.MomentumSGD.update,
      Optim.updateMomentumBuffer, AdamW.paperSGDWStep, AdamW.paperMomentumStep,
      hRate, hMomentum] <;> (simp [toVec, Tensor.map] <;> ring)
  · funext i
    simp [toPaperState, applyPaperSGDW, Optim.MomentumSGD.update,
      Optim.updateMomentumBuffer, AdamW.paperSGDWStep, AdamW.paperMomentumStep,
      hMomentum] <;> ring

/-- Both runtime coefficients remain fixed, and the next call consumes the
updated buffer. This also records the fields absent from the paper state. -/
theorem applyPaperSGD_coefficients {shape : Shape} (α lam η : ℝ)
    (state : RuntimeState shape) (parameters gradients : Weight shape) :
    (applyPaperSGD α lam η state parameters gradients).optimizerState.learningRate =
        state.learningRate ∧
      (applyPaperSGD α lam η state parameters gradients).optimizerState.momentum =
        state.momentum :=
  ⟨rfl, rfl⟩

theorem applyPaperSGDW_coefficients {shape : Shape} (α lam η : ℝ)
    (state : RuntimeState shape) (parameters gradients : Weight shape) :
    (applyPaperSGDW α lam η state parameters gradients).optimizerState.learningRate =
        state.learningRate ∧
      (applyPaperSGDW α lam η state parameters gradients).optimizerState.momentum =
        state.momentum :=
  ⟨rfl, rfl⟩

/-- Full parameter, velocity, and runtime coefficient correspondence for the
coupled application. The coefficient fields remain available for a next call. -/
theorem applyPaperSGD_fullState {shape : Shape} (α β lam η : ℝ)
    (state : RuntimeState shape) (parameters gradients : Weight shape)
    (hRate : state.learningRate = 1) (hMomentum : state.momentum = β) :
    toPaperState
        (applyPaperSGD α lam η state parameters gradients).optimizerState
        (applyPaperSGD α lam η state parameters gradients).parameters =
        AdamW.paperSGDStep α β lam η (toPaperState state parameters) (toVec gradients) ∧
      (applyPaperSGD α lam η state parameters gradients).optimizerState.learningRate = 1 ∧
      (applyPaperSGD α lam η state parameters gradients).optimizerState.momentum = β := by
  exact ⟨applyPaperSGD_toPaperState α β lam η state parameters gradients hRate hMomentum,
    (applyPaperSGD_coefficients α lam η state parameters gradients).1.trans hRate,
    (applyPaperSGD_coefficients α lam η state parameters gradients).2.trans hMomentum⟩

/-- Full parameter, velocity, and runtime coefficient correspondence for the
decoupled application. -/
theorem applyPaperSGDW_fullState {shape : Shape} (α β lam η : ℝ)
    (state : RuntimeState shape) (parameters gradients : Weight shape)
    (hRate : state.learningRate = 1) (hMomentum : state.momentum = β) :
    toPaperState
        (applyPaperSGDW α lam η state parameters gradients).optimizerState
        (applyPaperSGDW α lam η state parameters gradients).parameters =
        AdamW.paperSGDWStep α β lam η (toPaperState state parameters) (toVec gradients) ∧
      (applyPaperSGDW α lam η state parameters gradients).optimizerState.learningRate = 1 ∧
      (applyPaperSGDW α lam η state parameters gradients).optimizerState.momentum = β := by
  exact ⟨applyPaperSGDW_toPaperState α β lam η state parameters gradients hRate hMomentum,
    (applyPaperSGDW_coefficients α lam η state parameters gradients).1.trans hRate,
    (applyPaperSGDW_coefficients α lam η state parameters gradients).2.trans hMomentum⟩

/-- Two coupled calls retain the complete state under two possibly different
paper multipliers. The second gradient is an arbitrary supplied tensor; this
theorem does not establish its relation to the updated parameter. -/
theorem twoPaperSGDSteps {shape : Shape} (α β lam η₁ η₂ : ℝ)
    (state : RuntimeState shape) (parameters g₁ g₂ : Weight shape)
    (hRate : state.learningRate = 1) (hMomentum : state.momentum = β) :
    let first := applyPaperSGD α lam η₁ state parameters g₁
    let second := applyPaperSGD α lam η₂ first.optimizerState first.parameters g₂
    toPaperState second.optimizerState second.parameters =
      AdamW.paperSGDStep α β lam η₂
        (AdamW.paperSGDStep α β lam η₁ (toPaperState state parameters) (toVec g₁))
        (toVec g₂) := by
  dsimp only
  have hFirst := applyPaperSGD_toPaperState α β lam η₁ state parameters g₁
    hRate hMomentum
  have hFields := applyPaperSGD_coefficients α lam η₁ state parameters g₁
  have hSecond := applyPaperSGD_toPaperState α β lam η₂
    (applyPaperSGD α lam η₁ state parameters g₁).optimizerState
    (applyPaperSGD α lam η₁ state parameters g₁).parameters g₂
    (hFields.1.trans hRate) (hFields.2.trans hMomentum)
  simpa only [hFirst] using hSecond

/-- The same schedule statement for decoupled decay and its persistent buffer. -/
theorem twoPaperSGDWSteps {shape : Shape} (α β lam η₁ η₂ : ℝ)
    (state : RuntimeState shape) (parameters g₁ g₂ : Weight shape)
    (hRate : state.learningRate = 1) (hMomentum : state.momentum = β) :
    let first := applyPaperSGDW α lam η₁ state parameters g₁
    let second := applyPaperSGDW α lam η₂ first.optimizerState first.parameters g₂
    toPaperState second.optimizerState second.parameters =
      AdamW.paperSGDWStep α β lam η₂
        (AdamW.paperSGDWStep α β lam η₁ (toPaperState state parameters) (toVec g₁))
        (toVec g₂) := by
  dsimp only
  have hFirst := applyPaperSGDW_toPaperState α β lam η₁ state parameters g₁
    hRate hMomentum
  have hFields := applyPaperSGDW_coefficients α lam η₁ state parameters g₁
  have hSecond := applyPaperSGDW_toPaperState α β lam η₂
    (applyPaperSGDW α lam η₁ state parameters g₁).optimizerState
    (applyPaperSGDW α lam η₁ state parameters g₁).parameters g₂
    (hFields.1.trans hRate) (hFields.2.trans hMomentum)
  simpa only [hFirst] using hSecond

/-- The nonmomentum application uses the pinned `SGD.update` operation. -/
def applyPaperSGDNoMomentum {R : Type} [TorchLean.Storage R] [Add R] [Sub R] [Mul R]
    {shape : Shape} (α lam η : R) (parameters gradients : Tensor R shape) :
    Optim.Step R shape (Optim.SGD.State R shape) :=
  Optim.SGD.update (Optim.SGD.init (η * α) parameters) parameters
    (addSpec gradients (mulSpec (Tensor.full shape lam) parameters))

/-- The nonmomentum decoupled application also uses `SGD.update`, then subtracts
decay from the old parameter tensor. -/
def applyPaperSGDWNoMomentum {R : Type} [TorchLean.Storage R] [Add R] [Sub R] [Mul R]
    {shape : Shape} (α lam η : R) (parameters gradients : Tensor R shape) :
    Optim.Step R shape (Optim.SGD.State R shape) :=
  let core := Optim.SGD.update (Optim.SGD.init (η * α) parameters)
    parameters gradients
  { optimizerState := core.optimizerState
    parameters := subSpec core.parameters
      (mulSpec (Tensor.full shape (η * lam)) parameters) }

/-- Exact-real nonmomentum parameter connection; the paper velocity is
initialized to zero. -/
theorem applyPaperSGDNoMomentum_parameter {shape : Shape} (α lam η : ℝ)
    (parameters gradients : Weight shape) :
    toVec (applyPaperSGDNoMomentum α lam η parameters gradients).parameters =
      (AdamW.paperSGDStep α 0 lam η (initialPaperState parameters)
        (toVec gradients)).param := by
  funext i
  simp [applyPaperSGDNoMomentum, Optim.SGD.update, Optim.SGD.init,
    initialPaperState, AdamW.paperSGDStep, AdamW.paperMomentumStep] <;>
    (simp [toVec, Tensor.map] <;> ring)

theorem applyPaperSGDWNoMomentum_parameter {shape : Shape} (α lam η : ℝ)
    (parameters gradients : Weight shape) :
    toVec (applyPaperSGDWNoMomentum α lam η parameters gradients).parameters =
      (AdamW.paperSGDWStep α 0 lam η (initialPaperState parameters)
        (toVec gradients)).param := by
  funext i
  simp [applyPaperSGDWNoMomentum, Optim.SGD.update, Optim.SGD.init,
    initialPaperState, AdamW.paperSGDWStep, AdamW.paperMomentumStep] <;>
    (simp [toVec, Tensor.map] <;> ring)

end ModernMomentumTensor
