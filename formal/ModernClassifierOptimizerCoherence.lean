import ModernClassifierOptimizer

/-!
# Shared optimizer conditions across trainable tensors

The paper's methods update one parameter vector with one configuration and, for the Adam
variants, one step counter. `ModernClassifierOptimizer` relates each trainable position
separately to a paper step. Those per-position statements permit unrelated coefficients and
counters at different positions. This module states the shared conditions and composes the
per-position statements into one paper step on the vector of all trainable scalar coordinates.

Contents.

* Shared conditions at one state (`AdamSlot`, `AdamWSlot`, `MomentumSlot`) and over a state list
  (`AdamCoherent`, `AdamWCoherent`, `MomentumCoherent`). Every trainable position carries the
  paper configuration; frozen positions are unconstrained.
* Stored-field preservation by each successful application, generic in the scalar type
  (`applyAdam_stored`, `applyAdamW_stored`, `applySGD_stored`, `applySGDW_stored`). At exact
  reals the conditions hold after the step (`applyAdam_next` and the others): Adam counters
  advance from `t` to `t + 1`, and the stored coefficients are retained. The cached Adam powers at
  every trainable position are the paper powers at `t + 1` (`applyAdam_powers`,
  `applyAdamW_powers`, from the existing `fullState` statements).
* Stored rates versus a new multiplier. The stored Adam learning rate keeps the multiplier `eta`
  of the completed step (`applyAdam_rate_retained`, `applyAdamW_rate_retained`). A step at a
  different multiplier first requires a separate write of the stored rate, which this module does
  not perform. The momentum adapters receive their multiplier as an argument, and their stored
  rate stays one.
* Trainable coordinates (`TrainableCoord`): a trainable position together with a row-major entry
  of its shape. Every vector statement holds for an arbitrary equivalence `e` with `Fin n`;
  `trainableIndex` is one fixed equivalence. Frozen positions contribute no coordinates. Empty
  trainable sets and zero-size shapes are not excluded.
* One paper step on the trainable vector (`applyAdam_paperVector`, `applyAdamW_paperVector`,
  `applySGD_paperVector`, `applySGDW_paperVector`). Parameters, directions, moments and momentum
  buffers are projected by the same indexing `assemble e` and the existing row-major projection
  `ModernAdamTensor.toVec`. The composition uses the per-position statements
  `applyAdam_trainable_toPaper` and the others, together with the reindexing property of the
  paper steps (`adamStep_restrict`, `paperMomentumStep_restrict`): the paper steps act
  coordinatewise apart from the single Adam counter.

All vector statements are at exact reals. They do not assert that binary32 execution follows the
real recurrence. No initialization, paper setting, schedule, batch, observer or training loop is
constructed here; separate stages establish the conditions at entry.
-/

noncomputable section

namespace ModernClassifierOptimizerCoherence

open Spec TorchLean
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierOptimizer

/-! ### Shared conditions at one state -/

/-- Coupled Adam at one trainable state: stored rate `eta * alpha`, the paper's `beta1`, `beta2`
and `epsilon`, and counter `t`. -/
structure AdamSlot (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) {s : Shape}
    (state : ModernAdamTensor.AdamState s) : Prop where
  rate : state.learningRate = eta * c.learningRate
  beta1 : state.beta1 = c.beta1
  beta2 : state.beta2 = c.beta2
  epsilon : state.epsilon = c.epsilon
  counter : state.stepCount = t

/-- AdamW at one trainable state: the coupled-Adam conditions and `lr * wd = eta * lambda`. -/
structure AdamWSlot (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) {s : Shape}
    (state : ModernAdamTensor.AdamWState s) : Prop where
  rate : state.learningRate = eta * c.learningRate
  decay : state.learningRate * state.weightDecay = eta * c.regularization
  beta1 : state.beta1 = c.beta1
  beta2 : state.beta2 = c.beta2
  epsilon : state.epsilon = c.epsilon
  counter : state.stepCount = t

/-- A momentum adapter at one trainable state: runtime rate one and momentum `β`. -/
structure MomentumSlot (β : ℝ) {s : Shape} (state : ModernMomentumTensor.RuntimeState s) :
    Prop where
  rate : state.learningRate = 1
  momentum : state.momentum = β

/-! ### Shared conditions over a state list -/

/-- Every trainable position of a coupled-Adam state list satisfies `AdamSlot c eta t`. -/
def AdamCoherent (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) (flags : Array Bool)
    {ss : List Shape} (states : StateList (AdamFamily ℝ) ℝ ss) : Prop :=
  ∀ (i : Nat) (hi : i < ss.length), flags[i]? = some true →
    AdamSlot c eta t (stateAt states ⟨i, hi⟩)

/-- Every trainable position of an AdamW state list satisfies `AdamWSlot c eta t`. -/
def AdamWCoherent (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) (flags : Array Bool)
    {ss : List Shape} (states : StateList (AdamWFamily ℝ) ℝ ss) : Prop :=
  ∀ (i : Nat) (hi : i < ss.length), flags[i]? = some true →
    AdamWSlot c eta t (stateAt states ⟨i, hi⟩)

/-- Every trainable position of a momentum state list satisfies `MomentumSlot β`. -/
def MomentumCoherent (β : ℝ) (flags : Array Bool) {ss : List Shape}
    (states : StateList Optim.MomentumSGD.State ℝ ss) : Prop :=
  ∀ (i : Nat) (hi : i < ss.length), flags[i]? = some true →
    MomentumSlot β (stateAt states ⟨i, hi⟩)

/-! ### Stored fields after a successful application, in any scalar type -/

/-- Coupled Adam keeps the stored rate, both decay rates and `epsilon` at every trainable
position, and advances its counter by one. -/
theorem applyAdam_stored {R : Type} [TorchLean.Storage R] [Context R]
    [DecidableRel ((· > ·) : R → R → Prop)] (lam : R) (flags : Array Bool) {ss : List Shape}
    (tensors directions : TorchLean.TensorPack R ss) (states : StateList (AdamFamily R) R ss)
    (output : OptimizerOutput (AdamFamily R) R ss)
    (applied : applyAdam lam flags tensors directions states = .ok output)
    (i : Nat) (hi : i < ss.length) (trainable : flags[i]? = some true) :
    (stateAt output.optimizerStates ⟨i, hi⟩).learningRate =
        (stateAt states ⟨i, hi⟩).learningRate ∧
      (stateAt output.optimizerStates ⟨i, hi⟩).beta1 = (stateAt states ⟨i, hi⟩).beta1 ∧
      (stateAt output.optimizerStates ⟨i, hi⟩).beta2 = (stateAt states ⟨i, hi⟩).beta2 ∧
      (stateAt output.optimizerStates ⟨i, hi⟩).epsilon = (stateAt states ⟨i, hi⟩).epsilon ∧
      (stateAt output.optimizerStates ⟨i, hi⟩).stepCount =
        (stateAt states ⟨i, hi⟩).stepCount + 1 := by
  obtain ⟨_, hstate⟩ := applyTrainable_trainable (State := AdamFamily R)
    (ModernClassifierOptimizer.adamCoupledStep lam) flags tensors directions states output
    applied i hi trainable
  rw [hstate]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- AdamW keeps the stored rate, decay coefficient, both decay rates and `epsilon` at every
trainable position, and advances its counter by one. -/
theorem applyAdamW_stored {R : Type} [TorchLean.Storage R] [Context R]
    [DecidableRel ((· > ·) : R → R → Prop)] (flags : Array Bool) {ss : List Shape}
    (tensors directions : TorchLean.TensorPack R ss) (states : StateList (AdamWFamily R) R ss)
    (output : OptimizerOutput (AdamWFamily R) R ss)
    (applied : applyAdamW flags tensors directions states = .ok output)
    (i : Nat) (hi : i < ss.length) (trainable : flags[i]? = some true) :
    (stateAt output.optimizerStates ⟨i, hi⟩).learningRate =
        (stateAt states ⟨i, hi⟩).learningRate ∧
      (stateAt output.optimizerStates ⟨i, hi⟩).weightDecay =
        (stateAt states ⟨i, hi⟩).weightDecay ∧
      (stateAt output.optimizerStates ⟨i, hi⟩).beta1 = (stateAt states ⟨i, hi⟩).beta1 ∧
      (stateAt output.optimizerStates ⟨i, hi⟩).beta2 = (stateAt states ⟨i, hi⟩).beta2 ∧
      (stateAt output.optimizerStates ⟨i, hi⟩).epsilon = (stateAt states ⟨i, hi⟩).epsilon ∧
      (stateAt output.optimizerStates ⟨i, hi⟩).stepCount =
        (stateAt states ⟨i, hi⟩).stepCount + 1 := by
  obtain ⟨_, hstate⟩ := applyTrainable_trainable (State := AdamWFamily R)
    ModernClassifierOptimizer.adamWStep flags tensors directions states output applied i hi
    trainable
  rw [hstate]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Coupled SGD keeps the stored rate and momentum at every trainable position. -/
theorem applySGD_stored {R : Type} [TorchLean.Storage R] [Context R] (α lam η : R)
    (flags : Array Bool) {ss : List Shape} (tensors directions : TorchLean.TensorPack R ss)
    (states : StateList Optim.MomentumSGD.State R ss)
    (output : OptimizerOutput Optim.MomentumSGD.State R ss)
    (applied : applySGD α lam η flags tensors directions states = .ok output)
    (i : Nat) (hi : i < ss.length) (trainable : flags[i]? = some true) :
    (stateAt output.optimizerStates ⟨i, hi⟩).learningRate =
        (stateAt states ⟨i, hi⟩).learningRate ∧
      (stateAt output.optimizerStates ⟨i, hi⟩).momentum = (stateAt states ⟨i, hi⟩).momentum := by
  obtain ⟨_, hstate⟩ := applyTrainable_trainable (State := Optim.MomentumSGD.State)
    (ModernClassifierOptimizer.sgdStep α lam η) flags tensors directions states output applied
    i hi trainable
  rw [hstate]
  exact ⟨rfl, rfl⟩

/-- Decoupled SGDW keeps the stored rate and momentum at every trainable position. -/
theorem applySGDW_stored {R : Type} [TorchLean.Storage R] [Context R] (α lam η : R)
    (flags : Array Bool) {ss : List Shape} (tensors directions : TorchLean.TensorPack R ss)
    (states : StateList Optim.MomentumSGD.State R ss)
    (output : OptimizerOutput Optim.MomentumSGD.State R ss)
    (applied : applySGDW α lam η flags tensors directions states = .ok output)
    (i : Nat) (hi : i < ss.length) (trainable : flags[i]? = some true) :
    (stateAt output.optimizerStates ⟨i, hi⟩).learningRate =
        (stateAt states ⟨i, hi⟩).learningRate ∧
      (stateAt output.optimizerStates ⟨i, hi⟩).momentum = (stateAt states ⟨i, hi⟩).momentum := by
  obtain ⟨_, hstate⟩ := applyTrainable_trainable (State := Optim.MomentumSGD.State)
    (ModernClassifierOptimizer.sgdwStep α lam η) flags tensors directions states output applied
    i hi trainable
  rw [hstate]
  exact ⟨rfl, rfl⟩

/-! ### The shared conditions after a successful application, at exact reals -/

/-- Coupled Adam: the output satisfies the conditions with the same configuration and
multiplier at counter `t + 1`. -/
theorem applyAdam_next {ss : List Shape} (lam : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamFamily ℝ) ℝ ss)
    (applied : applyAdam lam flags tensors directions states = .ok output)
    (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) (coherent : AdamCoherent c eta t flags states) :
    AdamCoherent c eta (t + 1) flags output.optimizerStates := by
  intro i hi trainable
  obtain ⟨hrate, hbeta1, hbeta2, hepsilon, hcounter⟩ :=
    applyAdam_stored lam flags tensors directions states output applied i hi trainable
  have hs := coherent i hi trainable
  exact ⟨hrate.trans hs.rate, hbeta1.trans hs.beta1, hbeta2.trans hs.beta2,
    hepsilon.trans hs.epsilon, hcounter.trans (congrArg (fun k : ℕ => k + 1) hs.counter)⟩

/-- AdamW: the output satisfies the conditions with the same configuration and multiplier at
counter `t + 1`. -/
theorem applyAdamW_next {ss : List Shape} (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamWFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamWFamily ℝ) ℝ ss)
    (applied : applyAdamW flags tensors directions states = .ok output)
    (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) (coherent : AdamWCoherent c eta t flags states) :
    AdamWCoherent c eta (t + 1) flags output.optimizerStates := by
  intro i hi trainable
  obtain ⟨hrate, hdecay, hbeta1, hbeta2, hepsilon, hcounter⟩ :=
    applyAdamW_stored flags tensors directions states output applied i hi trainable
  have hs := coherent i hi trainable
  have hproduct : (stateAt output.optimizerStates ⟨i, hi⟩).learningRate *
      (stateAt output.optimizerStates ⟨i, hi⟩).weightDecay = eta * c.regularization := by
    rw [hrate, hdecay]
    exact hs.decay
  exact ⟨hrate.trans hs.rate, hproduct, hbeta1.trans hs.beta1, hbeta2.trans hs.beta2,
    hepsilon.trans hs.epsilon, hcounter.trans (congrArg (fun k : ℕ => k + 1) hs.counter)⟩

/-- Coupled SGD: the output satisfies the momentum conditions, for every multiplier `η` of the
call. -/
theorem applySGD_next {ss : List Shape} (α β lam η : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss)
    (states : StateList Optim.MomentumSGD.State ℝ ss)
    (output : OptimizerOutput Optim.MomentumSGD.State ℝ ss)
    (applied : applySGD α lam η flags tensors directions states = .ok output)
    (coherent : MomentumCoherent β flags states) :
    MomentumCoherent β flags output.optimizerStates := by
  intro i hi trainable
  obtain ⟨hrate, hmomentum⟩ :=
    applySGD_stored α lam η flags tensors directions states output applied i hi trainable
  have hs := coherent i hi trainable
  exact ⟨hrate.trans hs.rate, hmomentum.trans hs.momentum⟩

/-- Decoupled SGDW: the output satisfies the momentum conditions, for every multiplier `η` of the
call. -/
theorem applySGDW_next {ss : List Shape} (α β lam η : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss)
    (states : StateList Optim.MomentumSGD.State ℝ ss)
    (output : OptimizerOutput Optim.MomentumSGD.State ℝ ss)
    (applied : applySGDW α lam η flags tensors directions states = .ok output)
    (coherent : MomentumCoherent β flags states) :
    MomentumCoherent β flags output.optimizerStates := by
  intro i hi trainable
  obtain ⟨hrate, hmomentum⟩ :=
    applySGDW_stored α lam η flags tensors directions states output applied i hi trainable
  have hs := coherent i hi trainable
  exact ⟨hrate.trans hs.rate, hmomentum.trans hs.momentum⟩

/-- Coupled Adam: at every trainable position the cached powers after the step are the paper's
bias-correction powers at the common counter `t + 1`. From `ModernAdamTensor.adamL2_fullState`. -/
theorem applyAdam_powers {ss : List Shape} (lam : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamFamily ℝ) ℝ ss)
    (applied : applyAdam lam flags tensors directions states = .ok output)
    (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) (coherent : AdamCoherent c eta t flags states)
    (hlam : lam = c.regularization)
    (i : Nat) (hi : i < ss.length) (trainable : flags[i]? = some true) :
    (stateAt output.optimizerStates ⟨i, hi⟩).powers.first = c.beta1 ^ (t + 1) ∧
      (stateAt output.optimizerStates ⟨i, hi⟩).powers.second = c.beta2 ^ (t + 1) := by
  have hs := coherent i hi trainable
  obtain ⟨_, hstate⟩ := applyTrainable_trainable (State := AdamFamily ℝ)
    (ModernClassifierOptimizer.adamCoupledStep lam) flags tensors directions states output
    applied i hi trainable
  obtain ⟨_, _, _, _, _, hfirst, hsecond, _⟩ :=
    ModernAdamTensor.adamL2_fullState c eta lam (stateAt states ⟨i, hi⟩) (tensors.get ⟨i, hi⟩)
      (directions.get ⟨i, hi⟩) hs.beta1 hs.beta2 hs.epsilon hs.rate hlam
  rw [hstate, ← hs.counter]
  exact ⟨hfirst, hsecond⟩

/-- AdamW: at every trainable position the cached powers after the step are the paper's
bias-correction powers at the common counter `t + 1`. From `ModernAdamTensor.adamW_fullState`. -/
theorem applyAdamW_powers {ss : List Shape} (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamWFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamWFamily ℝ) ℝ ss)
    (applied : applyAdamW flags tensors directions states = .ok output)
    (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) (coherent : AdamWCoherent c eta t flags states)
    (i : Nat) (hi : i < ss.length) (trainable : flags[i]? = some true) :
    (stateAt output.optimizerStates ⟨i, hi⟩).powers.first = c.beta1 ^ (t + 1) ∧
      (stateAt output.optimizerStates ⟨i, hi⟩).powers.second = c.beta2 ^ (t + 1) := by
  have hs := coherent i hi trainable
  obtain ⟨_, hstate⟩ := applyTrainable_trainable (State := AdamWFamily ℝ)
    ModernClassifierOptimizer.adamWStep flags tensors directions states output applied i hi
    trainable
  obtain ⟨_, _, _, _, _, hfirst, hsecond, _⟩ :=
    ModernAdamTensor.adamW_fullState c eta (stateAt states ⟨i, hi⟩) (tensors.get ⟨i, hi⟩)
      (directions.get ⟨i, hi⟩) hs.beta1 hs.beta2 hs.epsilon hs.rate hs.decay
  rw [hstate, ← hs.counter]
  exact ⟨hfirst, hsecond⟩

/-! ### Stored rates are retained, not rescheduled -/

/-- Coupled Adam: if some position is trainable, the output satisfies the conditions at a
multiplier `eta'` only when `eta' * alpha = eta * alpha`. A different schedule multiplier needs a
separate write of the stored rates before the next call. -/
theorem applyAdam_rate_retained {ss : List Shape} (lam : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamFamily ℝ) ℝ ss)
    (applied : applyAdam lam flags tensors directions states = .ok output)
    (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) (coherent : AdamCoherent c eta t flags states)
    (i : Nat) (hi : i < ss.length) (trainable : flags[i]? = some true)
    (eta' : ℝ) (t' : ℕ) (next : AdamCoherent c eta' t' flags output.optimizerStates) :
    eta' * c.learningRate = eta * c.learningRate :=
  (next i hi trainable).rate.symm.trans
    ((applyAdam_stored lam flags tensors directions states output applied i hi trainable).1.trans
      (coherent i hi trainable).rate)

/-- AdamW: if some position is trainable, the output satisfies the conditions at a multiplier
`eta'` only when `eta' * alpha = eta * alpha`. A different schedule multiplier needs a separate
write of the stored rates before the next call. -/
theorem applyAdamW_rate_retained {ss : List Shape} (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamWFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamWFamily ℝ) ℝ ss)
    (applied : applyAdamW flags tensors directions states = .ok output)
    (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) (coherent : AdamWCoherent c eta t flags states)
    (i : Nat) (hi : i < ss.length) (trainable : flags[i]? = some true)
    (eta' : ℝ) (t' : ℕ) (next : AdamWCoherent c eta' t' flags output.optimizerStates) :
    eta' * c.learningRate = eta * c.learningRate :=
  (next i hi trainable).rate.symm.trans
    ((applyAdamW_stored flags tensors directions states output applied i hi trainable).1.trans
      (coherent i hi trainable).rate)

/-! ### Trainable scalar coordinates -/

/-- A trainable scalar coordinate: a position whose flag is `true`, and a row-major entry of that
position's shape. Frozen positions and zero-size shapes contribute no coordinates; with no
trainable position this type is empty. -/
abbrev TrainableCoord (flags : Array Bool) (ss : List Shape) : Type :=
  Σ position : {i : Fin ss.length // flags[i.val]? = some true},
    Fin (Shape.size (ss.get position.val))

/-- The number of trainable scalar coordinates. -/
def trainableCount (flags : Array Bool) (ss : List Shape) : ℕ :=
  Fintype.card (TrainableCoord flags ss)

/-- One fixed equivalence of the trainable coordinates with `Fin (trainableCount flags ss)`.
The vector statements below hold for every equivalence, in particular for this one. -/
def trainableIndex (flags : Array Bool) (ss : List Shape) :
    TrainableCoord flags ss ≃ Fin (trainableCount flags ss) :=
  Fintype.equivFin (TrainableCoord flags ss)

/-- The paper index of entry `j` of trainable position `i`. -/
def blockEmbed {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) (i : Fin ss.length) (h : flags[i.val]? = some true)
    (j : Fin (Shape.size (ss.get i))) : Fin n :=
  e ⟨⟨i, h⟩, j⟩

/-- The paper vector whose coordinate `e x` is entry `x.2` of the block of trainable position
`x.1`. Blocks of frozen positions are not read. -/
def assemble {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n)
    (block : (i : Fin ss.length) → AdamW.Vec (Shape.size (ss.get i))) : AdamW.Vec n :=
  fun k => block (e.symm k).1.1 (e.symm k).2

theorem assemble_blockEmbed {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n)
    (block : (i : Fin ss.length) → AdamW.Vec (Shape.size (ss.get i)))
    (i : Fin ss.length) (h : flags[i.val]? = some true) (j : Fin (Shape.size (ss.get i))) :
    assemble e block (blockEmbed e i h j) = block i j :=
  congrArg (fun y : TrainableCoord flags ss => block y.1.1 y.2)
    (e.symm_apply_apply ⟨⟨i, h⟩, j⟩)

/-- Two paper vectors agree when they agree at every trainable entry of every trainable
position. -/
theorem vec_eq_of_blocks {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) {x y : AdamW.Vec n}
    (blocks : ∀ (i : Fin ss.length) (h : flags[i.val]? = some true)
      (j : Fin (Shape.size (ss.get i))), x (blockEmbed e i h j) = y (blockEmbed e i h j)) :
    x = y := by
  funext k
  obtain ⟨⟨⟨i, h⟩, j⟩, rfl⟩ : ∃ z : TrainableCoord flags ss, e z = k :=
    ⟨e.symm k, e.apply_symm_apply k⟩
  exact blocks i h j

/-! ### Reindexing of the paper steps -/

private theorem adamState_ext {n : ℕ} (a b : AdamW.AdamState n)
    (ht : a.step = b.step) (hp : a.param = b.param)
    (hm : a.firstMoment = b.firstMoment) (hv : a.secondMoment = b.secondMoment) :
    a = b := by
  cases a
  cases b
  simp_all

private theorem momentumState_ext {n : ℕ} (a b : AdamW.MomentumState n)
    (hParam : a.param = b.param) (hMomentum : a.momentum = b.momentum) :
    a = b := by
  cases a with
  | mk ap am =>
    cases b with
    | mk bp bm =>
      cases hParam
      cases hMomentum
      rfl

/-- The paper Adam state at the coordinates `σ`, with the same counter. -/
def restrictAdam {n m : ℕ} (σ : Fin m → Fin n) (s : AdamW.AdamState n) : AdamW.AdamState m :=
  ⟨s.step, fun j => s.param (σ j), fun j => s.firstMoment (σ j), fun j => s.secondMoment (σ j)⟩

/-- The paper momentum state at the coordinates `σ`. -/
def restrictMomentum {n m : ℕ} (σ : Fin m → Fin n) (s : AdamW.MomentumState n) :
    AdamW.MomentumState m :=
  ⟨fun j => s.param (σ j), fun j => s.momentum (σ j)⟩

/-- The paper Adam step acts coordinatewise apart from its single counter: reading coordinates
`σ` commutes with the step. Definitional, by the two values of `decoupled`. -/
theorem adamStep_restrict {n m : ℕ} (c : AdamW.AdamConfig) (eta : ℝ) (decoupled : Bool)
    (σ : Fin m → Fin n) (s : AdamW.AdamState n) (g : AdamW.Vec n) :
    AdamW.adamStep c eta decoupled (restrictAdam σ s) (fun j => g (σ j)) =
      restrictAdam σ (AdamW.adamStep c eta decoupled s g) := by
  cases decoupled <;> rfl

/-- The paper momentum step acts coordinatewise. Definitional, by the two values of
`decoupled`. -/
theorem paperMomentumStep_restrict {n m : ℕ} (α β lam η : ℝ) (decoupled : Bool)
    (σ : Fin m → Fin n) (s : AdamW.MomentumState n) (g : AdamW.Vec n) :
    AdamW.paperMomentumStep α β lam η decoupled (restrictMomentum σ s) (fun j => g (σ j)) =
      restrictMomentum σ (AdamW.paperMomentumStep α β lam η decoupled s g) := by
  cases decoupled <;> rfl

/-! ### Assembling per-position paper states -/

/-- The paper Adam state on the trainable coordinates from per-position paper states, with the
single counter `t`. The per-position counters are not read. -/
def assembleAdam {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) (t : ℕ)
    (block : (i : Fin ss.length) → AdamW.AdamState (Shape.size (ss.get i))) :
    AdamW.AdamState n :=
  ⟨t, assemble e (fun i => (block i).param), assemble e (fun i => (block i).firstMoment),
    assemble e (fun i => (block i).secondMoment)⟩

/-- The paper momentum state on the trainable coordinates from per-position paper states. -/
def assembleMomentum {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n)
    (block : (i : Fin ss.length) → AdamW.MomentumState (Shape.size (ss.get i))) :
    AdamW.MomentumState n :=
  ⟨assemble e (fun i => (block i).param), assemble e (fun i => (block i).momentum)⟩

theorem restrict_assembleAdam {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) (t : ℕ)
    (block : (i : Fin ss.length) → AdamW.AdamState (Shape.size (ss.get i)))
    (i : Fin ss.length) (h : flags[i.val]? = some true) (counter : (block i).step = t) :
    restrictAdam (blockEmbed e i h) (assembleAdam e t block) = block i := by
  apply adamState_ext
  · exact counter.symm
  · funext j
    exact assemble_blockEmbed e (fun i => (block i).param) i h j
  · funext j
    exact assemble_blockEmbed e (fun i => (block i).firstMoment) i h j
  · funext j
    exact assemble_blockEmbed e (fun i => (block i).secondMoment) i h j

theorem restrict_assembleMomentum {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n)
    (block : (i : Fin ss.length) → AdamW.MomentumState (Shape.size (ss.get i)))
    (i : Fin ss.length) (h : flags[i.val]? = some true) :
    restrictMomentum (blockEmbed e i h) (assembleMomentum e block) = block i := by
  apply momentumState_ext
  · funext j
    exact assemble_blockEmbed e (fun i => (block i).param) i h j
  · funext j
    exact assemble_blockEmbed e (fun i => (block i).momentum) i h j

/-- Composition. If every trainable block has counter `t` and takes one paper Adam step with the
same configuration, multiplier and decay form, then the assembled trainable vector takes one paper
Adam step from counter `t`. -/
theorem adamStep_assemble {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (c : AdamW.AdamConfig) (eta : ℝ) (decoupled : Bool)
    (e : TrainableCoord flags ss ≃ Fin n) (t : ℕ)
    (before after : (i : Fin ss.length) → AdamW.AdamState (Shape.size (ss.get i)))
    (direction : (i : Fin ss.length) → AdamW.Vec (Shape.size (ss.get i)))
    (counter : ∀ i : Fin ss.length, flags[i.val]? = some true → (before i).step = t)
    (blockStep : ∀ i : Fin ss.length, flags[i.val]? = some true →
      after i = AdamW.adamStep c eta decoupled (before i) (direction i)) :
    assembleAdam e (t + 1) after =
      AdamW.adamStep c eta decoupled (assembleAdam e t before) (assemble e direction) := by
  have restricted : ∀ (i : Fin ss.length) (h : flags[i.val]? = some true),
      restrictAdam (blockEmbed e i h)
          (AdamW.adamStep c eta decoupled (assembleAdam e t before) (assemble e direction)) =
        after i := by
    intro i h
    calc restrictAdam (blockEmbed e i h)
          (AdamW.adamStep c eta decoupled (assembleAdam e t before) (assemble e direction))
        = AdamW.adamStep c eta decoupled
            (restrictAdam (blockEmbed e i h) (assembleAdam e t before))
            (fun j => assemble e direction (blockEmbed e i h j)) :=
          (adamStep_restrict c eta decoupled (blockEmbed e i h) _ _).symm
      _ = AdamW.adamStep c eta decoupled (before i) (direction i) := by
          rw [restrict_assembleAdam e t before i h (counter i h)]
          exact congrArg (AdamW.adamStep c eta decoupled (before i))
            (funext fun j => assemble_blockEmbed e direction i h j)
      _ = after i := (blockStep i h).symm
  apply adamState_ext
  · rfl
  · apply vec_eq_of_blocks e
    intro i h j
    exact (assemble_blockEmbed e (fun i => (after i).param) i h j).trans
      (congrFun (congrArg AdamW.AdamState.param (restricted i h)) j).symm
  · apply vec_eq_of_blocks e
    intro i h j
    exact (assemble_blockEmbed e (fun i => (after i).firstMoment) i h j).trans
      (congrFun (congrArg AdamW.AdamState.firstMoment (restricted i h)) j).symm
  · apply vec_eq_of_blocks e
    intro i h j
    exact (assemble_blockEmbed e (fun i => (after i).secondMoment) i h j).trans
      (congrFun (congrArg AdamW.AdamState.secondMoment (restricted i h)) j).symm

/-- Composition for the momentum methods. If every trainable block takes one paper momentum step
with the same coefficients, multiplier and decay form, then the assembled trainable vector takes
one paper momentum step. -/
theorem paperMomentumStep_assemble {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (α β lam η : ℝ) (decoupled : Bool) (e : TrainableCoord flags ss ≃ Fin n)
    (before after : (i : Fin ss.length) → AdamW.MomentumState (Shape.size (ss.get i)))
    (direction : (i : Fin ss.length) → AdamW.Vec (Shape.size (ss.get i)))
    (blockStep : ∀ i : Fin ss.length, flags[i.val]? = some true →
      after i = AdamW.paperMomentumStep α β lam η decoupled (before i) (direction i)) :
    assembleMomentum e after =
      AdamW.paperMomentumStep α β lam η decoupled (assembleMomentum e before)
        (assemble e direction) := by
  have restricted : ∀ (i : Fin ss.length) (h : flags[i.val]? = some true),
      restrictMomentum (blockEmbed e i h)
          (AdamW.paperMomentumStep α β lam η decoupled (assembleMomentum e before)
            (assemble e direction)) =
        after i := by
    intro i h
    calc restrictMomentum (blockEmbed e i h)
          (AdamW.paperMomentumStep α β lam η decoupled (assembleMomentum e before)
            (assemble e direction))
        = AdamW.paperMomentumStep α β lam η decoupled
            (restrictMomentum (blockEmbed e i h) (assembleMomentum e before))
            (fun j => assemble e direction (blockEmbed e i h j)) :=
          (paperMomentumStep_restrict α β lam η decoupled (blockEmbed e i h) _ _).symm
      _ = AdamW.paperMomentumStep α β lam η decoupled (before i) (direction i) := by
          rw [restrict_assembleMomentum e before i h]
          exact congrArg (AdamW.paperMomentumStep α β lam η decoupled (before i))
            (funext fun j => assemble_blockEmbed e direction i h j)
      _ = after i := (blockStep i h).symm
  apply momentumState_ext
  · apply vec_eq_of_blocks e
    intro i h j
    exact (assemble_blockEmbed e (fun i => (after i).param) i h j).trans
      (congrFun (congrArg AdamW.MomentumState.param (restricted i h)) j).symm
  · apply vec_eq_of_blocks e
    intro i h j
    exact (assemble_blockEmbed e (fun i => (after i).momentum) i h j).trans
      (congrFun (congrArg AdamW.MomentumState.momentum (restricted i h)) j).symm

/-! ### The trainable vectors of an actual application -/

/-- The two existing row-major projections are the same function. -/
theorem momentum_toVec_eq {s : Shape} (x : TorchLean.Tensor ℝ s) :
    ModernMomentumTensor.toVec x = ModernAdamTensor.toVec x :=
  rfl

/-- The trainable vector of a tensor pack, by the row-major projection of each trainable tensor.
Used for parameters and for directions. -/
def packVector {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) (tensors : TorchLean.TensorPack ℝ ss) : AdamW.Vec n :=
  assemble e (fun i => ModernAdamTensor.toVec (tensors.get i))

/-- The paper state of the trainable coordinates of coupled Adam: counter `t`, parameters and
both moments, under the same indexing. -/
def adamVector {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) (t : ℕ) (tensors : TorchLean.TensorPack ℝ ss)
    (states : StateList (AdamFamily ℝ) ℝ ss) : AdamW.AdamState n :=
  ⟨t, packVector e tensors,
    assemble e (fun i => ModernAdamTensor.toVec (stateAt states i).firstMoment),
    assemble e (fun i => ModernAdamTensor.toVec (stateAt states i).secondMoment)⟩

/-- The paper state of the trainable coordinates of AdamW: counter `t`, parameters and both
moments, under the same indexing. -/
def adamWVector {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) (t : ℕ) (tensors : TorchLean.TensorPack ℝ ss)
    (states : StateList (AdamWFamily ℝ) ℝ ss) : AdamW.AdamState n :=
  ⟨t, packVector e tensors,
    assemble e (fun i => ModernAdamTensor.toVec (stateAt states i).firstMoment),
    assemble e (fun i => ModernAdamTensor.toVec (stateAt states i).secondMoment)⟩

/-- The paper state of the trainable coordinates of a momentum method: parameters and momentum
buffers, under the same indexing. -/
def momentumVector {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) (tensors : TorchLean.TensorPack ℝ ss)
    (states : StateList Optim.MomentumSGD.State ℝ ss) : AdamW.MomentumState n :=
  ⟨packVector e tensors,
    assemble e (fun i => ModernAdamTensor.toVec (stateAt states i).momentumBuffer)⟩

/-! ### One paper step on the trainable vector -/

/-- Coupled Adam: one successful call is one paper L2 Adam step on the trainable vector, from the
common counter `t`. -/
theorem applyAdam_paperVector {ss : List Shape} (lam : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamFamily ℝ) ℝ ss)
    (applied : applyAdam lam flags tensors directions states = .ok output)
    (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) (coherent : AdamCoherent c eta t flags states)
    (hlam : lam = c.regularization) {n : ℕ} (e : TrainableCoord flags ss ≃ Fin n) :
    adamVector e (t + 1) output.tensors output.optimizerStates =
      AdamW.adamL2Step c eta (adamVector e t tensors states) (packVector e directions) := by
  refine adamStep_assemble c eta false e t
    (fun i => ModernAdamTensor.toPaperAdam (stateAt states i) (tensors.get i))
    (fun i => ModernAdamTensor.toPaperAdam (stateAt output.optimizerStates i)
      (output.tensors.get i))
    (fun i => ModernAdamTensor.toVec (directions.get i)) ?_ ?_
  · intro i h
    exact (coherent i.val i.isLt h).counter
  · intro i h
    have hs := coherent i.val i.isLt h
    exact applyAdam_trainable_toPaper lam flags tensors directions states output applied
      i.val i.isLt h c eta hs.beta1 hs.beta2 hs.epsilon hs.rate hlam

/-- AdamW: one successful call is one paper AdamW step on the trainable vector, from the common
counter `t`. -/
theorem applyAdamW_paperVector {ss : List Shape} (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamWFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamWFamily ℝ) ℝ ss)
    (applied : applyAdamW flags tensors directions states = .ok output)
    (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) (coherent : AdamWCoherent c eta t flags states)
    {n : ℕ} (e : TrainableCoord flags ss ≃ Fin n) :
    adamWVector e (t + 1) output.tensors output.optimizerStates =
      AdamW.adamWStep c eta (adamWVector e t tensors states) (packVector e directions) := by
  refine adamStep_assemble c eta true e t
    (fun i => ModernAdamTensor.toPaperAdamW (stateAt states i) (tensors.get i))
    (fun i => ModernAdamTensor.toPaperAdamW (stateAt output.optimizerStates i)
      (output.tensors.get i))
    (fun i => ModernAdamTensor.toVec (directions.get i)) ?_ ?_
  · intro i h
    exact (coherent i.val i.isLt h).counter
  · intro i h
    have hs := coherent i.val i.isLt h
    exact applyAdamW_trainable_toPaper flags tensors directions states output applied
      i.val i.isLt h c eta hs.beta1 hs.beta2 hs.epsilon hs.rate hs.decay

/-- Coupled SGD: one successful call is one paper SGD step on the trainable vector. -/
theorem applySGD_paperVector {ss : List Shape} (α β lam η : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss)
    (states : StateList Optim.MomentumSGD.State ℝ ss)
    (output : OptimizerOutput Optim.MomentumSGD.State ℝ ss)
    (applied : applySGD α lam η flags tensors directions states = .ok output)
    (coherent : MomentumCoherent β flags states) {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) :
    momentumVector e output.tensors output.optimizerStates =
      AdamW.paperSGDStep α β lam η (momentumVector e tensors states) (packVector e directions) := by
  refine paperMomentumStep_assemble α β lam η false e
    (fun i => ModernMomentumTensor.toPaperState (stateAt states i) (tensors.get i))
    (fun i => ModernMomentumTensor.toPaperState (stateAt output.optimizerStates i)
      (output.tensors.get i))
    (fun i => ModernMomentumTensor.toVec (directions.get i)) ?_
  intro i h
  have hs := coherent i.val i.isLt h
  exact applySGD_trainable_toPaper α β lam η flags tensors directions states output applied
    i.val i.isLt h hs.rate hs.momentum

/-- Decoupled SGDW: one successful call is one paper SGDW step on the trainable vector. -/
theorem applySGDW_paperVector {ss : List Shape} (α β lam η : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss)
    (states : StateList Optim.MomentumSGD.State ℝ ss)
    (output : OptimizerOutput Optim.MomentumSGD.State ℝ ss)
    (applied : applySGDW α lam η flags tensors directions states = .ok output)
    (coherent : MomentumCoherent β flags states) {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) :
    momentumVector e output.tensors output.optimizerStates =
      AdamW.paperSGDWStep α β lam η (momentumVector e tensors states)
        (packVector e directions) := by
  refine paperMomentumStep_assemble α β lam η true e
    (fun i => ModernMomentumTensor.toPaperState (stateAt states i) (tensors.get i))
    (fun i => ModernMomentumTensor.toPaperState (stateAt output.optimizerStates i)
      (output.tensors.get i))
    (fun i => ModernMomentumTensor.toVec (directions.get i)) ?_
  intro i h
  have hs := coherent i.val i.isLt h
  exact applySGDW_trainable_toPaper α β lam η flags tensors directions states output applied
    i.val i.isLt h hs.rate hs.momentum

/-! ### One step: conditions, frozen positions and the paper vector together -/

/-- Coupled Adam: the conditions at `t + 1`, unchanged frozen tensors and states, and one paper
step on the trainable vector. -/
theorem applyAdam_step {ss : List Shape} (lam : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamFamily ℝ) ℝ ss)
    (applied : applyAdam lam flags tensors directions states = .ok output)
    (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) (coherent : AdamCoherent c eta t flags states)
    (hlam : lam = c.regularization) {n : ℕ} (e : TrainableCoord flags ss ≃ Fin n) :
    AdamCoherent c eta (t + 1) flags output.optimizerStates ∧
      (∀ (i : Nat) (hi : i < ss.length), flags[i]? ≠ some true →
        output.tensors.get ⟨i, hi⟩ = tensors.get ⟨i, hi⟩ ∧
          stateAt output.optimizerStates ⟨i, hi⟩ = stateAt states ⟨i, hi⟩) ∧
      adamVector e (t + 1) output.tensors output.optimizerStates =
        AdamW.adamL2Step c eta (adamVector e t tensors states) (packVector e directions) :=
  ⟨applyAdam_next lam flags tensors directions states output applied c eta t coherent,
    fun i hi frozen => applyTrainable_frozen (State := AdamFamily ℝ)
      (ModernClassifierOptimizer.adamCoupledStep lam) flags tensors directions states output
      applied i hi frozen,
    applyAdam_paperVector lam flags tensors directions states output applied c eta t coherent
      hlam e⟩

/-- AdamW: the conditions at `t + 1`, unchanged frozen tensors and states, and one paper step on
the trainable vector. -/
theorem applyAdamW_step {ss : List Shape} (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamWFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamWFamily ℝ) ℝ ss)
    (applied : applyAdamW flags tensors directions states = .ok output)
    (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) (coherent : AdamWCoherent c eta t flags states)
    {n : ℕ} (e : TrainableCoord flags ss ≃ Fin n) :
    AdamWCoherent c eta (t + 1) flags output.optimizerStates ∧
      (∀ (i : Nat) (hi : i < ss.length), flags[i]? ≠ some true →
        output.tensors.get ⟨i, hi⟩ = tensors.get ⟨i, hi⟩ ∧
          stateAt output.optimizerStates ⟨i, hi⟩ = stateAt states ⟨i, hi⟩) ∧
      adamWVector e (t + 1) output.tensors output.optimizerStates =
        AdamW.adamWStep c eta (adamWVector e t tensors states) (packVector e directions) :=
  ⟨applyAdamW_next flags tensors directions states output applied c eta t coherent,
    fun i hi frozen => applyTrainable_frozen (State := AdamWFamily ℝ)
      ModernClassifierOptimizer.adamWStep flags tensors directions states output applied i hi
      frozen,
    applyAdamW_paperVector flags tensors directions states output applied c eta t coherent e⟩

/-- Coupled SGD: the momentum conditions after the call, unchanged frozen tensors and states, and
one paper step on the trainable vector. -/
theorem applySGD_step {ss : List Shape} (α β lam η : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss)
    (states : StateList Optim.MomentumSGD.State ℝ ss)
    (output : OptimizerOutput Optim.MomentumSGD.State ℝ ss)
    (applied : applySGD α lam η flags tensors directions states = .ok output)
    (coherent : MomentumCoherent β flags states) {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) :
    MomentumCoherent β flags output.optimizerStates ∧
      (∀ (i : Nat) (hi : i < ss.length), flags[i]? ≠ some true →
        output.tensors.get ⟨i, hi⟩ = tensors.get ⟨i, hi⟩ ∧
          stateAt output.optimizerStates ⟨i, hi⟩ = stateAt states ⟨i, hi⟩) ∧
      momentumVector e output.tensors output.optimizerStates =
        AdamW.paperSGDStep α β lam η (momentumVector e tensors states)
          (packVector e directions) :=
  ⟨applySGD_next α β lam η flags tensors directions states output applied coherent,
    fun i hi frozen => applyTrainable_frozen (State := Optim.MomentumSGD.State)
      (ModernClassifierOptimizer.sgdStep α lam η) flags tensors directions states output applied
      i hi frozen,
    applySGD_paperVector α β lam η flags tensors directions states output applied coherent e⟩

/-- Decoupled SGDW: the momentum conditions after the call, unchanged frozen tensors and states,
and one paper step on the trainable vector. -/
theorem applySGDW_step {ss : List Shape} (α β lam η : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss)
    (states : StateList Optim.MomentumSGD.State ℝ ss)
    (output : OptimizerOutput Optim.MomentumSGD.State ℝ ss)
    (applied : applySGDW α lam η flags tensors directions states = .ok output)
    (coherent : MomentumCoherent β flags states) {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) :
    MomentumCoherent β flags output.optimizerStates ∧
      (∀ (i : Nat) (hi : i < ss.length), flags[i]? ≠ some true →
        output.tensors.get ⟨i, hi⟩ = tensors.get ⟨i, hi⟩ ∧
          stateAt output.optimizerStates ⟨i, hi⟩ = stateAt states ⟨i, hi⟩) ∧
      momentumVector e output.tensors output.optimizerStates =
        AdamW.paperSGDWStep α β lam η (momentumVector e tensors states)
          (packVector e directions) :=
  ⟨applySGDW_next α β lam η flags tensors directions states output applied coherent,
    fun i hi frozen => applyTrainable_frozen (State := Optim.MomentumSGD.State)
      (ModernClassifierOptimizer.sgdwStep α lam η) flags tensors directions states output applied
      i hi frozen,
    applySGDW_paperVector α β lam η flags tensors directions states output applied coherent e⟩

end ModernClassifierOptimizerCoherence
