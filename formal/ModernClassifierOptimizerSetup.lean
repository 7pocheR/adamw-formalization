import ModernClassifierOptimizerCoherence

/-!
# Optimizer initialization and learning-rate changes

`ModernClassifierOptimizerCoherence` proves one step: from shared conditions at the trainable
positions, one successful application is one paper step on the trainable vector. A chronological
run also needs those conditions at its first step and after every learning-rate change, including
a change away from multiplier zero. This module supplies the state lists of the library
initializers, the learning-rate write of the library trainer, and the conditions they establish.

Contents.

* Pure list operations (`initStates`, `mapStates`) and their positional reads
  (`stateAt_initStates`, `stateAt_mapStates`).
* Initialization (`initAdam`, `initAdamW`, `initMomentum`): the library initializers
  `Optim.Adam.init`, `Optim.AdamW.init` and `Optim.MomentumSGD.init` with one supplied setting at
  every position, trainable or frozen. The momentum lists store runtime rate one. The parameter
  tensors are supplied; their initialization is a separate stage. Stored fields, zero counters and
  zero moments or buffers: `initAdam_at`, `initAdamW_at`, `initMomentum_at`.
* Shared stored fields in any scalar type (`AdamShared`, `AdamWShared`, `MomentumShared`): every
  trainable position stores the same rate, decay where present, `beta1`, `beta2` and `epsilon` or
  momentum, and, for the Adam variants, the same counter. They hold after initialization
  (`initAdam_shared` and the others), after a successful application with the counter advanced
  (`applyAdam_shared` and the others, from the accepted `apply*_stored`), and after a rate write
  with the new rate (`setAdamRate_shared`, `setAdamWRate_shared`). They are equalities of stored
  values. At binary32 they do not relate the stored words to real coefficients.
* The learning-rate write (`setAdamRate`, `setAdamWRate`): `{ state with learningRate := lr }` at
  every position, the transformation applied by the library trainer's schedule
  (`withBoundOptimizer` in `NN.API.Trainer.Runner`, through its `mapStateList`). Moments, counter,
  certified powers and every other field are copied (`withAdamRate_fields`, `withAdamRate_restore`
  and the AdamW forms). The write therefore leaves the paper vector state of the trainable
  coordinates unchanged, for every rate, counter, tensor pack and coordinate equivalence
  (`adamVector_setAdamRate`, `adamWVector_setAdamWRate`, at exact reals). The new rate is an
  explicit argument; no schedule is chosen here. Momentum lists are not written: their runtime rate
  stays one and the multiplier is the call argument of `applySGD` and `applySGDW`.
* Exact reals. `paperAdamSetting` and `paperAdamWSetting` are the stored values of a paper
  configuration at a multiplier; with them the shared fields give the accepted conditions
  (`adamCoherent_of_shared`, `adamWCoherent_of_shared`, `momentumCoherent_of_shared`). The AdamW
  decay invariant `alpha * wd = lambda` (`AdamWDecayInvariant`) does not mention the multiplier.
  With the rate equality it gives the accepted one-step product `lr * wd = eta * lambda`
  (`decay_product`, `decay_of_invariant`). It is preserved by the application and by the rate
  write (`applyAdamW_decayInvariant`, `setAdamWRate_decayInvariant`). With it, writing the rate
  `eta' * alpha` gives the conditions at the new multiplier `eta'` for every previous multiplier,
  zero included (`setAdamWRate_coherent`, `applyAdamW_then_setRate`). No division occurs and no
  multiplier is assumed nonzero.
* The initial paper states (`initAdam_paperVector`, `initAdamW_paperVector`,
  `initMomentum_paperVector`): under every coordinate equivalence of the vector step, the
  library-initialized list is `AdamW.initialAdamState` of the trainable parameters, or the trainable
  parameters with zero velocity (`initialMomentumState`).

No training loop, schedule, batch transport, network-parameter initialization or binary32
approximation is constructed here. No equality with the library's `IO` procedures
(`Runtime.Autograd.Model.Optim.Internal.initStateList`, `withBoundOptimizer`) is asserted; the pure
lists below follow their per-position transformations without parameter references or storage
aliases.
-/

noncomputable section

namespace ModernClassifierOptimizerSetup

open Spec TorchLean
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierOptimizer ModernClassifierOptimizerCoherence

/-! ### Pure list operations -/

/-- One state per position from that position's tensor, in the order of `ss`. The pure analogue of
the library's `Runtime.Autograd.Model.Optim.Internal.initStateList`, without `IO`, parameter
references or storage aliases: every position, trainable or frozen, receives `initOne` of its own
tensor. -/
def initStates {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (initOne : {s : Shape} → TorchLean.Tensor R s → State R s) :
    {ss : List Shape} → TorchLean.TensorPack R ss → StateList State R ss
  | [], .nil => .nil
  | _ :: _, .cons tensor tensors => .cons (initOne tensor) (initStates initOne tensors)

/-- Position `i` of `initStates` is `initOne` of the tensor at position `i`. -/
theorem stateAt_initStates {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (initOne : {s : Shape} → TorchLean.Tensor R s → State R s) :
    {ss : List Shape} → (tensors : TorchLean.TensorPack R ss) → (i : Fin ss.length) →
      stateAt (initStates initOne tensors) i = initOne (tensors.get i)
  | [], .nil, i => nomatch i
  | _ :: _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: _, .cons _ tensors, ⟨i + 1, hi⟩ =>
      stateAt_initStates initOne tensors ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- `transform` applied to the state at every position, trainable or frozen. The traversal of the
library trainer's `mapStateList` in `withBoundOptimizer`, which applies the scheduled rate write in
this way. -/
def mapStates {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (transform : {s : Shape} → State R s → State R s) :
    {ss : List Shape} → StateList State R ss → StateList State R ss
  | [], .nil => .nil
  | _ :: _, .cons state states => .cons (transform state) (mapStates transform states)

/-- Position `i` of `mapStates` is `transform` of the state at position `i`. -/
theorem stateAt_mapStates {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (transform : {s : Shape} → State R s → State R s) :
    {ss : List Shape} → (states : StateList State R ss) → (i : Fin ss.length) →
      stateAt (mapStates transform states) i = transform (stateAt states i)
  | [], .nil, i => nomatch i
  | _ :: _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: _, .cons _ states, ⟨i + 1, hi⟩ =>
      stateAt_mapStates transform states ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-! ### Initialization with one supplied setting -/

/-- The stored coefficients of `Optim.Adam.init`, as values of the scalar type. -/
structure AdamSetting (R : Type) where
  /-- Stored learning rate. -/
  learningRate : R
  /-- First-moment decay. -/
  beta1 : R
  /-- Second-moment decay. -/
  beta2 : R
  /-- Stability constant. -/
  epsilon : R

/-- The stored coefficients of `Optim.AdamW.init`, as values of the scalar type. -/
structure AdamWSetting (R : Type) where
  /-- Stored learning rate. -/
  learningRate : R
  /-- Stored decoupled decay coefficient. -/
  weightDecay : R
  /-- First-moment decay. -/
  beta1 : R
  /-- Second-moment decay. -/
  beta2 : R
  /-- Stability constant. -/
  epsilon : R

/-- The coupled-Adam state list: `Optim.Adam.init` with one setting at every position. -/
def initAdam {R : Type} [TorchLean.Storage R] [Context R] (setting : AdamSetting R)
    {ss : List Shape} (tensors : TorchLean.TensorPack R ss) : StateList (AdamFamily R) R ss :=
  initStates (State := AdamFamily R)
    (fun tensor => Optim.Adam.init setting.learningRate setting.beta1 setting.beta2
      setting.epsilon tensor)
    tensors

/-- The AdamW state list: `Optim.AdamW.init` with one setting at every position. -/
def initAdamW {R : Type} [TorchLean.Storage R] [Context R] (setting : AdamWSetting R)
    {ss : List Shape} (tensors : TorchLean.TensorPack R ss) : StateList (AdamWFamily R) R ss :=
  initStates (State := AdamWFamily R)
    (fun tensor => Optim.AdamW.init setting.learningRate setting.weightDecay setting.beta1
      setting.beta2 setting.epsilon tensor)
    tensors

/-- The momentum state list: `Optim.MomentumSGD.init` with runtime rate one and momentum `β` at
every position. The paper multiplier is not stored; the momentum adapters receive it as a call
argument. -/
def initMomentum {R : Type} [TorchLean.Storage R] [Context R] (β : R) {ss : List Shape}
    (tensors : TorchLean.TensorPack R ss) : StateList Optim.MomentumSGD.State R ss :=
  initStates (State := Optim.MomentumSGD.State)
    (fun tensor => Optim.MomentumSGD.init 1 β tensor)
    tensors

theorem stateAt_initAdam {R : Type} [TorchLean.Storage R] [Context R] (setting : AdamSetting R)
    {ss : List Shape} (tensors : TorchLean.TensorPack R ss) (i : Fin ss.length) :
    stateAt (initAdam setting tensors) i =
      Optim.Adam.init setting.learningRate setting.beta1 setting.beta2 setting.epsilon
        (tensors.get i) :=
  stateAt_initStates (State := AdamFamily R)
    (fun tensor => Optim.Adam.init setting.learningRate setting.beta1 setting.beta2
      setting.epsilon tensor)
    tensors i

theorem stateAt_initAdamW {R : Type} [TorchLean.Storage R] [Context R]
    (setting : AdamWSetting R) {ss : List Shape} (tensors : TorchLean.TensorPack R ss)
    (i : Fin ss.length) :
    stateAt (initAdamW setting tensors) i =
      Optim.AdamW.init setting.learningRate setting.weightDecay setting.beta1 setting.beta2
        setting.epsilon (tensors.get i) :=
  stateAt_initStates (State := AdamWFamily R)
    (fun tensor => Optim.AdamW.init setting.learningRate setting.weightDecay setting.beta1
      setting.beta2 setting.epsilon tensor)
    tensors i

theorem stateAt_initMomentum {R : Type} [TorchLean.Storage R] [Context R] (β : R)
    {ss : List Shape} (tensors : TorchLean.TensorPack R ss) (i : Fin ss.length) :
    stateAt (initMomentum β tensors) i = Optim.MomentumSGD.init 1 β (tensors.get i) :=
  stateAt_initStates (State := Optim.MomentumSGD.State)
    (fun tensor => Optim.MomentumSGD.init 1 β tensor)
    tensors i

/-- Every position of the coupled-Adam list stores the setting, counter zero and zero moments. -/
theorem initAdam_at {R : Type} [TorchLean.Storage R] [Context R] (setting : AdamSetting R)
    {ss : List Shape} (tensors : TorchLean.TensorPack R ss) (i : Fin ss.length) :
    (stateAt (initAdam setting tensors) i).learningRate = setting.learningRate ∧
      (stateAt (initAdam setting tensors) i).beta1 = setting.beta1 ∧
      (stateAt (initAdam setting tensors) i).beta2 = setting.beta2 ∧
      (stateAt (initAdam setting tensors) i).epsilon = setting.epsilon ∧
      (stateAt (initAdam setting tensors) i).stepCount = 0 ∧
      (stateAt (initAdam setting tensors) i).firstMoment = TorchLean.Tensor.full (ss.get i) 0 ∧
      (stateAt (initAdam setting tensors) i).secondMoment =
        TorchLean.Tensor.full (ss.get i) 0 := by
  rw [stateAt_initAdam]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every position of the AdamW list stores the setting, counter zero and zero moments. -/
theorem initAdamW_at {R : Type} [TorchLean.Storage R] [Context R] (setting : AdamWSetting R)
    {ss : List Shape} (tensors : TorchLean.TensorPack R ss) (i : Fin ss.length) :
    (stateAt (initAdamW setting tensors) i).learningRate = setting.learningRate ∧
      (stateAt (initAdamW setting tensors) i).weightDecay = setting.weightDecay ∧
      (stateAt (initAdamW setting tensors) i).beta1 = setting.beta1 ∧
      (stateAt (initAdamW setting tensors) i).beta2 = setting.beta2 ∧
      (stateAt (initAdamW setting tensors) i).epsilon = setting.epsilon ∧
      (stateAt (initAdamW setting tensors) i).stepCount = 0 ∧
      (stateAt (initAdamW setting tensors) i).firstMoment =
        TorchLean.Tensor.full (ss.get i) 0 ∧
      (stateAt (initAdamW setting tensors) i).secondMoment =
        TorchLean.Tensor.full (ss.get i) 0 := by
  rw [stateAt_initAdamW]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every position of the momentum list stores runtime rate one, momentum `β` and a zero buffer. -/
theorem initMomentum_at {R : Type} [TorchLean.Storage R] [Context R] (β : R) {ss : List Shape}
    (tensors : TorchLean.TensorPack R ss) (i : Fin ss.length) :
    (stateAt (initMomentum β tensors) i).learningRate = 1 ∧
      (stateAt (initMomentum β tensors) i).momentum = β ∧
      (stateAt (initMomentum β tensors) i).momentumBuffer =
        TorchLean.Tensor.full (ss.get i) 0 := by
  rw [stateAt_initMomentum]
  exact ⟨rfl, rfl, rfl⟩

/-! ### Shared stored fields, in any scalar type -/

/-- One coupled-Adam state stores the values of `setting` and the counter `t`. These are
equalities of stored values; at binary32 they say nothing about real coefficients. -/
structure AdamStoredAt {R : Type} [TorchLean.Storage R] [Context R] (setting : AdamSetting R)
    (t : ℕ) {s : Shape} (state : Optim.Adam.State R s) : Prop where
  rate : state.learningRate = setting.learningRate
  beta1 : state.beta1 = setting.beta1
  beta2 : state.beta2 = setting.beta2
  epsilon : state.epsilon = setting.epsilon
  counter : state.stepCount = t

/-- One AdamW state stores the values of `setting` and the counter `t`. -/
structure AdamWStoredAt {R : Type} [TorchLean.Storage R] [Context R] (setting : AdamWSetting R)
    (t : ℕ) {s : Shape} (state : Optim.AdamW.State R s) : Prop where
  rate : state.learningRate = setting.learningRate
  decay : state.weightDecay = setting.weightDecay
  beta1 : state.beta1 = setting.beta1
  beta2 : state.beta2 = setting.beta2
  epsilon : state.epsilon = setting.epsilon
  counter : state.stepCount = t

/-- One momentum state stores the runtime rate `lr` and the momentum `β`. -/
structure MomentumStoredAt {R : Type} [TorchLean.Storage R] (lr β : R) {s : Shape}
    (state : Optim.MomentumSGD.State R s) : Prop where
  rate : state.learningRate = lr
  momentum : state.momentum = β

/-- Every trainable position of a coupled-Adam list stores `setting` and the counter `t`. Frozen
positions are unconstrained. -/
def AdamShared {R : Type} [TorchLean.Storage R] [Context R] (setting : AdamSetting R) (t : ℕ)
    (flags : Array Bool) {ss : List Shape} (states : StateList (AdamFamily R) R ss) : Prop :=
  ∀ (i : Nat) (hi : i < ss.length), flags[i]? = some true →
    AdamStoredAt setting t (stateAt states ⟨i, hi⟩)

/-- Every trainable position of an AdamW list stores `setting` and the counter `t`. Frozen
positions are unconstrained. -/
def AdamWShared {R : Type} [TorchLean.Storage R] [Context R] (setting : AdamWSetting R) (t : ℕ)
    (flags : Array Bool) {ss : List Shape} (states : StateList (AdamWFamily R) R ss) : Prop :=
  ∀ (i : Nat) (hi : i < ss.length), flags[i]? = some true →
    AdamWStoredAt setting t (stateAt states ⟨i, hi⟩)

/-- Every trainable position of a momentum list stores the runtime rate `lr` and the momentum
`β`. Frozen positions are unconstrained. -/
def MomentumShared {R : Type} [TorchLean.Storage R] (lr β : R) (flags : Array Bool)
    {ss : List Shape} (states : StateList Optim.MomentumSGD.State R ss) : Prop :=
  ∀ (i : Nat) (hi : i < ss.length), flags[i]? = some true →
    MomentumStoredAt lr β (stateAt states ⟨i, hi⟩)

/-! #### Initialization -/

theorem initAdam_shared {R : Type} [TorchLean.Storage R] [Context R] (setting : AdamSetting R)
    (flags : Array Bool) {ss : List Shape} (tensors : TorchLean.TensorPack R ss) :
    AdamShared setting 0 flags (initAdam setting tensors) := by
  intro i hi _
  obtain ⟨hrate, hbeta1, hbeta2, hepsilon, hcounter, _⟩ := initAdam_at setting tensors ⟨i, hi⟩
  exact ⟨hrate, hbeta1, hbeta2, hepsilon, hcounter⟩

theorem initAdamW_shared {R : Type} [TorchLean.Storage R] [Context R]
    (setting : AdamWSetting R) (flags : Array Bool) {ss : List Shape}
    (tensors : TorchLean.TensorPack R ss) :
    AdamWShared setting 0 flags (initAdamW setting tensors) := by
  intro i hi _
  obtain ⟨hrate, hdecay, hbeta1, hbeta2, hepsilon, hcounter, _⟩ :=
    initAdamW_at setting tensors ⟨i, hi⟩
  exact ⟨hrate, hdecay, hbeta1, hbeta2, hepsilon, hcounter⟩

theorem initMomentum_shared {R : Type} [TorchLean.Storage R] [Context R] (β : R)
    (flags : Array Bool) {ss : List Shape} (tensors : TorchLean.TensorPack R ss) :
    MomentumShared 1 β flags (initMomentum β tensors) := by
  intro i hi _
  obtain ⟨hrate, hmomentum, _⟩ := initMomentum_at β tensors ⟨i, hi⟩
  exact ⟨hrate, hmomentum⟩

/-! #### Preservation by a successful application -/

/-- Coupled Adam keeps the shared values and advances the common counter. From the accepted
`applyAdam_stored`. -/
theorem applyAdam_shared {R : Type} [TorchLean.Storage R] [Context R]
    [DecidableRel ((· > ·) : R → R → Prop)] (lam : R) (flags : Array Bool) {ss : List Shape}
    (tensors directions : TorchLean.TensorPack R ss) (states : StateList (AdamFamily R) R ss)
    (output : OptimizerOutput (AdamFamily R) R ss)
    (applied : applyAdam lam flags tensors directions states = .ok output)
    (setting : AdamSetting R) (t : ℕ) (shared : AdamShared setting t flags states) :
    AdamShared setting (t + 1) flags output.optimizerStates := by
  intro i hi trainable
  obtain ⟨hrate, hbeta1, hbeta2, hepsilon, hcounter⟩ :=
    applyAdam_stored lam flags tensors directions states output applied i hi trainable
  have hs := shared i hi trainable
  exact ⟨hrate.trans hs.rate, hbeta1.trans hs.beta1, hbeta2.trans hs.beta2,
    hepsilon.trans hs.epsilon, hcounter.trans (congrArg (fun k : ℕ => k + 1) hs.counter)⟩

/-- AdamW keeps the shared values and advances the common counter. From the accepted
`applyAdamW_stored`. -/
theorem applyAdamW_shared {R : Type} [TorchLean.Storage R] [Context R]
    [DecidableRel ((· > ·) : R → R → Prop)] (flags : Array Bool) {ss : List Shape}
    (tensors directions : TorchLean.TensorPack R ss) (states : StateList (AdamWFamily R) R ss)
    (output : OptimizerOutput (AdamWFamily R) R ss)
    (applied : applyAdamW flags tensors directions states = .ok output)
    (setting : AdamWSetting R) (t : ℕ) (shared : AdamWShared setting t flags states) :
    AdamWShared setting (t + 1) flags output.optimizerStates := by
  intro i hi trainable
  obtain ⟨hrate, hdecay, hbeta1, hbeta2, hepsilon, hcounter⟩ :=
    applyAdamW_stored flags tensors directions states output applied i hi trainable
  have hs := shared i hi trainable
  exact ⟨hrate.trans hs.rate, hdecay.trans hs.decay, hbeta1.trans hs.beta1,
    hbeta2.trans hs.beta2, hepsilon.trans hs.epsilon,
    hcounter.trans (congrArg (fun k : ℕ => k + 1) hs.counter)⟩

/-- Coupled SGD keeps the shared runtime rate and momentum, for every call multiplier. From the
accepted `applySGD_stored`. -/
theorem applySGD_shared {R : Type} [TorchLean.Storage R] [Context R] (α lam η : R)
    (flags : Array Bool) {ss : List Shape} (tensors directions : TorchLean.TensorPack R ss)
    (states : StateList Optim.MomentumSGD.State R ss)
    (output : OptimizerOutput Optim.MomentumSGD.State R ss)
    (applied : applySGD α lam η flags tensors directions states = .ok output)
    (lr β : R) (shared : MomentumShared lr β flags states) :
    MomentumShared lr β flags output.optimizerStates := by
  intro i hi trainable
  obtain ⟨hrate, hmomentum⟩ :=
    applySGD_stored α lam η flags tensors directions states output applied i hi trainable
  have hs := shared i hi trainable
  exact ⟨hrate.trans hs.rate, hmomentum.trans hs.momentum⟩

/-- Decoupled SGDW keeps the shared runtime rate and momentum, for every call multiplier. From the
accepted `applySGDW_stored`. -/
theorem applySGDW_shared {R : Type} [TorchLean.Storage R] [Context R] (α lam η : R)
    (flags : Array Bool) {ss : List Shape} (tensors directions : TorchLean.TensorPack R ss)
    (states : StateList Optim.MomentumSGD.State R ss)
    (output : OptimizerOutput Optim.MomentumSGD.State R ss)
    (applied : applySGDW α lam η flags tensors directions states = .ok output)
    (lr β : R) (shared : MomentumShared lr β flags states) :
    MomentumShared lr β flags output.optimizerStates := by
  intro i hi trainable
  obtain ⟨hrate, hmomentum⟩ :=
    applySGDW_stored α lam η flags tensors directions states output applied i hi trainable
  have hs := shared i hi trainable
  exact ⟨hrate.trans hs.rate, hmomentum.trans hs.momentum⟩

/-! ### The learning-rate write between steps -/

/-- The scheduled write on one Adam state: the learning rate replaced by `lr`; moments, counter,
certified powers and coefficients copied. -/
def withAdamRate {R : Type} [TorchLean.Storage R] [Context R] (lr : R) {s : Shape}
    (state : Optim.Adam.State R s) : Optim.Adam.State R s :=
  { state with learningRate := lr }

/-- The scheduled write on one AdamW state: the learning rate replaced by `lr`; decay, moments,
counter, certified powers and coefficients copied. -/
def withAdamWRate {R : Type} [TorchLean.Storage R] [Context R] (lr : R) {s : Shape}
    (state : Optim.AdamW.State R s) : Optim.AdamW.State R s :=
  { state with learningRate := lr }

theorem withAdamRate_fields {R : Type} [TorchLean.Storage R] [Context R] (lr : R) {s : Shape}
    (state : Optim.Adam.State R s) :
    (withAdamRate lr state).learningRate = lr ∧
      (withAdamRate lr state).beta1 = state.beta1 ∧
      (withAdamRate lr state).beta2 = state.beta2 ∧
      (withAdamRate lr state).epsilon = state.epsilon ∧
      (withAdamRate lr state).firstMoment = state.firstMoment ∧
      (withAdamRate lr state).secondMoment = state.secondMoment ∧
      (withAdamRate lr state).stepCount = state.stepCount ∧
      (withAdamRate lr state).powers.first = state.powers.first ∧
      (withAdamRate lr state).powers.second = state.powers.second :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem withAdamWRate_fields {R : Type} [TorchLean.Storage R] [Context R] (lr : R) {s : Shape}
    (state : Optim.AdamW.State R s) :
    (withAdamWRate lr state).learningRate = lr ∧
      (withAdamWRate lr state).weightDecay = state.weightDecay ∧
      (withAdamWRate lr state).beta1 = state.beta1 ∧
      (withAdamWRate lr state).beta2 = state.beta2 ∧
      (withAdamWRate lr state).epsilon = state.epsilon ∧
      (withAdamWRate lr state).firstMoment = state.firstMoment ∧
      (withAdamWRate lr state).secondMoment = state.secondMoment ∧
      (withAdamWRate lr state).stepCount = state.stepCount ∧
      (withAdamWRate lr state).powers.first = state.powers.first ∧
      (withAdamWRate lr state).powers.second = state.powers.second :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Only the learning rate changes: writing back the old rate gives the original record, including
its certified powers. -/
theorem withAdamRate_restore {R : Type} [TorchLean.Storage R] [Context R] (lr : R) {s : Shape}
    (state : Optim.Adam.State R s) :
    withAdamRate state.learningRate (withAdamRate lr state) = state :=
  rfl

/-- Only the learning rate changes: writing back the old rate gives the original record, including
its decay and certified powers. -/
theorem withAdamWRate_restore {R : Type} [TorchLean.Storage R] [Context R] (lr : R) {s : Shape}
    (state : Optim.AdamW.State R s) :
    withAdamWRate state.learningRate (withAdamWRate lr state) = state :=
  rfl

/-- The coupled-Adam rate write: `withAdamRate lr` at every position. -/
def setAdamRate {R : Type} [TorchLean.Storage R] [Context R] (lr : R) {ss : List Shape}
    (states : StateList (AdamFamily R) R ss) : StateList (AdamFamily R) R ss :=
  mapStates (State := AdamFamily R) (withAdamRate lr) states

/-- The AdamW rate write: `withAdamWRate lr` at every position. -/
def setAdamWRate {R : Type} [TorchLean.Storage R] [Context R] (lr : R) {ss : List Shape}
    (states : StateList (AdamWFamily R) R ss) : StateList (AdamWFamily R) R ss :=
  mapStates (State := AdamWFamily R) (withAdamWRate lr) states

theorem stateAt_setAdamRate {R : Type} [TorchLean.Storage R] [Context R] (lr : R)
    {ss : List Shape} (states : StateList (AdamFamily R) R ss) (i : Fin ss.length) :
    stateAt (setAdamRate lr states) i = withAdamRate lr (stateAt states i) :=
  stateAt_mapStates (State := AdamFamily R) (withAdamRate lr) states i

theorem stateAt_setAdamWRate {R : Type} [TorchLean.Storage R] [Context R] (lr : R)
    {ss : List Shape} (states : StateList (AdamWFamily R) R ss) (i : Fin ss.length) :
    stateAt (setAdamWRate lr states) i = withAdamWRate lr (stateAt states i) :=
  stateAt_mapStates (State := AdamWFamily R) (withAdamWRate lr) states i

/-- The effect of the coupled-Adam rate write at every position. -/
theorem setAdamRate_at {R : Type} [TorchLean.Storage R] [Context R] (lr : R) {ss : List Shape}
    (states : StateList (AdamFamily R) R ss) (i : Fin ss.length) :
    (stateAt (setAdamRate lr states) i).learningRate = lr ∧
      (stateAt (setAdamRate lr states) i).beta1 = (stateAt states i).beta1 ∧
      (stateAt (setAdamRate lr states) i).beta2 = (stateAt states i).beta2 ∧
      (stateAt (setAdamRate lr states) i).epsilon = (stateAt states i).epsilon ∧
      (stateAt (setAdamRate lr states) i).firstMoment = (stateAt states i).firstMoment ∧
      (stateAt (setAdamRate lr states) i).secondMoment = (stateAt states i).secondMoment ∧
      (stateAt (setAdamRate lr states) i).stepCount = (stateAt states i).stepCount ∧
      (stateAt (setAdamRate lr states) i).powers.first = (stateAt states i).powers.first ∧
      (stateAt (setAdamRate lr states) i).powers.second = (stateAt states i).powers.second := by
  rw [stateAt_setAdamRate]
  exact withAdamRate_fields lr (stateAt states i)

/-- The effect of the AdamW rate write at every position. -/
theorem setAdamWRate_at {R : Type} [TorchLean.Storage R] [Context R] (lr : R) {ss : List Shape}
    (states : StateList (AdamWFamily R) R ss) (i : Fin ss.length) :
    (stateAt (setAdamWRate lr states) i).learningRate = lr ∧
      (stateAt (setAdamWRate lr states) i).weightDecay = (stateAt states i).weightDecay ∧
      (stateAt (setAdamWRate lr states) i).beta1 = (stateAt states i).beta1 ∧
      (stateAt (setAdamWRate lr states) i).beta2 = (stateAt states i).beta2 ∧
      (stateAt (setAdamWRate lr states) i).epsilon = (stateAt states i).epsilon ∧
      (stateAt (setAdamWRate lr states) i).firstMoment = (stateAt states i).firstMoment ∧
      (stateAt (setAdamWRate lr states) i).secondMoment = (stateAt states i).secondMoment ∧
      (stateAt (setAdamWRate lr states) i).stepCount = (stateAt states i).stepCount ∧
      (stateAt (setAdamWRate lr states) i).powers.first = (stateAt states i).powers.first ∧
      (stateAt (setAdamWRate lr states) i).powers.second = (stateAt states i).powers.second := by
  rw [stateAt_setAdamWRate]
  exact withAdamWRate_fields lr (stateAt states i)

/-- After the write, every trainable position stores the new rate and the other shared values, at
the same counter. -/
theorem setAdamRate_shared {R : Type} [TorchLean.Storage R] [Context R] (lr : R)
    (setting : AdamSetting R) (t : ℕ) (flags : Array Bool) {ss : List Shape}
    (states : StateList (AdamFamily R) R ss) (shared : AdamShared setting t flags states) :
    AdamShared { setting with learningRate := lr } t flags (setAdamRate lr states) := by
  intro i hi trainable
  obtain ⟨hrate, hbeta1, hbeta2, hepsilon, _, _, hcounter, _⟩ := setAdamRate_at lr states ⟨i, hi⟩
  have hs := shared i hi trainable
  exact ⟨hrate, hbeta1.trans hs.beta1, hbeta2.trans hs.beta2, hepsilon.trans hs.epsilon,
    hcounter.trans hs.counter⟩

/-- After the write, every trainable position stores the new rate and the other shared values,
decay included, at the same counter. -/
theorem setAdamWRate_shared {R : Type} [TorchLean.Storage R] [Context R] (lr : R)
    (setting : AdamWSetting R) (t : ℕ) (flags : Array Bool) {ss : List Shape}
    (states : StateList (AdamWFamily R) R ss) (shared : AdamWShared setting t flags states) :
    AdamWShared { setting with learningRate := lr } t flags (setAdamWRate lr states) := by
  intro i hi trainable
  obtain ⟨hrate, hdecay, hbeta1, hbeta2, hepsilon, _, _, hcounter, _⟩ :=
    setAdamWRate_at lr states ⟨i, hi⟩
  have hs := shared i hi trainable
  exact ⟨hrate, hdecay.trans hs.decay, hbeta1.trans hs.beta1, hbeta2.trans hs.beta2,
    hepsilon.trans hs.epsilon, hcounter.trans hs.counter⟩

/-! ### Exact reals: the paper configuration -/

/-- The stored coupled-Adam values of the paper configuration `c` at multiplier `eta`. -/
def paperAdamSetting (c : AdamW.AdamConfig) (eta : ℝ) : AdamSetting ℝ :=
  ⟨eta * c.learningRate, c.beta1, c.beta2, c.epsilon⟩

/-- The stored AdamW values of the paper configuration `c` at multiplier `eta`, with stored decay
`wd`. -/
def paperAdamWSetting (c : AdamW.AdamConfig) (eta wd : ℝ) : AdamWSetting ℝ :=
  ⟨eta * c.learningRate, wd, c.beta1, c.beta2, c.epsilon⟩

/-- The shared paper values are the accepted coupled-Adam conditions. -/
theorem adamCoherent_of_shared (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) (flags : Array Bool)
    {ss : List Shape} (states : StateList (AdamFamily ℝ) ℝ ss)
    (shared : AdamShared (paperAdamSetting c eta) t flags states) :
    AdamCoherent c eta t flags states := by
  intro i hi trainable
  have hs := shared i hi trainable
  exact ⟨hs.rate, hs.beta1, hs.beta2, hs.epsilon, hs.counter⟩

/-- Shared runtime rate one and momentum `β` are the accepted momentum conditions. -/
theorem momentumCoherent_of_shared (β : ℝ) (flags : Array Bool) {ss : List Shape}
    (states : StateList Optim.MomentumSGD.State ℝ ss) (shared : MomentumShared 1 β flags states) :
    MomentumCoherent β flags states := by
  intro i hi trainable
  have hs := shared i hi trainable
  exact ⟨hs.rate, hs.momentum⟩

/-- The AdamW decay relation without the multiplier: `alpha * wd = lambda` at every trainable
position. Frozen positions are unconstrained. -/
def AdamWDecayInvariant (c : AdamW.AdamConfig) (flags : Array Bool) {ss : List Shape}
    (states : StateList (AdamWFamily ℝ) ℝ ss) : Prop :=
  ∀ (i : Nat) (hi : i < ss.length), flags[i]? = some true →
    c.learningRate * (stateAt states ⟨i, hi⟩).weightDecay = c.regularization

/-- The one-step product from the rate and the multiplier-free relation, with no division. -/
theorem decay_product {lr wd alpha lam eta : ℝ} (rate : lr = eta * alpha)
    (relation : alpha * wd = lam) : lr * wd = eta * lam := by
  rw [rate, mul_assoc, relation]

/-- With the rate `eta * alpha` at every trainable position, the invariant gives the accepted
one-step condition `lr * wd = eta * lambda` of `AdamWSlot` at every trainable position. -/
theorem decay_of_invariant (c : AdamW.AdamConfig) (eta : ℝ) (flags : Array Bool)
    {ss : List Shape} (states : StateList (AdamWFamily ℝ) ℝ ss)
    (invariant : AdamWDecayInvariant c flags states)
    (rates : ∀ (i : Nat) (hi : i < ss.length), flags[i]? = some true →
      (stateAt states ⟨i, hi⟩).learningRate = eta * c.learningRate)
    (i : Nat) (hi : i < ss.length) (trainable : flags[i]? = some true) :
    (stateAt states ⟨i, hi⟩).learningRate * (stateAt states ⟨i, hi⟩).weightDecay =
      eta * c.regularization :=
  decay_product (rates i hi trainable) (invariant i hi trainable)

/-- The shared paper values, together with `alpha * wd = lambda` for the stored decay, are the
accepted AdamW conditions and the decay invariant. -/
theorem adamWCoherent_of_shared (c : AdamW.AdamConfig) (eta wd : ℝ) (t : ℕ) (flags : Array Bool)
    {ss : List Shape} (states : StateList (AdamWFamily ℝ) ℝ ss)
    (shared : AdamWShared (paperAdamWSetting c eta wd) t flags states)
    (relation : c.learningRate * wd = c.regularization) :
    AdamWCoherent c eta t flags states ∧ AdamWDecayInvariant c flags states := by
  have invariant : AdamWDecayInvariant c flags states := by
    intro i hi trainable
    exact (congrArg (fun w : ℝ => c.learningRate * w) (shared i hi trainable).decay).trans
      relation
  refine ⟨?_, invariant⟩
  intro i hi trainable
  have hs := shared i hi trainable
  have hrate : (stateAt states ⟨i, hi⟩).learningRate = eta * c.learningRate := hs.rate
  exact ⟨hrate, decay_product hrate (invariant i hi trainable), hs.beta1, hs.beta2, hs.epsilon,
    hs.counter⟩

/-- A successful AdamW call keeps the invariant: the stored decay is retained exactly
(`applyAdamW_stored`). -/
theorem applyAdamW_decayInvariant {ss : List Shape} (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamWFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamWFamily ℝ) ℝ ss)
    (applied : applyAdamW flags tensors directions states = .ok output)
    (c : AdamW.AdamConfig) (invariant : AdamWDecayInvariant c flags states) :
    AdamWDecayInvariant c flags output.optimizerStates := by
  intro i hi trainable
  obtain ⟨_, hdecay, _⟩ :=
    applyAdamW_stored flags tensors directions states output applied i hi trainable
  exact (congrArg (fun w : ℝ => c.learningRate * w) hdecay).trans (invariant i hi trainable)

/-- The rate write keeps the invariant: the stored decay is copied. -/
theorem setAdamWRate_decayInvariant (c : AdamW.AdamConfig) (lr : ℝ) (flags : Array Bool)
    {ss : List Shape} (states : StateList (AdamWFamily ℝ) ℝ ss)
    (invariant : AdamWDecayInvariant c flags states) :
    AdamWDecayInvariant c flags (setAdamWRate lr states) := by
  intro i hi trainable
  obtain ⟨_, hdecay, _⟩ := setAdamWRate_at lr states ⟨i, hi⟩
  exact (congrArg (fun w : ℝ => c.learningRate * w) hdecay).trans (invariant i hi trainable)

/-- Coupled Adam: writing the rate `eta' * alpha` gives the conditions at the new multiplier
`eta'`, for every previous multiplier `eta`. The counter is unchanged. -/
theorem setAdamRate_coherent (c : AdamW.AdamConfig) (eta eta' : ℝ) (t : ℕ) (flags : Array Bool)
    {ss : List Shape} (states : StateList (AdamFamily ℝ) ℝ ss)
    (coherent : AdamCoherent c eta t flags states) :
    AdamCoherent c eta' t flags (setAdamRate (eta' * c.learningRate) states) := by
  intro i hi trainable
  obtain ⟨hrate, hbeta1, hbeta2, hepsilon, _, _, hcounter, _⟩ :=
    setAdamRate_at (eta' * c.learningRate) states ⟨i, hi⟩
  have hs := coherent i hi trainable
  exact ⟨hrate, hbeta1.trans hs.beta1, hbeta2.trans hs.beta2, hepsilon.trans hs.epsilon,
    hcounter.trans hs.counter⟩

/-- AdamW: with the invariant, writing the rate `eta' * alpha` gives the conditions at the new
multiplier `eta'`, for every previous multiplier `eta`, zero included. The counter is unchanged.
The product condition at `eta'` comes from the invariant, not from the condition at `eta`. -/
theorem setAdamWRate_coherent (c : AdamW.AdamConfig) (eta eta' : ℝ) (t : ℕ) (flags : Array Bool)
    {ss : List Shape} (states : StateList (AdamWFamily ℝ) ℝ ss)
    (coherent : AdamWCoherent c eta t flags states)
    (invariant : AdamWDecayInvariant c flags states) :
    AdamWCoherent c eta' t flags (setAdamWRate (eta' * c.learningRate) states) := by
  intro i hi trainable
  obtain ⟨hrate, hdecay, hbeta1, hbeta2, hepsilon, _, _, hcounter, _⟩ :=
    setAdamWRate_at (eta' * c.learningRate) states ⟨i, hi⟩
  have hs := coherent i hi trainable
  have relation : c.learningRate *
      (stateAt (setAdamWRate (eta' * c.learningRate) states) ⟨i, hi⟩).weightDecay =
        c.regularization :=
    (congrArg (fun w : ℝ => c.learningRate * w) hdecay).trans (invariant i hi trainable)
  exact ⟨hrate, decay_product hrate relation, hbeta1.trans hs.beta1, hbeta2.trans hs.beta2,
    hepsilon.trans hs.epsilon, hcounter.trans hs.counter⟩

/-- Coupled Adam: one successful call at multiplier `eta`, then the write of the rate of the next
multiplier `eta'`, gives the conditions at `eta'` and counter `t + 1`. -/
theorem applyAdam_then_setRate {ss : List Shape} (lam : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamFamily ℝ) ℝ ss)
    (applied : applyAdam lam flags tensors directions states = .ok output)
    (c : AdamW.AdamConfig) (eta eta' : ℝ) (t : ℕ) (coherent : AdamCoherent c eta t flags states) :
    AdamCoherent c eta' (t + 1) flags
      (setAdamRate (eta' * c.learningRate) output.optimizerStates) :=
  setAdamRate_coherent c eta eta' (t + 1) flags output.optimizerStates
    (applyAdam_next lam flags tensors directions states output applied c eta t coherent)

/-- AdamW: one successful call at multiplier `eta`, then the write of the rate of the next
multiplier `eta'`, gives the conditions at `eta'` and counter `t + 1`, and keeps the invariant. -/
theorem applyAdamW_then_setRate {ss : List Shape} (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamWFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamWFamily ℝ) ℝ ss)
    (applied : applyAdamW flags tensors directions states = .ok output)
    (c : AdamW.AdamConfig) (eta eta' : ℝ) (t : ℕ) (coherent : AdamWCoherent c eta t flags states)
    (invariant : AdamWDecayInvariant c flags states) :
    AdamWCoherent c eta' (t + 1) flags
        (setAdamWRate (eta' * c.learningRate) output.optimizerStates) ∧
      AdamWDecayInvariant c flags
        (setAdamWRate (eta' * c.learningRate) output.optimizerStates) := by
  have next := applyAdamW_next flags tensors directions states output applied c eta t coherent
  have nextInvariant :=
    applyAdamW_decayInvariant flags tensors directions states output applied c invariant
  exact ⟨setAdamWRate_coherent c eta eta' (t + 1) flags output.optimizerStates next nextInvariant,
    setAdamWRate_decayInvariant c (eta' * c.learningRate) flags output.optimizerStates
      nextInvariant⟩

/-! #### Initialization at exact reals -/

/-- The library-initialized coupled-Adam list with the paper values satisfies the accepted
conditions at counter zero. -/
theorem initAdam_coherent (c : AdamW.AdamConfig) (eta : ℝ) (flags : Array Bool) {ss : List Shape}
    (tensors : TorchLean.TensorPack ℝ ss) :
    AdamCoherent c eta 0 flags (initAdam (paperAdamSetting c eta) tensors) :=
  adamCoherent_of_shared c eta 0 flags _ (initAdam_shared (paperAdamSetting c eta) flags tensors)

/-- The library-initialized AdamW list with the paper values and a decay `wd` satisfying
`alpha * wd = lambda` satisfies the accepted conditions at counter zero and the invariant. -/
theorem initAdamW_coherent (c : AdamW.AdamConfig) (eta wd : ℝ)
    (relation : c.learningRate * wd = c.regularization) (flags : Array Bool) {ss : List Shape}
    (tensors : TorchLean.TensorPack ℝ ss) :
    AdamWCoherent c eta 0 flags (initAdamW (paperAdamWSetting c eta wd) tensors) ∧
      AdamWDecayInvariant c flags (initAdamW (paperAdamWSetting c eta wd) tensors) :=
  adamWCoherent_of_shared c eta wd 0 flags _
    (initAdamW_shared (paperAdamWSetting c eta wd) flags tensors) relation

/-- The library-initialized momentum list satisfies the accepted momentum conditions. -/
theorem initMomentum_coherent (β : ℝ) (flags : Array Bool) {ss : List Shape}
    (tensors : TorchLean.TensorPack ℝ ss) :
    MomentumCoherent β flags (initMomentum β tensors) :=
  momentumCoherent_of_shared β flags _ (initMomentum_shared β flags tensors)

/-! ### The initial paper states on the trainable vector -/

private theorem paperAdamState_ext {n : ℕ} (a b : AdamW.AdamState n)
    (ht : a.step = b.step) (hp : a.param = b.param)
    (hm : a.firstMoment = b.firstMoment) (hv : a.secondMoment = b.secondMoment) :
    a = b := by
  cases a
  cases b
  simp_all

private theorem paperMomentumState_ext {n : ℕ} (a b : AdamW.MomentumState n)
    (hParam : a.param = b.param) (hMomentum : a.momentum = b.momentum) :
    a = b := by
  cases a with
  | mk ap am =>
    cases b with
    | mk bp bm =>
      cases hParam
      cases hMomentum
      rfl

/-- The paper momentum state with parameters `θ` and zero velocity. -/
def initialMomentumState {n : ℕ} (θ : AdamW.Vec n) : AdamW.MomentumState n :=
  ⟨θ, fun _ => 0⟩

/-- Zero paper moments at every position of the coupled-Adam list, from
`ModernAdamTensor.adam_init_toPaper`. -/
theorem initAdam_paperMoments (setting : AdamSetting ℝ) {ss : List Shape}
    (tensors : TorchLean.TensorPack ℝ ss) (i : Fin ss.length) :
    (∀ j : Fin (Shape.size (ss.get i)),
        ModernAdamTensor.toVec (stateAt (initAdam setting tensors) i).firstMoment j = 0) ∧
      ∀ j : Fin (Shape.size (ss.get i)),
        ModernAdamTensor.toVec (stateAt (initAdam setting tensors) i).secondMoment j = 0 := by
  rw [stateAt_initAdam]
  have h := ModernAdamTensor.adam_init_toPaper setting.learningRate setting.beta1
    setting.beta2 setting.epsilon (tensors.get i)
  exact ⟨fun j => congrFun (congrArg AdamW.AdamState.firstMoment h) j,
    fun j => congrFun (congrArg AdamW.AdamState.secondMoment h) j⟩

/-- Zero paper moments at every position of the AdamW list, from
`ModernAdamTensor.adamW_init_toPaper`. -/
theorem initAdamW_paperMoments (setting : AdamWSetting ℝ) {ss : List Shape}
    (tensors : TorchLean.TensorPack ℝ ss) (i : Fin ss.length) :
    (∀ j : Fin (Shape.size (ss.get i)),
        ModernAdamTensor.toVec (stateAt (initAdamW setting tensors) i).firstMoment j = 0) ∧
      ∀ j : Fin (Shape.size (ss.get i)),
        ModernAdamTensor.toVec (stateAt (initAdamW setting tensors) i).secondMoment j = 0 := by
  rw [stateAt_initAdamW]
  have h := ModernAdamTensor.adamW_init_toPaper setting.learningRate setting.weightDecay
    setting.beta1 setting.beta2 setting.epsilon (tensors.get i)
  exact ⟨fun j => congrFun (congrArg AdamW.AdamState.firstMoment h) j,
    fun j => congrFun (congrArg AdamW.AdamState.secondMoment h) j⟩

/-- Zero paper velocity at every position of the momentum list, from
`ModernMomentumTensor.init_toPaperState`. -/
theorem initMomentum_paperBuffers (β : ℝ) {ss : List Shape} (tensors : TorchLean.TensorPack ℝ ss)
    (i : Fin ss.length) :
    ∀ j : Fin (Shape.size (ss.get i)),
      ModernAdamTensor.toVec (stateAt (initMomentum β tensors) i).momentumBuffer j = 0 := by
  rw [stateAt_initMomentum]
  exact fun j => congrFun (congrArg AdamW.MomentumState.momentum
    (ModernMomentumTensor.init_toPaperState β (tensors.get i))) j

/-- Coupled Adam: the library-initialized list is the paper's initial state of the trainable
parameters, under every coordinate equivalence `e` of the vector step. -/
theorem initAdam_paperVector (setting : AdamSetting ℝ) {flags : Array Bool} {ss : List Shape}
    (tensors : TorchLean.TensorPack ℝ ss) {n : ℕ} (e : TrainableCoord flags ss ≃ Fin n) :
    adamVector e 0 tensors (initAdam setting tensors) =
      AdamW.initialAdamState (packVector e tensors) := by
  apply paperAdamState_ext
  · rfl
  · rfl
  · funext k
    exact (initAdam_paperMoments setting tensors (e.symm k).1.1).1 (e.symm k).2
  · funext k
    exact (initAdam_paperMoments setting tensors (e.symm k).1.1).2 (e.symm k).2

/-- AdamW: the library-initialized list is the paper's initial state of the trainable parameters,
under every coordinate equivalence `e` of the vector step. -/
theorem initAdamW_paperVector (setting : AdamWSetting ℝ) {flags : Array Bool} {ss : List Shape}
    (tensors : TorchLean.TensorPack ℝ ss) {n : ℕ} (e : TrainableCoord flags ss ≃ Fin n) :
    adamWVector e 0 tensors (initAdamW setting tensors) =
      AdamW.initialAdamState (packVector e tensors) := by
  apply paperAdamState_ext
  · rfl
  · rfl
  · funext k
    exact (initAdamW_paperMoments setting tensors (e.symm k).1.1).1 (e.symm k).2
  · funext k
    exact (initAdamW_paperMoments setting tensors (e.symm k).1.1).2 (e.symm k).2

/-- The momentum methods: the library-initialized list is the trainable parameters with zero paper
velocity, under every coordinate equivalence `e` of the vector step. -/
theorem initMomentum_paperVector (β : ℝ) {flags : Array Bool} {ss : List Shape}
    (tensors : TorchLean.TensorPack ℝ ss) {n : ℕ} (e : TrainableCoord flags ss ≃ Fin n) :
    momentumVector e tensors (initMomentum β tensors) =
      initialMomentumState (packVector e tensors) := by
  apply paperMomentumState_ext
  · rfl
  · funext k
    exact initMomentum_paperBuffers β tensors (e.symm k).1.1 (e.symm k).2

/-! ### The rate write and the trainable vector -/

/-- Coupled Adam: the rate write leaves the paper vector state unchanged. The vector state reads the
supplied counter `t`, the tensors and the two moments; the write copies both moments at every
position (`setAdamRate_at`). No condition on `lr`, `t`, the tensors, the states or `e` is needed. -/
theorem adamVector_setAdamRate {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) (t : ℕ) (tensors : TorchLean.TensorPack ℝ ss) (lr : ℝ)
    (states : StateList (AdamFamily ℝ) ℝ ss) :
    adamVector e t tensors (setAdamRate lr states) = adamVector e t tensors states := by
  apply paperAdamState_ext
  · rfl
  · rfl
  · funext k
    obtain ⟨_, _, _, _, hm, _⟩ := setAdamRate_at lr states (e.symm k).1.1
    exact congrFun (congrArg ModernAdamTensor.toVec hm) (e.symm k).2
  · funext k
    obtain ⟨_, _, _, _, _, hv, _⟩ := setAdamRate_at lr states (e.symm k).1.1
    exact congrFun (congrArg ModernAdamTensor.toVec hv) (e.symm k).2

/-- AdamW: the rate write leaves the paper vector state unchanged. The vector state reads the
supplied counter `t`, the tensors and the two moments; the write copies both moments at every
position (`setAdamWRate_at`). No condition on `lr`, `t`, the tensors, the states or `e` is
needed. -/
theorem adamWVector_setAdamWRate {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) (t : ℕ) (tensors : TorchLean.TensorPack ℝ ss) (lr : ℝ)
    (states : StateList (AdamWFamily ℝ) ℝ ss) :
    adamWVector e t tensors (setAdamWRate lr states) = adamWVector e t tensors states := by
  apply paperAdamState_ext
  · rfl
  · rfl
  · funext k
    obtain ⟨_, _, _, _, _, hm, _⟩ := setAdamWRate_at lr states (e.symm k).1.1
    exact congrFun (congrArg ModernAdamTensor.toVec hm) (e.symm k).2
  · funext k
    obtain ⟨_, _, _, _, _, _, hv, _⟩ := setAdamWRate_at lr states (e.symm k).1.1
    exact congrFun (congrArg ModernAdamTensor.toVec hv) (e.symm k).2

end ModernClassifierOptimizerSetup
