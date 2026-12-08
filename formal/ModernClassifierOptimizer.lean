import ModernClassifierObjective
import ModernAdamTensor
import ModernMomentumTensor
import NN.Runtime.Autograd.Model.Optim

/-!
The designated Adam, AdamW, SGD and SGDW updates applied to the trainable positions of a
shape-indexed state pack, as a pure Lean function over values.

**Representation.** Tensors are a library `TorchLean.TensorPack R ss`; optimizer states are the
library's shape-indexed `Runtime.Autograd.Model.Optim.StateList State R ss`, with the state
families of the library optimizers: `fun _ _ => Optim.Adam.State R` (`AdamFamily`),
`fun _ _ => Optim.AdamW.State R` (`AdamWFamily`) and `Optim.MomentumSGD.State`.
`OptimizerOutput` holds the next tensors and the complete next state list, in the order of `ss`.

**Traversal.** `updateByFlags update flags index` walks the tensors, directions and states
together. The position at `index + k` uses `slotStep`: when `flags[index + k]? = some true` it
calls `update` once on that position's state, tensor and direction and keeps both parts of the
returned `Optim.Step`; otherwise it returns that state and tensor unchanged and does not call
`update`. Flags are read by position, as in `ModernClassifierObjective.maskByFlags`.
`applyTrainable` first requires one flag per position, then runs the traversal from position
zero. The traversal is generic in the per-position operation; the four designated applications
fix it:

- `applyAdam lam`: `Optim.Adam.update state tensor (coupledDirection direction tensor lam)`, where
  `coupledDirection direction tensor lam = addSpec direction (scaleSpec tensor lam)`, the operand
  order of `ModernAdamTensor.coupledInput` (`coupledDirection_real`);
- `applyAdamW`: `Optim.AdamW.update state tensor direction`;
- `applySGD α lam η`: `ModernMomentumTensor.applyPaperSGD α lam η state tensor direction`;
- `applySGDW α lam η`: `ModernMomentumTensor.applyPaperSGDW α lam η state tensor direction`.

Every coefficient is a supplied value of the scalar type, either an argument (`lam`, `α`, `η`) or
a field of a supplied state. Nothing here initializes, resets or rescales a state, chooses a
setting or converts a `Float`.

**Classifier.** `classifierAdam`, `classifierAdamW`, `classifierSGD` and `classifierSGDW` are the
four applications at the software binary32 `ModernClassifierEvaluation.Binary32` on the classifier
state shapes. They read the directions of an `ObjectiveResult` and the actual flags
`ModernShakeClassifier.classifierRequiresGrad`. Their tensor argument `afterObservers` is the
classifier state pack after the separate observer-application stage. It is supplied by the caller:
nothing here executes an observer, relates that pack to the objective's compiled inputs, or
asserts that observers have run.

**Proved here.** Definitional equations of every stage; the positional characterization of the
traversal (`updateByFlags_slot`), hence exact retention of the tensor and the state at every
position whose flag is not `true` (`updateByFlags_frozen`, `applyTrainable_frozen`) and the
designated update at every `true` position (`updateByFlags_trainable`,
`applyTrainable_trainable`); the successful-output characterization
(`applyTrainable_eq_ok_iff`); that pre-masking the directions with the same flags does not change
the output (`updateByFlags_maskByFlags`); and, for a successful objective computation, that each
classifier application succeeds and equals the traversal over the objective's unmasked directions
(`classifier_applyTrainable_success`, `classifierAdam_success`, ...). At exact reals, each
trainable position of each application satisfies the existing per-tensor paper correspondence
(`ModernAdamTensor.adamL2_toPaper`, `ModernAdamTensor.adamW_toPaper`,
`ModernMomentumTensor.applyPaperSGD_toPaperState`, `applyPaperSGDW_toPaperState`) under that
theorem's full hypotheses for the state at that position.

**Scope.** This is a directly designated immutable application. It is not a translation of the
library's mutable `Runtime.Autograd.Model.Optim.Internal.stepStateList`, which updates
`ParamList` storage in `IO` and treats storage aliases. No equality with that procedure, no alias
handling, and no agreement with native, GPU or PyTorch execution is asserted. The binary32
applications are not asserted to compute the exact-real recurrences; the real statements hold
only at `ℝ`. No schedule, sequence of steps, initialization, observer execution or complete
training protocol is constructed here.
-/

namespace ModernClassifierOptimizer

open Spec TorchLean
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierEvaluation (Binary32)

/-! ### Positional reads of a state list -/

/-- The optimizer state at position `i` of a library state list; the analogue of the library's
`TensorPack.get`. -/
def stateAt {State : (α : Type) → [TorchLean.Storage α] → Shape → Type} {R : Type}
    [TorchLean.Storage R] :
    {ss : List Shape} → StateList State R ss → (i : Fin ss.length) → State R (ss.get i)
  | [], .nil, i => nomatch i
  | _ :: _, .cons state _, ⟨0, _⟩ => state
  | _ :: _, .cons _ rest, ⟨Nat.succ i, hi⟩ => stateAt rest ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem stateAt_cons_zero {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    {R : Type} [TorchLean.Storage R] {s : Shape} {ss : List Shape} (state : State R s)
    (states : StateList State R ss) (h : 0 < (s :: ss).length) :
    stateAt (State := State) (R := R) (.cons state states) ⟨0, h⟩ = state :=
  rfl

theorem stateAt_cons_succ {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    {R : Type} [TorchLean.Storage R] {s : Shape} {ss : List Shape} (state : State R s)
    (states : StateList State R ss) (i : Nat) (h : Nat.succ i < (s :: ss).length) :
    stateAt (State := State) (R := R) (.cons state states) ⟨Nat.succ i, h⟩ =
      stateAt states ⟨i, Nat.lt_of_succ_lt_succ h⟩ :=
  rfl

/-! ### One application over a shape list -/

/-- The next tensors and the complete next optimizer state list, both in the order of `ss`. -/
structure OptimizerOutput (State : (α : Type) → [TorchLean.Storage α] → Shape → Type)
    (R : Type) [TorchLean.Storage R] (ss : List Shape) where
  /-- The next parameter and buffer tensors. -/
  tensors : TorchLean.TensorPack R ss
  /-- The next optimizer state of every position, updated or retained. -/
  optimizerStates : StateList State R ss

/-- One position. When the flag at `index` is `true`, the designated update of the position's
state, tensor and direction, called once. Otherwise the position's state and tensor, retained
exactly; the update is not called and the direction is not read. -/
def slotStep {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) (index : Nat) {s : Shape} (state : State R s)
    (tensor direction : TorchLean.Tensor R s) : Optim.Step R s (State R s) :=
  if flags[index]? = some true then update state tensor direction
  else { optimizerState := state, parameters := tensor }

theorem slotStep_of_trainable {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) (index : Nat) {s : Shape} (state : State R s)
    (tensor direction : TorchLean.Tensor R s) (trainable : flags[index]? = some true) :
    slotStep update flags index state tensor direction = update state tensor direction := by
  first
    | exact ite_eq_left trainable
    | (unfold slotStep; exact ite_eq_left trainable)
    | simp [slotStep, trainable]

theorem slotStep_of_frozen {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) (index : Nat) {s : Shape} (state : State R s)
    (tensor direction : TorchLean.Tensor R s) (frozen : flags[index]? ≠ some true) :
    slotStep update flags index state tensor direction =
      { optimizerState := state, parameters := tensor } := by
  first
    | exact ite_eq_right frozen
    | (unfold slotStep; exact ite_eq_right frozen)
    | simp [slotStep, frozen]

/-- The positional traversal: position `index + k` of the result is `slotStep` at flag position
`index + k` on the state, tensor and direction at position `k`. -/
def updateByFlags {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) :
    {ss : List Shape} → Nat → TorchLean.TensorPack R ss → TorchLean.TensorPack R ss →
      StateList State R ss → OptimizerOutput State R ss
  | [], _, .nil, .nil, .nil => { tensors := .nil, optimizerStates := .nil }
  | _ :: _, index, .cons tensor tensors, .cons direction directions, .cons state states =>
      let slot := slotStep update flags index state tensor direction
      let rest := updateByFlags update flags (index + 1) tensors directions states
      { tensors := .cons slot.parameters rest.tensors
        optimizerStates := .cons slot.optimizerState rest.optimizerStates }

theorem updateByFlags_nil {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) (index : Nat) :
    updateByFlags update flags index (TorchLean.TensorPack.nil (α := R))
        (TorchLean.TensorPack.nil (α := R)) .nil =
      { tensors := .nil, optimizerStates := .nil } :=
  rfl

theorem updateByFlags_cons {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) (index : Nat) {s : Shape} {ss : List Shape}
    (tensor direction : TorchLean.Tensor R s) (tensors directions : TorchLean.TensorPack R ss)
    (state : State R s) (states : StateList State R ss) :
    updateByFlags update flags index (.cons tensor tensors) (.cons direction directions)
        (.cons state states) =
      { tensors :=
          .cons (slotStep update flags index state tensor direction).parameters
            (updateByFlags update flags (index + 1) tensors directions states).tensors
        optimizerStates :=
          .cons (slotStep update flags index state tensor direction).optimizerState
            (updateByFlags update flags (index + 1) tensors directions states).optimizerStates } :=
  rfl

/-- Position `i` of the result is `slotStep` at flag position `index + i`, applied to the state,
tensor and direction at position `i`. -/
theorem updateByFlags_slot {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) :
    {ss : List Shape} → (index : Nat) → (tensors directions : TorchLean.TensorPack R ss) →
      (states : StateList State R ss) → (i : Nat) → (hi : i < ss.length) →
      (updateByFlags update flags index tensors directions states).tensors.get ⟨i, hi⟩ =
          (slotStep update flags (index + i) (stateAt states ⟨i, hi⟩) (tensors.get ⟨i, hi⟩)
            (directions.get ⟨i, hi⟩)).parameters ∧
        stateAt (updateByFlags update flags index tensors directions states).optimizerStates
            ⟨i, hi⟩ =
          (slotStep update flags (index + i) (stateAt states ⟨i, hi⟩) (tensors.get ⟨i, hi⟩)
            (directions.get ⟨i, hi⟩)).optimizerState
  | [], _, .nil, .nil, .nil, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, .cons _ _, .cons _ _, .cons _ _, 0, _ => ⟨rfl, rfl⟩
  | _ :: _, index, .cons _ tensors, .cons _ directions, .cons _ states, i + 1, hi => by
      have rest := updateByFlags_slot update flags (index + 1) tensors directions states i
        (Nat.lt_of_succ_lt_succ hi)
      rw [show index + 1 + i = index + (i + 1) by omega] at rest
      exact rest

/-- Every position whose flag is not `true` keeps its tensor and its optimizer state exactly. -/
theorem updateByFlags_frozen {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) {ss : List Shape} (index : Nat)
    (tensors directions : TorchLean.TensorPack R ss) (states : StateList State R ss)
    (i : Nat) (hi : i < ss.length) (frozen : flags[index + i]? ≠ some true) :
    (updateByFlags update flags index tensors directions states).tensors.get ⟨i, hi⟩ =
        tensors.get ⟨i, hi⟩ ∧
      stateAt (updateByFlags update flags index tensors directions states).optimizerStates
          ⟨i, hi⟩ =
        stateAt states ⟨i, hi⟩ := by
  obtain ⟨htensor, hstate⟩ :=
    updateByFlags_slot update flags index tensors directions states i hi
  have hslot := slotStep_of_frozen update flags (index + i) (stateAt states ⟨i, hi⟩)
    (tensors.get ⟨i, hi⟩) (directions.get ⟨i, hi⟩) frozen
  exact ⟨htensor.trans (congrArg Optim.Step.parameters hslot),
    hstate.trans (congrArg Optim.Step.optimizerState hslot)⟩

/-- Every position whose flag is `true` is the designated update of its own state, tensor and
direction. -/
theorem updateByFlags_trainable {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) {ss : List Shape} (index : Nat)
    (tensors directions : TorchLean.TensorPack R ss) (states : StateList State R ss)
    (i : Nat) (hi : i < ss.length) (trainable : flags[index + i]? = some true) :
    (updateByFlags update flags index tensors directions states).tensors.get ⟨i, hi⟩ =
        (update (stateAt states ⟨i, hi⟩) (tensors.get ⟨i, hi⟩)
          (directions.get ⟨i, hi⟩)).parameters ∧
      stateAt (updateByFlags update flags index tensors directions states).optimizerStates
          ⟨i, hi⟩ =
        (update (stateAt states ⟨i, hi⟩) (tensors.get ⟨i, hi⟩)
          (directions.get ⟨i, hi⟩)).optimizerState := by
  obtain ⟨htensor, hstate⟩ :=
    updateByFlags_slot update flags index tensors directions states i hi
  have hslot := slotStep_of_trainable update flags (index + i) (stateAt states ⟨i, hi⟩)
    (tensors.get ⟨i, hi⟩) (directions.get ⟨i, hi⟩) trainable
  exact ⟨htensor.trans (congrArg Optim.Step.parameters hslot),
    hstate.trans (congrArg Optim.Step.optimizerState hslot)⟩

/-- The traversal never reads the direction of a position whose flag is not `true`: replacing
the directions by their positional mask with the same flags gives the same output. -/
theorem updateByFlags_maskByFlags {R : Type} [TorchLean.Storage R] [Zero R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) :
    {ss : List Shape} → (index : Nat) → (tensors directions : TorchLean.TensorPack R ss) →
      (states : StateList State R ss) →
      updateByFlags update flags index tensors
          (ModernClassifierObjective.maskByFlags flags index directions) states =
        updateByFlags update flags index tensors directions states
  | [], _, .nil, .nil, .nil => rfl
  | _ :: _, index, .cons tensor tensors, .cons direction directions, .cons state states => by
      have rest := updateByFlags_maskByFlags update flags (index + 1) tensors directions states
      rw [ModernClassifierObjective.maskByFlags_cons, updateByFlags_cons, updateByFlags_cons,
        rest]
      by_cases trainable : flags[index]? = some true
      · rw [ite_eq_left trainable]
      · first
          | (rw [slotStep_of_frozen update flags index state tensor _ trainable,
              slotStep_of_frozen update flags index state tensor _ trainable]; done)
          | simp only [slotStep_of_frozen update flags index state tensor _ trainable]
          | simp [slotStep, trainable]

/-! ### Flag-count validation -/

/-- The application: one flag per position is required, then the traversal from position zero. -/
def applyTrainable {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) {ss : List Shape} (tensors directions : TorchLean.TensorPack R ss)
    (states : StateList State R ss) : Except String (OptimizerOutput State R ss) :=
  if flags.size = ss.length then
    .ok (updateByFlags update flags 0 tensors directions states)
  else
    .error s!"optimizer: expected {ss.length} requiresGrad flags, got {flags.size}"

theorem applyTrainable_of_size {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) {ss : List Shape} (tensors directions : TorchLean.TensorPack R ss)
    (states : StateList State R ss) (hsize : flags.size = ss.length) :
    applyTrainable update flags tensors directions states =
      .ok (updateByFlags update flags 0 tensors directions states) := by
  first
    | exact ite_eq_left hsize
    | (unfold applyTrainable; exact ite_eq_left hsize)
    | simp [applyTrainable, hsize]

theorem applyTrainable_of_size_ne {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) {ss : List Shape} (tensors directions : TorchLean.TensorPack R ss)
    (states : StateList State R ss) (hsize : flags.size ≠ ss.length) :
    applyTrainable update flags tensors directions states =
      .error s!"optimizer: expected {ss.length} requiresGrad flags, got {flags.size}" := by
  first
    | exact ite_eq_right hsize
    | (unfold applyTrainable; exact ite_eq_right hsize)
    | simp [applyTrainable, hsize]

/-- A successful application had one flag per position and is the traversal from position
zero. -/
theorem applyTrainable_ok {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) {ss : List Shape} (tensors directions : TorchLean.TensorPack R ss)
    (states : StateList State R ss) (output : OptimizerOutput State R ss)
    (applied : applyTrainable update flags tensors directions states = .ok output) :
    flags.size = ss.length ∧ output = updateByFlags update flags 0 tensors directions states := by
  by_cases hsize : flags.size = ss.length
  · rw [applyTrainable_of_size update flags tensors directions states hsize] at applied
    exact ⟨hsize, (Except.ok.inj applied).symm⟩
  · rw [applyTrainable_of_size_ne update flags tensors directions states hsize] at applied
    cases applied

/-- Successful-output characterization. -/
theorem applyTrainable_eq_ok_iff {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) {ss : List Shape} (tensors directions : TorchLean.TensorPack R ss)
    (states : StateList State R ss) (output : OptimizerOutput State R ss) :
    applyTrainable update flags tensors directions states = .ok output ↔
      flags.size = ss.length ∧ output = updateByFlags update flags 0 tensors directions states := by
  constructor
  · exact applyTrainable_ok update flags tensors directions states output
  · rintro ⟨hsize, rfl⟩
    exact applyTrainable_of_size update flags tensors directions states hsize

/-- After a successful application, every position whose flag is not `true` keeps its tensor
and its optimizer state exactly. -/
theorem applyTrainable_frozen {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) {ss : List Shape} (tensors directions : TorchLean.TensorPack R ss)
    (states : StateList State R ss) (output : OptimizerOutput State R ss)
    (applied : applyTrainable update flags tensors directions states = .ok output)
    (i : Nat) (hi : i < ss.length) (frozen : flags[i]? ≠ some true) :
    output.tensors.get ⟨i, hi⟩ = tensors.get ⟨i, hi⟩ ∧
      stateAt output.optimizerStates ⟨i, hi⟩ = stateAt states ⟨i, hi⟩ := by
  obtain ⟨_, rfl⟩ := applyTrainable_ok update flags tensors directions states output applied
  exact updateByFlags_frozen update flags 0 tensors directions states i hi
    (by rwa [Nat.zero_add])

/-- After a successful application, every position whose flag is `true` is the designated update
of its own state, tensor and direction. -/
theorem applyTrainable_trainable {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) {ss : List Shape} (tensors directions : TorchLean.TensorPack R ss)
    (states : StateList State R ss) (output : OptimizerOutput State R ss)
    (applied : applyTrainable update flags tensors directions states = .ok output)
    (i : Nat) (hi : i < ss.length) (trainable : flags[i]? = some true) :
    output.tensors.get ⟨i, hi⟩ =
        (update (stateAt states ⟨i, hi⟩) (tensors.get ⟨i, hi⟩)
          (directions.get ⟨i, hi⟩)).parameters ∧
      stateAt output.optimizerStates ⟨i, hi⟩ =
        (update (stateAt states ⟨i, hi⟩) (tensors.get ⟨i, hi⟩)
          (directions.get ⟨i, hi⟩)).optimizerState := by
  obtain ⟨_, rfl⟩ := applyTrainable_ok update flags tensors directions states output applied
  exact updateByFlags_trainable update flags 0 tensors directions states i hi
    (by rwa [Nat.zero_add])

/-! ### The designated per-position operations -/

/-- The library's Adam state family, as in `Runtime.Autograd.Model.Optim.adam`. -/
abbrev AdamFamily (R : Type) [TorchLean.Storage R] [Context R] :
    (α : Type) → [TorchLean.Storage α] → Shape → Type :=
  fun _ _ => Optim.Adam.State R

/-- The library's AdamW state family, as in `Runtime.Autograd.Model.Optim.adamw`. -/
abbrev AdamWFamily (R : Type) [TorchLean.Storage R] [Context R] :
    (α : Type) → [TorchLean.Storage α] → Shape → Type :=
  fun _ _ => Optim.AdamW.State R

/-- The coupled-L2 input of the Adam call: the direction plus the tensor scaled on the right by
`lam`, in the operand order of `ModernAdamTensor.coupledInput`. -/
def coupledDirection {R : Type} [TorchLean.Storage R] [Add R] [Mul R] {s : Shape}
    (direction tensor : TorchLean.Tensor R s) (lam : R) : TorchLean.Tensor R s :=
  TorchLean.Tensor.addSpec direction (TorchLean.Tensor.scaleSpec tensor lam)

/-- At exact reals the coupled input is `ModernAdamTensor.coupledInput`, operand for operand. -/
theorem coupledDirection_real {s : Shape} (direction tensor : TorchLean.Tensor ℝ s) (lam : ℝ) :
    coupledDirection direction tensor lam = ModernAdamTensor.coupledInput direction tensor lam :=
  rfl

/-- Coupled-L2 Adam on one position: the library's `Optim.Adam.update` on the state and tensor,
with the coupled input formed from this position's direction and tensor. -/
def adamCoupledStep {R : Type} [TorchLean.Storage R] [Context R]
    [DecidableRel ((· > ·) : R → R → Prop)] (lam : R) {s : Shape}
    (state : Optim.Adam.State R s) (tensor direction : TorchLean.Tensor R s) :
    Optim.Step R s (Optim.Adam.State R s) :=
  Optim.Adam.update state tensor (coupledDirection direction tensor lam)

/-- AdamW on one position: the library's `Optim.AdamW.update`. -/
def adamWStep {R : Type} [TorchLean.Storage R] [Context R]
    [DecidableRel ((· > ·) : R → R → Prop)] {s : Shape}
    (state : Optim.AdamW.State R s) (tensor direction : TorchLean.Tensor R s) :
    Optim.Step R s (Optim.AdamW.State R s) :=
  Optim.AdamW.update state tensor direction

/-- Coupled SGD on one position: `ModernMomentumTensor.applyPaperSGD`. -/
def sgdStep {R : Type} [TorchLean.Storage R] [Context R] (α lam η : R) {s : Shape}
    (state : Optim.MomentumSGD.State R s) (tensor direction : TorchLean.Tensor R s) :
    Optim.Step R s (Optim.MomentumSGD.State R s) :=
  ModernMomentumTensor.applyPaperSGD α lam η state tensor direction

/-- Decoupled SGDW on one position: `ModernMomentumTensor.applyPaperSGDW`. -/
def sgdwStep {R : Type} [TorchLean.Storage R] [Context R] (α lam η : R) {s : Shape}
    (state : Optim.MomentumSGD.State R s) (tensor direction : TorchLean.Tensor R s) :
    Optim.Step R s (Optim.MomentumSGD.State R s) :=
  ModernMomentumTensor.applyPaperSGDW α lam η state tensor direction

/-! ### The four designated applications -/

/-- Coupled-L2 Adam on the positions flagged `true`. -/
def applyAdam {R : Type} [TorchLean.Storage R] [Context R]
    [DecidableRel ((· > ·) : R → R → Prop)] (lam : R) (flags : Array Bool) {ss : List Shape}
    (tensors directions : TorchLean.TensorPack R ss) (states : StateList (AdamFamily R) R ss) :
    Except String (OptimizerOutput (AdamFamily R) R ss) :=
  applyTrainable (State := AdamFamily R) (adamCoupledStep lam) flags tensors directions states

/-- AdamW on the positions flagged `true`. -/
def applyAdamW {R : Type} [TorchLean.Storage R] [Context R]
    [DecidableRel ((· > ·) : R → R → Prop)] (flags : Array Bool) {ss : List Shape}
    (tensors directions : TorchLean.TensorPack R ss) (states : StateList (AdamWFamily R) R ss) :
    Except String (OptimizerOutput (AdamWFamily R) R ss) :=
  applyTrainable (State := AdamWFamily R) adamWStep flags tensors directions states

/-- Coupled SGD with momentum on the positions flagged `true`. -/
def applySGD {R : Type} [TorchLean.Storage R] [Context R] (α lam η : R) (flags : Array Bool)
    {ss : List Shape} (tensors directions : TorchLean.TensorPack R ss)
    (states : StateList Optim.MomentumSGD.State R ss) :
    Except String (OptimizerOutput Optim.MomentumSGD.State R ss) :=
  applyTrainable (State := Optim.MomentumSGD.State) (sgdStep α lam η) flags tensors directions
    states

/-- Decoupled SGDW with momentum on the positions flagged `true`. -/
def applySGDW {R : Type} [TorchLean.Storage R] [Context R] (α lam η : R) (flags : Array Bool)
    {ss : List Shape} (tensors directions : TorchLean.TensorPack R ss)
    (states : StateList Optim.MomentumSGD.State R ss) :
    Except String (OptimizerOutput Optim.MomentumSGD.State R ss) :=
  applyTrainable (State := Optim.MomentumSGD.State) (sgdwStep α lam η) flags tensors directions
    states

/-! ### Exact-real correspondence at each trainable position -/

/-- Coupled Adam: at a trainable position, `ModernAdamTensor.adamL2_toPaper` with its full
hypotheses for the state at that position. -/
theorem applyAdam_trainable_toPaper {ss : List Shape} (lam : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamFamily ℝ) ℝ ss)
    (applied : applyAdam lam flags tensors directions states = .ok output)
    (i : Nat) (hi : i < ss.length) (trainable : flags[i]? = some true)
    (c : AdamW.AdamConfig) (eta : ℝ)
    (hb1 : (stateAt states ⟨i, hi⟩).beta1 = c.beta1)
    (hb2 : (stateAt states ⟨i, hi⟩).beta2 = c.beta2)
    (hepsilon : (stateAt states ⟨i, hi⟩).epsilon = c.epsilon)
    (hlr : (stateAt states ⟨i, hi⟩).learningRate = eta * c.learningRate)
    (hlam : lam = c.regularization) :
    ModernAdamTensor.toPaperAdam (stateAt output.optimizerStates ⟨i, hi⟩)
        (output.tensors.get ⟨i, hi⟩) =
      AdamW.adamL2Step c eta
        (ModernAdamTensor.toPaperAdam (stateAt states ⟨i, hi⟩) (tensors.get ⟨i, hi⟩))
        (ModernAdamTensor.toVec (directions.get ⟨i, hi⟩)) := by
  obtain ⟨htensor, hstate⟩ :=
    applyTrainable_trainable _ flags tensors directions states output applied i hi trainable
  rw [htensor, hstate]
  exact ModernAdamTensor.adamL2_toPaper c eta lam (stateAt states ⟨i, hi⟩)
    (tensors.get ⟨i, hi⟩) (directions.get ⟨i, hi⟩) hb1 hb2 hepsilon hlr hlam

/-- AdamW: at a trainable position, `ModernAdamTensor.adamW_toPaper` with its full hypotheses for
the state at that position. -/
theorem applyAdamW_trainable_toPaper {ss : List Shape} (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss) (states : StateList (AdamWFamily ℝ) ℝ ss)
    (output : OptimizerOutput (AdamWFamily ℝ) ℝ ss)
    (applied : applyAdamW flags tensors directions states = .ok output)
    (i : Nat) (hi : i < ss.length) (trainable : flags[i]? = some true)
    (c : AdamW.AdamConfig) (eta : ℝ)
    (hb1 : (stateAt states ⟨i, hi⟩).beta1 = c.beta1)
    (hb2 : (stateAt states ⟨i, hi⟩).beta2 = c.beta2)
    (hepsilon : (stateAt states ⟨i, hi⟩).epsilon = c.epsilon)
    (hlr : (stateAt states ⟨i, hi⟩).learningRate = eta * c.learningRate)
    (hdecay : (stateAt states ⟨i, hi⟩).learningRate * (stateAt states ⟨i, hi⟩).weightDecay =
      eta * c.regularization) :
    ModernAdamTensor.toPaperAdamW (stateAt output.optimizerStates ⟨i, hi⟩)
        (output.tensors.get ⟨i, hi⟩) =
      AdamW.adamWStep c eta
        (ModernAdamTensor.toPaperAdamW (stateAt states ⟨i, hi⟩) (tensors.get ⟨i, hi⟩))
        (ModernAdamTensor.toVec (directions.get ⟨i, hi⟩)) := by
  obtain ⟨htensor, hstate⟩ :=
    applyTrainable_trainable _ flags tensors directions states output applied i hi trainable
  rw [htensor, hstate]
  exact ModernAdamTensor.adamW_toPaper c eta (stateAt states ⟨i, hi⟩) (tensors.get ⟨i, hi⟩)
    (directions.get ⟨i, hi⟩) hb1 hb2 hepsilon hlr hdecay

/-- Coupled SGD: at a trainable position, `ModernMomentumTensor.applyPaperSGD_toPaperState` with
its full hypotheses for the state at that position. -/
theorem applySGD_trainable_toPaper {ss : List Shape} (α β lam η : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss)
    (states : StateList Optim.MomentumSGD.State ℝ ss)
    (output : OptimizerOutput Optim.MomentumSGD.State ℝ ss)
    (applied : applySGD α lam η flags tensors directions states = .ok output)
    (i : Nat) (hi : i < ss.length) (trainable : flags[i]? = some true)
    (hRate : (stateAt states ⟨i, hi⟩).learningRate = 1)
    (hMomentum : (stateAt states ⟨i, hi⟩).momentum = β) :
    ModernMomentumTensor.toPaperState (stateAt output.optimizerStates ⟨i, hi⟩)
        (output.tensors.get ⟨i, hi⟩) =
      AdamW.paperSGDStep α β lam η
        (ModernMomentumTensor.toPaperState (stateAt states ⟨i, hi⟩) (tensors.get ⟨i, hi⟩))
        (ModernMomentumTensor.toVec (directions.get ⟨i, hi⟩)) := by
  obtain ⟨htensor, hstate⟩ :=
    applyTrainable_trainable _ flags tensors directions states output applied i hi trainable
  rw [htensor, hstate]
  exact ModernMomentumTensor.applyPaperSGD_toPaperState α β lam η (stateAt states ⟨i, hi⟩)
    (tensors.get ⟨i, hi⟩) (directions.get ⟨i, hi⟩) hRate hMomentum

/-- Decoupled SGDW: at a trainable position,
`ModernMomentumTensor.applyPaperSGDW_toPaperState` with its full hypotheses for the state at that
position. -/
theorem applySGDW_trainable_toPaper {ss : List Shape} (α β lam η : ℝ) (flags : Array Bool)
    (tensors directions : TorchLean.TensorPack ℝ ss)
    (states : StateList Optim.MomentumSGD.State ℝ ss)
    (output : OptimizerOutput Optim.MomentumSGD.State ℝ ss)
    (applied : applySGDW α lam η flags tensors directions states = .ok output)
    (i : Nat) (hi : i < ss.length) (trainable : flags[i]? = some true)
    (hRate : (stateAt states ⟨i, hi⟩).learningRate = 1)
    (hMomentum : (stateAt states ⟨i, hi⟩).momentum = β) :
    ModernMomentumTensor.toPaperState (stateAt output.optimizerStates ⟨i, hi⟩)
        (output.tensors.get ⟨i, hi⟩) =
      AdamW.paperSGDWStep α β lam η
        (ModernMomentumTensor.toPaperState (stateAt states ⟨i, hi⟩) (tensors.get ⟨i, hi⟩))
        (ModernMomentumTensor.toVec (directions.get ⟨i, hi⟩)) := by
  obtain ⟨htensor, hstate⟩ :=
    applyTrainable_trainable _ flags tensors directions states output applied i hi trainable
  rw [htensor, hstate]
  exact ModernMomentumTensor.applyPaperSGDW_toPaperState α β lam η (stateAt states ⟨i, hi⟩)
    (tensors.get ⟨i, hi⟩) (directions.get ⟨i, hi⟩) hRate hMomentum

/-! ### The classifier applications at binary32 -/

/-- Coupled-L2 Adam on the classifier: the objective's directions, the actual
`classifierRequiresGrad` flags, and the supplied pack after the observer stage. -/
def classifierAdam (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    {Δ : Type} (lam : Binary32) (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    Except String (OptimizerOutput (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :=
  applyAdam lam (ModernShakeClassifier.classifierRequiresGrad B hB cfg) afterObservers
    objective.directions states

/-- AdamW on the classifier. -/
def classifierAdamW (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    {Δ : Type} (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    Except String (OptimizerOutput (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :=
  applyAdamW (ModernShakeClassifier.classifierRequiresGrad B hB cfg) afterObservers
    objective.directions states

/-- Coupled SGD with momentum on the classifier. -/
def classifierSGD (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    {Δ : Type} (α lam η : Binary32)
    (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    Except String (OptimizerOutput Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :=
  applySGD α lam η (ModernShakeClassifier.classifierRequiresGrad B hB cfg) afterObservers
    objective.directions states

/-- Decoupled SGDW with momentum on the classifier. -/
def classifierSGDW (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    {Δ : Type} (α lam η : Binary32)
    (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    Except String (OptimizerOutput Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :=
  applySGDW α lam η (ModernShakeClassifier.classifierRequiresGrad B hB cfg) afterObservers
    objective.directions states

/-! ### Link to the objective's directions -/

/-- A successful objective computation had one flag per classifier position, and its directions
are the positional mask of its unmasked directions (`lossAndDirections_success`,
`retainTrainable_ok`). -/
theorem objective_directions {Δ : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (ModernClassifierObjective.imageShape B))
    (labels : Fin B → Fin 10) (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (success : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .ok objective) :
    (ModernShakeClassifier.classifierRequiresGrad B hB cfg).size =
        (ModernShakeClassifier.classifierShapes B hB cfg).length ∧
      objective.directions =
        ModernClassifierObjective.maskByFlags
          (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0
          objective.reverseDirections := by
  obtain ⟨_, _, _, _, _, _, _, _, _, masked⟩ :=
    ModernClassifierObjective.lossAndDirections_success B hB cfg sel env state images labels
      objective success
  exact ModernClassifierObjective.retainTrainable_ok _ objective.reverseDirections
    objective.directions masked

/-- For a successful objective computation, the flag-gated application of any per-position
operation to the objective's directions succeeds, and equals the traversal over the objective's
unmasked directions: each trainable position receives its own reverse direction, and no position
flagged `false` is changed. -/
theorem classifier_applyTrainable_success {Δ : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (ModernClassifierObjective.imageShape B))
    (labels : Fin B → Fin 10) (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (success : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .ok objective)
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State Binary32 s → TorchLean.Tensor Binary32 s →
      TorchLean.Tensor Binary32 s → Optim.Step Binary32 s (State Binary32 s))
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList State Binary32 (ModernShakeClassifier.classifierShapes B hB cfg)) :
    applyTrainable update (ModernShakeClassifier.classifierRequiresGrad B hB cfg) afterObservers
        objective.directions states =
      .ok (updateByFlags update (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0
        afterObservers objective.reverseDirections states) := by
  obtain ⟨hsize, hmask⟩ :=
    objective_directions B hB cfg sel env state images labels objective success
  rw [applyTrainable_of_size update _ afterObservers objective.directions states hsize, hmask,
    updateByFlags_maskByFlags]

theorem classifierAdam_eq (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    {Δ : Type} (lam : Binary32) (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    classifierAdam B hB cfg lam objective afterObservers states =
      applyTrainable (State := AdamFamily Binary32) (adamCoupledStep lam)
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) afterObservers
        objective.directions states :=
  rfl

theorem classifierAdamW_eq (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    {Δ : Type} (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    classifierAdamW B hB cfg objective afterObservers states =
      applyTrainable (State := AdamWFamily Binary32) adamWStep
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) afterObservers
        objective.directions states :=
  rfl

theorem classifierSGD_eq (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    {Δ : Type} (α lam η : Binary32)
    (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    classifierSGD B hB cfg α lam η objective afterObservers states =
      applyTrainable (State := Optim.MomentumSGD.State) (sgdStep α lam η)
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) afterObservers
        objective.directions states :=
  rfl

theorem classifierSGDW_eq (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    {Δ : Type} (α lam η : Binary32)
    (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    classifierSGDW B hB cfg α lam η objective afterObservers states =
      applyTrainable (State := Optim.MomentumSGD.State) (sgdwStep α lam η)
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) afterObservers
        objective.directions states :=
  rfl

theorem classifierAdam_success {Δ : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (ModernClassifierObjective.imageShape B))
    (labels : Fin B → Fin 10) (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (success : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .ok objective)
    (lam : Binary32)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    classifierAdam B hB cfg lam objective afterObservers states =
      .ok (updateByFlags (State := AdamFamily Binary32) (adamCoupledStep lam)
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0 afterObservers
        objective.reverseDirections states) :=
  (classifierAdam_eq B hB cfg lam objective afterObservers states).trans
    (classifier_applyTrainable_success B hB cfg sel env state images labels objective success
      (State := AdamFamily Binary32) (adamCoupledStep lam) afterObservers states)

theorem classifierAdamW_success {Δ : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (ModernClassifierObjective.imageShape B))
    (labels : Fin B → Fin 10) (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (success : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .ok objective)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    classifierAdamW B hB cfg objective afterObservers states =
      .ok (updateByFlags (State := AdamWFamily Binary32) adamWStep
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0 afterObservers
        objective.reverseDirections states) :=
  (classifierAdamW_eq B hB cfg objective afterObservers states).trans
    (classifier_applyTrainable_success B hB cfg sel env state images labels objective success
      (State := AdamWFamily Binary32) adamWStep afterObservers states)

theorem classifierSGD_success {Δ : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (ModernClassifierObjective.imageShape B))
    (labels : Fin B → Fin 10) (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (success : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .ok objective)
    (α lam η : Binary32)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    classifierSGD B hB cfg α lam η objective afterObservers states =
      .ok (updateByFlags (State := Optim.MomentumSGD.State) (sgdStep α lam η)
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0 afterObservers
        objective.reverseDirections states) :=
  (classifierSGD_eq B hB cfg α lam η objective afterObservers states).trans
    (classifier_applyTrainable_success B hB cfg sel env state images labels objective success
      (State := Optim.MomentumSGD.State) (sgdStep α lam η) afterObservers states)

theorem classifierSGDW_success {Δ : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (ModernClassifierObjective.imageShape B))
    (labels : Fin B → Fin 10) (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (success : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .ok objective)
    (α lam η : Binary32)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    classifierSGDW B hB cfg α lam η objective afterObservers states =
      .ok (updateByFlags (State := Optim.MomentumSGD.State) (sgdwStep α lam η)
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0 afterObservers
        objective.reverseDirections states) :=
  (classifierSGDW_eq B hB cfg α lam η objective afterObservers states).trans
    (classifier_applyTrainable_success B hB cfg sel env state images labels objective success
      (State := Optim.MomentumSGD.State) (sgdwStep α lam η) afterObservers states)

end ModernClassifierOptimizer
