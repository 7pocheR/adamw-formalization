import ModernClassifierOptimizer
import ModernShakeClassifierChecks

/-!
Checks for `ModernClassifierOptimizer`. Every check runs the implemented traversal
`updateByFlags` or one of the designated applications built on it. No classifier execution, no
binary32 arithmetic result and no observer execution is asserted.

- **True and false positions at binary32.** On two positions of shape `[1]` with flags
  `#[true, false]`, each of the four applications returns exactly: at position 0 the actual
  library or adapter call on that position's state, tensor and direction (`Optim.Adam.update` with
  the coupled input, `Optim.AdamW.update`, `ModernMomentumTensor.applyPaperSGD`,
  `applyPaperSGDW`); at position 1 the input tensor and the input state, unchanged.
- **Flag count.** One flag or three flags for two positions are rejected.
- **Masking alone does not preserve.** Updating every position with the objective's masked
  directions (`ModernClassifierObjective.maskByFlags`), instead of gating by the flags:
  at binary32 the frozen position's AdamW step counter advances from 0 to 1, so its state changes;
  at exact reals, nonzero decoupled decay moves the frozen tensor from 2 to 1, and an old momentum
  buffer `1` with momentum `1/2` becomes `1/2`. The flag-gated traversal keeps the tensor `2`,
  the buffer `1` and the counter 0.
- **Classifier.** With `ModernShakeClassifierChecks.classifier_flags_size` the AdamW classifier
  application passes its count check for every objective result. Position 4, the stem
  normalization running mean `[16]` (`ModernShakeClassifierChecks.stem_state_flags`), has flag
  `false`, so the AdamW and SGDW classifier applications return the supplied tensor and state at
  that position unchanged. These two checks restate the success hypothesis through the
  definitional equations `classifierAdamW_eq` and `classifierSGDW_eq` and then apply the generic
  `applyTrainable_frozen` with every argument explicit; `stem_mean_frozen` supplies the flag
  fact from `stem_mean_flag`. Their proofs unfold no classifier wrapper and are designed not to
  evaluate the concrete flag array.
-/

noncomputable section

namespace ModernClassifierOptimizerChecks

open Spec TorchLean
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierEvaluation (Binary32 binary32Half)
open ModernClassifierObjective (binary32One)
open ModernClassifierOptimizer

/-- Position 1 of a two-position shape list. -/
private theorem one_lt_two : 1 < ([[1], [1]] : List Shape).length := by
  decide

/-! ### Binary32 fixtures: two positions of shape `[1]` -/

private def tensor0 : TorchLean.Tensor Binary32 [1] := TorchLean.Tensor.full [1] binary32One
private def tensor1 : TorchLean.Tensor Binary32 [1] := TorchLean.Tensor.full [1] binary32Half
private def direction0 : TorchLean.Tensor Binary32 [1] := TorchLean.Tensor.full [1] binary32Half
private def direction1 : TorchLean.Tensor Binary32 [1] := TorchLean.Tensor.full [1] binary32One

private def tensors32 : TorchLean.TensorPack Binary32 [[1], [1]] :=
  .cons tensor0 (.cons tensor1 .nil)

private def directions32 : TorchLean.TensorPack Binary32 [[1], [1]] :=
  .cons direction0 (.cons direction1 .nil)

/-- Library initializer: rate, betas one-half, epsilon one. -/
private def adamState0 : Optim.Adam.State Binary32 [1] :=
  Optim.Adam.init binary32Half binary32Half binary32Half binary32One tensor0

private def adamState1 : Optim.Adam.State Binary32 [1] :=
  Optim.Adam.init binary32Half binary32Half binary32Half binary32One tensor1

private def adamStates32 : StateList (AdamFamily Binary32) Binary32 [[1], [1]] :=
  .cons adamState0 (.cons adamState1 .nil)

/-- Library initializer: rate, decay and betas one-half, epsilon one. -/
private def adamWState0 : Optim.AdamW.State Binary32 [1] :=
  Optim.AdamW.init binary32Half binary32Half binary32Half binary32Half binary32One tensor0

private def adamWState1 : Optim.AdamW.State Binary32 [1] :=
  Optim.AdamW.init binary32Half binary32Half binary32Half binary32Half binary32One tensor1

private def adamWStates32 : StateList (AdamWFamily Binary32) Binary32 [[1], [1]] :=
  .cons adamWState0 (.cons adamWState1 .nil)

/-- Library initializer: rate one, momentum one-half, zero buffer. -/
private def sgdState0 : Optim.MomentumSGD.State Binary32 [1] :=
  Optim.MomentumSGD.init binary32One binary32Half tensor0

private def sgdState1 : Optim.MomentumSGD.State Binary32 [1] :=
  Optim.MomentumSGD.init binary32One binary32Half tensor1

private def sgdStates32 : StateList Optim.MomentumSGD.State Binary32 [[1], [1]] :=
  .cons sgdState0 (.cons sgdState1 .nil)

/-! ### True and false positions: the exact output of each application -/

theorem adam_slots_check :
    applyAdam binary32Half #[true, false] tensors32 directions32 adamStates32 =
      .ok
        { tensors :=
            .cons (Optim.Adam.update adamState0 tensor0
              (coupledDirection direction0 tensor0 binary32Half)).parameters (.cons tensor1 .nil)
          optimizerStates :=
            .cons (Optim.Adam.update adamState0 tensor0
              (coupledDirection direction0 tensor0 binary32Half)).optimizerState
              (.cons adamState1 .nil) } := by
  first
    | rfl
    | exact (applyTrainable_of_size (State := AdamFamily Binary32) (adamCoupledStep binary32Half)
        #[true, false] tensors32 directions32 adamStates32 rfl).trans rfl

theorem adamW_slots_check :
    applyAdamW #[true, false] tensors32 directions32 adamWStates32 =
      .ok
        { tensors :=
            .cons (Optim.AdamW.update adamWState0 tensor0 direction0).parameters
              (.cons tensor1 .nil)
          optimizerStates :=
            .cons (Optim.AdamW.update adamWState0 tensor0 direction0).optimizerState
              (.cons adamWState1 .nil) } := by
  first
    | rfl
    | exact (applyTrainable_of_size (State := AdamWFamily Binary32) adamWStep
        #[true, false] tensors32 directions32 adamWStates32 rfl).trans rfl

theorem sgd_slots_check :
    applySGD binary32One binary32Half binary32One #[true, false] tensors32 directions32
        sgdStates32 =
      .ok
        { tensors :=
            .cons (ModernMomentumTensor.applyPaperSGD binary32One binary32Half binary32One
              sgdState0 tensor0 direction0).parameters (.cons tensor1 .nil)
          optimizerStates :=
            .cons (ModernMomentumTensor.applyPaperSGD binary32One binary32Half binary32One
              sgdState0 tensor0 direction0).optimizerState (.cons sgdState1 .nil) } := by
  first
    | rfl
    | exact (applyTrainable_of_size (State := Optim.MomentumSGD.State)
        (sgdStep binary32One binary32Half binary32One)
        #[true, false] tensors32 directions32 sgdStates32 rfl).trans rfl

theorem sgdw_slots_check :
    applySGDW binary32One binary32Half binary32One #[true, false] tensors32 directions32
        sgdStates32 =
      .ok
        { tensors :=
            .cons (ModernMomentumTensor.applyPaperSGDW binary32One binary32Half binary32One
              sgdState0 tensor0 direction0).parameters (.cons tensor1 .nil)
          optimizerStates :=
            .cons (ModernMomentumTensor.applyPaperSGDW binary32One binary32Half binary32One
              sgdState0 tensor0 direction0).optimizerState (.cons sgdState1 .nil) } := by
  first
    | rfl
    | exact (applyTrainable_of_size (State := Optim.MomentumSGD.State)
        (sgdwStep binary32One binary32Half binary32One)
        #[true, false] tensors32 directions32 sgdStates32 rfl).trans rfl

/-! ### Flag count -/

theorem count_check :
    (∃ message, applyAdamW #[true] tensors32 directions32 adamWStates32 = .error message) ∧
      (∃ message,
        applyAdamW #[true, false, true] tensors32 directions32 adamWStates32 = .error message) :=
  ⟨⟨_, applyTrainable_of_size_ne (State := AdamWFamily Binary32) adamWStep #[true] tensors32
      directions32 adamWStates32 (by decide)⟩,
    ⟨_, applyTrainable_of_size_ne (State := AdamWFamily Binary32) adamWStep
      #[true, false, true] tensors32 directions32 adamWStates32 (by decide)⟩⟩

/-! ### Masking alone does not preserve a frozen position: binary32 AdamW counter -/

/-- Every position updated by AdamW, with the directions masked by `#[true, false]`. -/
private def adamWMaskedOnly : OptimizerOutput (AdamWFamily Binary32) Binary32 [[1], [1]] :=
  updateByFlags (R := Binary32) (State := AdamWFamily Binary32) adamWStep #[true, true] 0
    tensors32 (ModernClassifierObjective.maskByFlags #[true, false] 0 directions32) adamWStates32

/-- The flag-gated AdamW traversal with `#[true, false]`. -/
private def adamWGated : OptimizerOutput (AdamWFamily Binary32) Binary32 [[1], [1]] :=
  updateByFlags (R := Binary32) (State := AdamWFamily Binary32) adamWStep #[true, false] 0
    tensors32 directions32 adamWStates32

/-- The frozen position's AdamW counter advances from 0 to 1 when it is updated with its masked
(zero) direction, and stays 0 under the flag-gated traversal. -/
theorem counter_masking_check :
    (stateAt adamWMaskedOnly.optimizerStates ⟨1, one_lt_two⟩).stepCount = 1 ∧
      (stateAt adamWGated.optimizerStates ⟨1, one_lt_two⟩).stepCount = 0 := by
  first
    | exact ⟨rfl, rfl⟩
    | decide

/-- Hence the frozen position's state is not preserved by masking alone. -/
theorem counter_masking_state_check :
    stateAt adamWMaskedOnly.optimizerStates ⟨1, one_lt_two⟩ ≠ adamWState1 := by
  intro same
  have advanced := counter_masking_check.1
  rw [same] at advanced
  exact absurd advanced (by decide)

/-! ### Masking alone does not preserve a frozen position: exact-real decay and momentum -/

private def realTensor0 : TorchLean.Tensor ℝ [1] := TorchLean.Tensor.full [1] 1
private def realTensor1 : TorchLean.Tensor ℝ [1] := TorchLean.Tensor.full [1] 2
private def realDirection : TorchLean.Tensor ℝ [1] := TorchLean.Tensor.full [1] 1

private def realTensors : TorchLean.TensorPack ℝ [[1], [1]] :=
  .cons realTensor0 (.cons realTensor1 .nil)

private def realDirections : TorchLean.TensorPack ℝ [[1], [1]] :=
  .cons realDirection (.cons realDirection .nil)

/-- Rate one, momentum zero, zero buffer. -/
private def restingState : Optim.MomentumSGD.State ℝ [1] :=
  Optim.MomentumSGD.init 1 0 realTensor1

/-- Rate one, momentum one-half, buffer one. -/
private def movingState : Optim.MomentumSGD.State ℝ [1] :=
  { learningRate := 1, momentum := 1 / 2, momentumBuffer := TorchLean.Tensor.full [1] 1 }

/-- Position 0 starts from the library initializer; position 1 from the supplied state. -/
private def realStates (frozen : Optim.MomentumSGD.State ℝ [1]) :
    StateList Optim.MomentumSGD.State ℝ [[1], [1]] :=
  .cons (Optim.MomentumSGD.init 1 0 realTensor0) (.cons frozen .nil)

/-- SGDW with decay `1/2`, every position updated with the masked directions. -/
private def decayMaskedOnly : OptimizerOutput Optim.MomentumSGD.State ℝ [[1], [1]] :=
  updateByFlags (R := ℝ) (State := Optim.MomentumSGD.State) (sgdwStep (1 : ℝ) (1 / 2) 1)
    #[true, true] 0 realTensors
    (ModernClassifierObjective.maskByFlags #[true, false] 0 realDirections)
    (realStates restingState)

/-- The same SGDW, flag-gated with `#[true, false]`. -/
private def decayGated : OptimizerOutput Optim.MomentumSGD.State ℝ [[1], [1]] :=
  updateByFlags (R := ℝ) (State := Optim.MomentumSGD.State) (sgdwStep (1 : ℝ) (1 / 2) 1)
    #[true, false] 0 realTensors realDirections (realStates restingState)

/-- Coupled SGD without decay and with momentum `1/2`, every position updated with the masked
directions. -/
private def momentumMaskedOnly : OptimizerOutput Optim.MomentumSGD.State ℝ [[1], [1]] :=
  updateByFlags (R := ℝ) (State := Optim.MomentumSGD.State) (sgdStep (1 : ℝ) 0 1)
    #[true, true] 0 realTensors
    (ModernClassifierObjective.maskByFlags #[true, false] 0 realDirections)
    (realStates movingState)

/-- The same SGD, flag-gated with `#[true, false]`. -/
private def momentumGated : OptimizerOutput Optim.MomentumSGD.State ℝ [[1], [1]] :=
  updateByFlags (R := ℝ) (State := Optim.MomentumSGD.State) (sgdStep (1 : ℝ) 0 1)
    #[true, false] 0 realTensors realDirections (realStates movingState)

/-- Masking alone: the frozen position goes through the actual SGDW adapter with the zero
direction. -/
theorem decay_masked_slot_check :
    (decayMaskedOnly.tensors.get ⟨1, one_lt_two⟩ : TorchLean.Tensor ℝ [1]) =
      (ModernMomentumTensor.applyPaperSGDW 1 (1 / 2) 1 restingState realTensor1
        (TorchLean.Tensor.full [1] 0)).parameters :=
  rfl

/-- That call moves the tensor `2` to `2 - (1 * (1/2)) * 2 = 1`. -/
theorem decay_masked_value (i : Fin (Shape.size [1])) :
    ModernMomentumTensor.toVec (ModernMomentumTensor.applyPaperSGDW 1 (1 / 2) 1 restingState
      realTensor1 (TorchLean.Tensor.full [1] 0)).parameters i = 1 := by
  first
    | simp [ModernMomentumTensor.applyPaperSGDW, Optim.MomentumSGD.update,
        Optim.updateMomentumBuffer, restingState, realTensor1, Optim.MomentumSGD.init] <;>
        (try simp [ModernMomentumTensor.toVec, TorchLean.Tensor.map] <;> norm_num)
      done
    | show ModernMomentumTensor.toVec (TorchLean.Tensor.subSpec
          (Optim.MomentumSGD.update restingState realTensor1
            (TorchLean.Tensor.scaleSpec (TorchLean.Tensor.full [1] 0) (1 * 1))).parameters
          (TorchLean.Tensor.mulSpec (TorchLean.Tensor.full [1] (1 * (1 / 2))) realTensor1)) i = 1
      rw [ModernMomentumTensor.toVec_sub, ModernMomentumTensor.toVec_leftMul,
        ModernMomentumTensor.source_parameter, ModernMomentumTensor.toVec_scale]
      simp only [restingState, realTensor1, Optim.MomentumSGD.init,
        ModernMomentumTensor.toVec_full]
      all_goals norm_num

/-- Decay `1/2` moves the frozen tensor from 2 to 1 under masking alone; the flag-gated traversal
keeps 2. -/
theorem decay_masking_check (i : Fin (Shape.size [1])) :
    ModernMomentumTensor.toVec
        (decayMaskedOnly.tensors.get ⟨1, one_lt_two⟩ : TorchLean.Tensor ℝ [1]) i = 1 ∧
      ModernMomentumTensor.toVec
        (decayGated.tensors.get ⟨1, one_lt_two⟩ : TorchLean.Tensor ℝ [1]) i = 2 := by
  constructor
  · rw [decay_masked_slot_check]
    exact decay_masked_value i
  · have kept : (decayGated.tensors.get ⟨1, one_lt_two⟩ : TorchLean.Tensor ℝ [1]) =
        realTensor1 := rfl
    rw [kept]
    exact ModernMomentumTensor.toVec_full 2 i

/-- Masking alone: the frozen position goes through the actual SGD adapter with the zero
direction. -/
theorem momentum_masked_slot_check :
    (stateAt momentumMaskedOnly.optimizerStates ⟨1, one_lt_two⟩ :
        Optim.MomentumSGD.State ℝ [1]) =
      (ModernMomentumTensor.applyPaperSGD 1 0 1 movingState realTensor1
        (TorchLean.Tensor.full [1] 0)).optimizerState :=
  rfl

/-- That call turns the buffer `1` with momentum `1/2` into `1 * (1/2) + 0 = 1/2`. -/
theorem momentum_masked_value (i : Fin (Shape.size [1])) :
    ModernMomentumTensor.toVec (ModernMomentumTensor.applyPaperSGD 1 0 1 movingState
      realTensor1 (TorchLean.Tensor.full [1] 0)).optimizerState.momentumBuffer i = 1 / 2 := by
  first
    | simp [ModernMomentumTensor.applyPaperSGD, ModernMomentumTensor.source_buffer, movingState,
        realTensor1] <;>
        (try simp [ModernMomentumTensor.toVec, TorchLean.Tensor.map] <;> norm_num)
      done
    | show ModernMomentumTensor.toVec (Optim.MomentumSGD.update movingState realTensor1
          (TorchLean.Tensor.scaleSpec
            (TorchLean.Tensor.addSpec (TorchLean.Tensor.full [1] 0)
              (TorchLean.Tensor.mulSpec (TorchLean.Tensor.full [1] 0) realTensor1))
            (1 * 1))).optimizerState.momentumBuffer i = 1 / 2
      rw [ModernMomentumTensor.source_buffer, ModernMomentumTensor.toVec_scale,
        ModernMomentumTensor.toVec_add, ModernMomentumTensor.toVec_leftMul]
      simp only [movingState, realTensor1, ModernMomentumTensor.toVec_full]
      all_goals norm_num

/-- An old momentum buffer `1` with momentum `1/2` becomes `1/2` under masking alone; the
flag-gated traversal keeps `1`. -/
theorem momentum_masking_check (i : Fin (Shape.size [1])) :
    ModernMomentumTensor.toVec
        (stateAt momentumMaskedOnly.optimizerStates ⟨1, one_lt_two⟩ :
          Optim.MomentumSGD.State ℝ [1]).momentumBuffer i = 1 / 2 ∧
      ModernMomentumTensor.toVec
        (stateAt momentumGated.optimizerStates ⟨1, one_lt_two⟩ :
          Optim.MomentumSGD.State ℝ [1]).momentumBuffer i = 1 := by
  constructor
  · rw [momentum_masked_slot_check]
    exact momentum_masked_value i
  · have kept : (stateAt momentumGated.optimizerStates ⟨1, one_lt_two⟩ :
        Optim.MomentumSGD.State ℝ [1]) = movingState := rfl
    rw [kept]
    exact ModernMomentumTensor.toVec_full 1 i

/-! ### The classifier -/

/-- Position 4 lies inside the 372 classifier positions. -/
theorem stem_mean_position (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) :
    4 < (ModernShakeClassifier.classifierShapes B hB cfg).length := by
  have hlength := ModernShakeClassifierChecks.classifier_length B hB cfg
  omega

/-- The actual flags mark position 4, the stem normalization running mean, as not trainable. -/
theorem stem_mean_flag (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig) :
    (ModernShakeClassifier.classifierRequiresGrad B hB cfg)[4]? = some false := by
  rw [ModernShakeClassifierChecks.classifierRequiresGrad_eq,
    Array.getElem?_append_left (xs := #[true, true, true, true, false, false, false]) (i := 4)
      (by decide)]
  all_goals first | rfl | decide

/-- Hence position 4 is not flagged `true`. The proof chains `stem_mean_flag` with the
hypothesis; the remaining contradiction `some false = some true` mentions no classifier term, and
no flag array is evaluated. -/
theorem stem_mean_frozen (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig) :
    (ModernShakeClassifier.classifierRequiresGrad B hB cfg)[4]? ≠ some true := by
  intro trainable
  have both : (some false : Option Bool) = some true :=
    (stem_mean_flag B hB cfg).symm.trans trainable
  first
    | exact Bool.false_ne_true (Option.some.inj both)
    | exact absurd both (by decide)
    | cases both

/-- The AdamW classifier application passes its count check for every objective result
(`ModernShakeClassifierChecks.classifier_flags_size`). -/
theorem classifierAdamW_stage (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) {Δ : Type}
    (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    classifierAdamW B hB cfg objective afterObservers states =
      .ok (updateByFlags (State := AdamWFamily Binary32) adamWStep
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0 afterObservers
        objective.directions states) :=
  (classifierAdamW_eq B hB cfg objective afterObservers states).trans
    (applyTrainable_of_size (State := AdamWFamily Binary32) adamWStep _ afterObservers
      objective.directions states (ModernShakeClassifierChecks.classifier_flags_size B hB cfg))

/-- AdamW on the classifier returns the supplied tensor and AdamW state of the stem running mean
unchanged, whatever the objective's directions. -/
theorem stem_mean_adamW_check (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) {Δ : Type}
    (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (output : OptimizerOutput (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (applied : classifierAdamW B hB cfg objective afterObservers states = .ok output) :
    output.tensors.get ⟨4, stem_mean_position B hB cfg⟩ =
        afterObservers.get ⟨4, stem_mean_position B hB cfg⟩ ∧
      stateAt output.optimizerStates ⟨4, stem_mean_position B hB cfg⟩ =
        stateAt states ⟨4, stem_mean_position B hB cfg⟩ := by
  -- Restate `applied` through the proved definitional equation `classifierAdamW_eq`, so that no
  -- wrapper definition is unfolded and the flags are the explicit `classifierRequiresGrad`.
  have generic :
      applyTrainable (State := AdamWFamily Binary32) adamWStep
          (ModernShakeClassifier.classifierRequiresGrad B hB cfg) afterObservers
          objective.directions states = .ok output :=
    (classifierAdamW_eq B hB cfg objective afterObservers states).symm.trans applied
  first
    | exact applyTrainable_frozen (State := AdamWFamily Binary32) adamWStep
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) afterObservers
        objective.directions states output generic 4 (stem_mean_position B hB cfg)
        (stem_mean_frozen B hB cfg)
    | exact applyTrainable_frozen _ _ afterObservers objective.directions states output generic
        4 (stem_mean_position B hB cfg) (stem_mean_frozen B hB cfg)

/-- SGDW on the classifier returns the supplied tensor and momentum state of the stem running mean
unchanged, whatever the objective's directions and the momentum buffer. -/
theorem stem_mean_sgdw_check (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) {Δ : Type} (α lam η : Binary32)
    (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (afterObservers :
      TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (output : OptimizerOutput Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (applied : classifierSGDW B hB cfg α lam η objective afterObservers states = .ok output) :
    output.tensors.get ⟨4, stem_mean_position B hB cfg⟩ =
        afterObservers.get ⟨4, stem_mean_position B hB cfg⟩ ∧
      stateAt output.optimizerStates ⟨4, stem_mean_position B hB cfg⟩ =
        stateAt states ⟨4, stem_mean_position B hB cfg⟩ := by
  -- Restate `applied` through the proved definitional equation `classifierSGDW_eq`, so that no
  -- wrapper definition is unfolded and the flags are the explicit `classifierRequiresGrad`.
  have generic :
      applyTrainable (State := Optim.MomentumSGD.State) (sgdwStep α lam η)
          (ModernShakeClassifier.classifierRequiresGrad B hB cfg) afterObservers
          objective.directions states = .ok output :=
    (classifierSGDW_eq B hB cfg α lam η objective afterObservers states).symm.trans applied
  first
    | exact applyTrainable_frozen (State := Optim.MomentumSGD.State) (sgdwStep α lam η)
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) afterObservers
        objective.directions states output generic 4 (stem_mean_position B hB cfg)
        (stem_mean_frozen B hB cfg)
    | exact applyTrainable_frozen _ _ afterObservers objective.directions states output generic
        4 (stem_mean_position B hB cfg) (stem_mean_frozen B hB cfg)

end ModernClassifierOptimizerChecks
