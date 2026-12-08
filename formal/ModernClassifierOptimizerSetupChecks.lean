import ModernClassifierOptimizerSetup

/-!
# Checks for optimizer initialization and learning-rate changes

Small explicit lists; no classifier shape is expanded here.

* Positive setup with the library initializers, at the mixed flags `#[true, false, true]` on a
  scalar, a length-two and a length-three position. The initialized coupled-Adam and momentum lists
  satisfy the accepted conditions. The first successful AdamW call on the initialized list is the
  paper AdamW step from `AdamW.initialAdamState` of the trainable parameters. At binary32 the
  stored words are shared after initialization, a rate write and a successful call.
* Mixed positions: a state with counter five at the frozen position does not affect the shared
  condition, and the same state fails it once its position is flagged trainable.
* Rate mismatch: two trainable positions with different stored rates share no setting, in any
  scalar type, with a concrete instance at exact reals.
* Zero-to-positive transition with `alpha = 1 / 1000` and `lambda = 1 / 40`. At multiplier zero,
  two trainable AdamW states with decays `25` and `0` satisfy the accepted one-step conditions.
  After the write of the rate of multiplier `1 / 2` they do not. The decay invariant excludes them.
  With the invariant (decay `25` at both positions) the same write gives the conditions at `1 / 2`.
-/

noncomputable section

namespace ModernClassifierOptimizerSetupChecks

open Spec TorchLean
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer ModernClassifierOptimizerCoherence ModernClassifierOptimizerSetup

/-- A scalar, a length-two and a length-three position. -/
abbrev threeShapes : List Shape :=
  [Shape.scalar, Shape.dim 2 Shape.scalar, Shape.dim 3 Shape.scalar]

/-- A scalar and a length-two position. -/
abbrev twoShapes : List Shape := [Shape.scalar, Shape.dim 2 Shape.scalar]

/-! ### Positive setup with the library initializers -/

/-- Coupled Adam and the momentum methods: the initialized lists satisfy the accepted conditions
at the mixed flags. -/
theorem init_adam_momentum_coherent (c : AdamW.AdamConfig) (eta β : ℝ)
    (tensors : TorchLean.TensorPack ℝ threeShapes) :
    AdamCoherent c eta 0 #[true, false, true] (initAdam (paperAdamSetting c eta) tensors) ∧
      MomentumCoherent β #[true, false, true] (initMomentum β tensors) :=
  ⟨initAdam_coherent c eta #[true, false, true] tensors,
    initMomentum_coherent β #[true, false, true] tensors⟩

/-- AdamW: the first successful call on the library-initialized list is the paper AdamW step from
`AdamW.initialAdamState` of the trainable parameters, under every coordinate equivalence. -/
theorem first_adamW_step (c : AdamW.AdamConfig) (eta wd : ℝ)
    (relation : c.learningRate * wd = c.regularization)
    (tensors directions : TorchLean.TensorPack ℝ threeShapes)
    (output : OptimizerOutput (AdamWFamily ℝ) ℝ threeShapes)
    (applied : applyAdamW #[true, false, true] tensors directions
      (initAdamW (paperAdamWSetting c eta wd) tensors) = .ok output)
    {n : ℕ} (e : TrainableCoord #[true, false, true] threeShapes ≃ Fin n) :
    adamWVector e 1 output.tensors output.optimizerStates =
      AdamW.adamWStep c eta (AdamW.initialAdamState (packVector e tensors))
        (packVector e directions) :=
  (applyAdamW_paperVector #[true, false, true] tensors directions _ output applied c eta 0
      (initAdamW_coherent c eta wd relation #[true, false, true] tensors).1 e).trans
    (congrArg (fun state => AdamW.adamWStep c eta state (packVector e directions))
      (initAdamW_paperVector (paperAdamWSetting c eta wd) tensors e))

/-- Binary32: after the library initializer, a rate write of the word `lrWord` and a successful
call, every trainable position stores the written rate word, the other words of the setting and
counter one. This is equality of stored words only. -/
theorem binary32_words_shared (setting : AdamWSetting Binary32) (lrWord : Binary32)
    (tensors directions : TorchLean.TensorPack Binary32 threeShapes)
    (output : OptimizerOutput (AdamWFamily Binary32) Binary32 threeShapes)
    (applied : applyAdamW #[true, false, true] tensors directions
      (setAdamWRate lrWord (initAdamW setting tensors)) = .ok output) :
    AdamWShared { setting with learningRate := lrWord } 1 #[true, false, true]
      output.optimizerStates :=
  applyAdamW_shared #[true, false, true] tensors directions _ output applied _ 0
    (setAdamWRate_shared lrWord setting 0 #[true, false, true] _
      (initAdamW_shared setting #[true, false, true] tensors))

/-! ### Mixed trainable and frozen positions -/

/-- Library-initialized AdamW states at positions zero and two around an arbitrary state at
position one. -/
def aroundMiddle {R : Type} [TorchLean.Storage R] [Context R] (setting : AdamWSetting R)
    (p₀ : TorchLean.Tensor R Shape.scalar)
    (middle : Optim.AdamW.State R (Shape.dim 2 Shape.scalar))
    (p₂ : TorchLean.Tensor R (Shape.dim 3 Shape.scalar)) :
    StateList (AdamWFamily R) R threeShapes :=
  .cons (Optim.AdamW.init setting.learningRate setting.weightDecay setting.beta1 setting.beta2
      setting.epsilon p₀)
    (.cons middle
      (.cons (Optim.AdamW.init setting.learningRate setting.weightDecay setting.beta1
        setting.beta2 setting.epsilon p₂) .nil))

/-- With position one frozen, the shared condition holds whatever position one stores. -/
theorem frozen_middle_unconstrained {R : Type} [TorchLean.Storage R] [Context R]
    (setting : AdamWSetting R) (p₀ : TorchLean.Tensor R Shape.scalar)
    (middle : Optim.AdamW.State R (Shape.dim 2 Shape.scalar))
    (p₂ : TorchLean.Tensor R (Shape.dim 3 Shape.scalar)) :
    AdamWShared setting 0 #[true, false, true] (aroundMiddle setting p₀ middle p₂) := by
  intro i hi trainable
  have hi3 : i < 3 := hi
  rcases i with _ | _ | _ | i
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact absurd trainable (by decide)
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact absurd hi3 (by omega)

/-- With position one flagged trainable, a counter of five there breaks the common counter. -/
theorem trainable_middle_counter_five {R : Type} [TorchLean.Storage R] [Context R]
    (setting : AdamWSetting R) (t : ℕ) (p₀ : TorchLean.Tensor R Shape.scalar)
    (middle : Optim.AdamW.State R (Shape.dim 2 Shape.scalar)) (five : middle.stepCount = 5)
    (p₂ : TorchLean.Tensor R (Shape.dim 3 Shape.scalar)) :
    ¬ AdamWShared setting t #[true, true, true] (aroundMiddle setting p₀ middle p₂) := by
  intro shared
  have first : (0 : ℕ) = t := (shared 0 (by decide) (by decide)).counter
  have second : middle.stepCount = t := (shared 1 (by decide) (by decide)).counter
  omega

/-! ### Rate mismatch -/

/-- Two trainable positions with different stored learning rates share no setting, in any scalar
type. The frozen middle position is arbitrary. -/
theorem rate_mismatch_not_shared {R : Type} [TorchLean.Storage R] [Context R]
    (setting : AdamWSetting R) (t : ℕ) (state₀ : Optim.AdamW.State R Shape.scalar)
    (middle : Optim.AdamW.State R (Shape.dim 2 Shape.scalar))
    (state₂ : Optim.AdamW.State R (Shape.dim 3 Shape.scalar))
    (mismatch : state₀.learningRate ≠ state₂.learningRate) :
    ¬ AdamWShared setting t #[true, false, true]
      (.cons state₀ (.cons middle (.cons state₂ .nil)) :
        StateList (AdamWFamily R) R threeShapes) := by
  intro shared
  have first : state₀.learningRate = setting.learningRate :=
    (shared 0 (by decide) (by decide)).rate
  have last : state₂.learningRate = setting.learningRate :=
    (shared 2 (by decide) (by decide)).rate
  exact mismatch (first.trans last.symm)

/-- A concrete instance at exact reals: library-initialized states with stored rates `1` and `2`. -/
theorem init_rate_mismatch (setting : AdamWSetting ℝ) (t : ℕ) (wd b1 b2 epsilon : ℝ)
    (p₀ : TorchLean.Tensor ℝ Shape.scalar)
    (middle : Optim.AdamW.State ℝ (Shape.dim 2 Shape.scalar))
    (p₂ : TorchLean.Tensor ℝ (Shape.dim 3 Shape.scalar)) :
    ¬ AdamWShared setting t #[true, false, true]
      (.cons (Optim.AdamW.init 1 wd b1 b2 epsilon p₀)
        (.cons middle (.cons (Optim.AdamW.init 2 wd b1 b2 epsilon p₂) .nil)) :
        StateList (AdamWFamily ℝ) ℝ threeShapes) := by
  refine rate_mismatch_not_shared setting t _ middle _ ?_
  show (1 : ℝ) ≠ 2
  norm_num

/-! ### A zero-to-positive schedule transition -/

/-- `alpha = 1 / 1000` and `lambda = 1 / 40`, so that `alpha * 25 = lambda` while
`alpha * 0 ≠ lambda`. -/
def transitionConfig (b1 b2 epsilon : ℝ) : AdamW.AdamConfig :=
  ⟨1 / 1000, b1, b2, epsilon, 1 / 40⟩

/-- Two trainable AdamW states from the library initializer at stored rate zero, with decays `25`
and `0`. -/
def zeroRateStates (b1 b2 epsilon : ℝ) (p₀ : TorchLean.Tensor ℝ Shape.scalar)
    (p₁ : TorchLean.Tensor ℝ (Shape.dim 2 Shape.scalar)) :
    StateList (AdamWFamily ℝ) ℝ twoShapes :=
  .cons (Optim.AdamW.init 0 25 b1 b2 epsilon p₀)
    (.cons (Optim.AdamW.init 0 0 b1 b2 epsilon p₁) .nil)

/-- At multiplier zero both states satisfy the accepted one-step conditions: the product condition
`0 * wd = 0 * lambda` holds for every decay. -/
theorem zeroRate_coherent (b1 b2 epsilon : ℝ) (p₀ : TorchLean.Tensor ℝ Shape.scalar)
    (p₁ : TorchLean.Tensor ℝ (Shape.dim 2 Shape.scalar)) :
    AdamWCoherent (transitionConfig b1 b2 epsilon) 0 0 #[true, true]
      (zeroRateStates b1 b2 epsilon p₀ p₁) := by
  intro i hi _
  have hi2 : i < 2 := hi
  rcases i with _ | _ | i
  · exact ⟨(zero_mul _).symm, (by norm_num : (0 : ℝ) * 25 = 0 * (1 / 40)), rfl, rfl, rfl, rfl⟩
  · exact ⟨(zero_mul _).symm, (by norm_num : (0 : ℝ) * 0 = 0 * (1 / 40)), rfl, rfl, rfl, rfl⟩
  · exact absurd hi2 (by omega)

/-- The decay invariant excludes these states: `alpha * 0 ≠ lambda` at the second position. -/
theorem zeroRate_not_invariant (b1 b2 epsilon : ℝ) (p₀ : TorchLean.Tensor ℝ Shape.scalar)
    (p₁ : TorchLean.Tensor ℝ (Shape.dim 2 Shape.scalar)) :
    ¬ AdamWDecayInvariant (transitionConfig b1 b2 epsilon) #[true, true]
      (zeroRateStates b1 b2 epsilon p₀ p₁) := by
  intro invariant
  have h : (1 / 1000 : ℝ) * 0 = 1 / 40 := invariant 1 (by decide) (by decide)
  norm_num at h

/-- After the write of the rate of multiplier `1 / 2` at every position, the accepted conditions at
`1 / 2` fail: the second position stores decay `0`, so `lr * wd = 0`, while
`(1 / 2) * lambda = 1 / 80`. -/
theorem zeroRate_then_half_incoherent (b1 b2 epsilon : ℝ) (p₀ : TorchLean.Tensor ℝ Shape.scalar)
    (p₁ : TorchLean.Tensor ℝ (Shape.dim 2 Shape.scalar)) :
    ¬ AdamWCoherent (transitionConfig b1 b2 epsilon) (1 / 2) 0 #[true, true]
      (setAdamWRate (1 / 2 * (transitionConfig b1 b2 epsilon).learningRate)
        (zeroRateStates b1 b2 epsilon p₀ p₁)) := by
  intro coherent
  have slot := (coherent 1 (by decide) (by decide)).decay
  rw [stateAt_setAdamWRate] at slot
  have h : (1 / 2 * (1 / 1000) : ℝ) * 0 = 1 / 2 * (1 / 40) := slot
  norm_num at h

/-- With the invariant the same transition is coherent. The library-initialized AdamW list with
stored rate `0 * alpha` and decay `25` at every position satisfies the accepted conditions at
multiplier zero, and after the write of the rate of multiplier `1 / 2` it satisfies them at
`1 / 2`. -/
theorem invariant_zero_then_half (b1 b2 epsilon : ℝ)
    (tensors : TorchLean.TensorPack ℝ twoShapes) :
    AdamWCoherent (transitionConfig b1 b2 epsilon) 0 0 #[true, true]
        (initAdamW (paperAdamWSetting (transitionConfig b1 b2 epsilon) 0 25) tensors) ∧
      AdamWCoherent (transitionConfig b1 b2 epsilon) (1 / 2) 0 #[true, true]
        (setAdamWRate (1 / 2 * (transitionConfig b1 b2 epsilon).learningRate)
          (initAdamW (paperAdamWSetting (transitionConfig b1 b2 epsilon) 0 25) tensors)) := by
  have relation : (transitionConfig b1 b2 epsilon).learningRate * 25 =
      (transitionConfig b1 b2 epsilon).regularization := by
    show (1 / 1000 : ℝ) * 25 = 1 / 40
    norm_num
  obtain ⟨coherent, invariant⟩ :=
    initAdamW_coherent (transitionConfig b1 b2 epsilon) 0 25 relation #[true, true] tensors
  exact ⟨coherent, setAdamWRate_coherent _ 0 (1 / 2) 0 #[true, true] _ coherent invariant⟩

end ModernClassifierOptimizerSetupChecks
