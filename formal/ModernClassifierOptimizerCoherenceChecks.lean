import ModernClassifierOptimizerCoherence

/-!
# Checks for the shared optimizer conditions

Two trainable positions with different shapes: a scalar and a length-two vector.

* Positive. AdamW states initialized with one set of coefficients satisfy the shared conditions
  at counter zero; the actual application succeeds; after any successful application the
  conditions hold at counter one and the trainable vector takes one paper AdamW step.
* Negative. Counters zero and five admit no common counter. Unequal `beta1` values admit no
  common configuration. Unequal momentum coefficients fail the momentum condition.
* Frozen positions are unconstrained: an all-frozen flag array satisfies the conditions for
  arbitrary states.

These are checks on small explicit lists. No classifier shape is expanded here.
-/

noncomputable section

namespace ModernClassifierOptimizerCoherenceChecks

open Spec TorchLean
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierOptimizer ModernClassifierOptimizerCoherence

/-- A scalar position and a length-two position. -/
abbrev twoShapes : List Shape := [Shape.scalar, Shape.dim 2 Shape.scalar]

/-- A tensor pack on `twoShapes`. -/
def twoTensors (p₀ : TorchLean.Tensor ℝ Shape.scalar)
    (p₁ : TorchLean.Tensor ℝ (Shape.dim 2 Shape.scalar)) : TorchLean.TensorPack ℝ twoShapes :=
  .cons p₀ (.cons p₁ .nil)

/-- A paper configuration with entries `alpha`, `beta1`, `beta2`, `epsilon`, `lambda`. -/
def twoConfig (alpha b1 b2 epsilon lam : ℝ) : AdamW.AdamConfig :=
  ⟨alpha, b1, b2, epsilon, lam⟩

/-- Two AdamW states initialized by the library with one set of coefficients. -/
def initStates (lr wd b1 b2 epsilon : ℝ) (p₀ : TorchLean.Tensor ℝ Shape.scalar)
    (p₁ : TorchLean.Tensor ℝ (Shape.dim 2 Shape.scalar)) :
    StateList (AdamWFamily ℝ) ℝ twoShapes :=
  .cons (Optim.AdamW.init lr wd b1 b2 epsilon p₀)
    (.cons (Optim.AdamW.init lr wd b1 b2 epsilon p₁) .nil)

/-- An AdamW state with every stored field of `state` and counter `t`; the cached powers take
their default at the new counter. -/
def withCounter {s : Shape} (state : Optim.AdamW.State ℝ s) (t : ℕ) : Optim.AdamW.State ℝ s :=
  { learningRate := state.learningRate
    weightDecay := state.weightDecay
    beta1 := state.beta1
    beta2 := state.beta2
    epsilon := state.epsilon
    firstMoment := state.firstMoment
    secondMoment := state.secondMoment
    stepCount := t }

/-! ### Positive -/

/-- Initialization with rate `eta * alpha` and a decay with `eta * alpha * wd = eta * lambda`
satisfies the AdamW conditions at counter zero at both trainable positions. -/
theorem initStates_coherent (alpha b1 b2 epsilon lam eta wd : ℝ)
    (hdecay : eta * alpha * wd = eta * lam)
    (p₀ : TorchLean.Tensor ℝ Shape.scalar) (p₁ : TorchLean.Tensor ℝ (Shape.dim 2 Shape.scalar)) :
    AdamWCoherent (twoConfig alpha b1 b2 epsilon lam) eta 0 #[true, true]
      (initStates (eta * alpha) wd b1 b2 epsilon p₀ p₁) := by
  intro i hi _
  have hi2 : i < 2 := hi
  rcases i with _ | _ | i
  · exact ⟨rfl, hdecay, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, hdecay, rfl, rfl, rfl, rfl⟩
  · exact absurd hi2 (by omega)

/-- The actual AdamW application on the two positions succeeds. -/
theorem initStates_success (lr wd b1 b2 epsilon : ℝ)
    (p₀ g₀ : TorchLean.Tensor ℝ Shape.scalar)
    (p₁ g₁ : TorchLean.Tensor ℝ (Shape.dim 2 Shape.scalar)) :
    applyAdamW #[true, true] (twoTensors p₀ p₁) (twoTensors g₀ g₁)
        (initStates lr wd b1 b2 epsilon p₀ p₁) =
      .ok (updateByFlags (State := AdamWFamily ℝ) ModernClassifierOptimizer.adamWStep
        #[true, true] 0 (twoTensors p₀ p₁) (twoTensors g₀ g₁)
        (initStates lr wd b1 b2 epsilon p₀ p₁)) :=
  applyTrainable_of_size (State := AdamWFamily ℝ) ModernClassifierOptimizer.adamWStep
    #[true, true] (twoTensors p₀ p₁) (twoTensors g₀ g₁) (initStates lr wd b1 b2 epsilon p₀ p₁)
    (by decide)

/-- After a successful application from the initialized states, both trainable positions satisfy
the conditions at counter one, and the trainable vector takes one paper AdamW step from counter
zero. -/
theorem two_position_step (alpha b1 b2 epsilon lam eta wd : ℝ)
    (hdecay : eta * alpha * wd = eta * lam)
    (p₀ g₀ : TorchLean.Tensor ℝ Shape.scalar)
    (p₁ g₁ : TorchLean.Tensor ℝ (Shape.dim 2 Shape.scalar))
    (output : OptimizerOutput (AdamWFamily ℝ) ℝ twoShapes)
    (applied : applyAdamW #[true, true] (twoTensors p₀ p₁) (twoTensors g₀ g₁)
      (initStates (eta * alpha) wd b1 b2 epsilon p₀ p₁) = .ok output)
    {n : ℕ} (e : TrainableCoord #[true, true] twoShapes ≃ Fin n) :
    AdamWCoherent (twoConfig alpha b1 b2 epsilon lam) eta (0 + 1) #[true, true]
        output.optimizerStates ∧
      adamWVector e (0 + 1) output.tensors output.optimizerStates =
        AdamW.adamWStep (twoConfig alpha b1 b2 epsilon lam) eta
          (adamWVector e 0 (twoTensors p₀ p₁) (initStates (eta * alpha) wd b1 b2 epsilon p₀ p₁))
          (packVector e (twoTensors g₀ g₁)) :=
  ⟨applyAdamW_next #[true, true] (twoTensors p₀ p₁) (twoTensors g₀ g₁)
      (initStates (eta * alpha) wd b1 b2 epsilon p₀ p₁) output applied
      (twoConfig alpha b1 b2 epsilon lam) eta 0
      (initStates_coherent alpha b1 b2 epsilon lam eta wd hdecay p₀ p₁),
    applyAdamW_paperVector #[true, true] (twoTensors p₀ p₁) (twoTensors g₀ g₁)
      (initStates (eta * alpha) wd b1 b2 epsilon p₀ p₁) output applied
      (twoConfig alpha b1 b2 epsilon lam) eta 0
      (initStates_coherent alpha b1 b2 epsilon lam eta wd hdecay p₀ p₁) e⟩

/-! ### Negative -/

/-- Counters zero and five at the two trainable positions admit no common counter, for every
configuration and multiplier. -/
theorem counters_zero_five_incoherent (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ)
    (state₀ : Optim.AdamW.State ℝ Shape.scalar)
    (state₁ : Optim.AdamW.State ℝ (Shape.dim 2 Shape.scalar))
    (h₀ : state₀.stepCount = 0) (h₁ : state₁.stepCount = 5) :
    ¬ AdamWCoherent c eta t #[true, true]
      (.cons state₀ (.cons state₁ .nil) : StateList (AdamWFamily ℝ) ℝ twoShapes) := by
  intro coherent
  have a : state₀.stepCount = t := (coherent 0 (by decide) (by decide)).counter
  have b : state₁.stepCount = t := (coherent 1 (by decide) (by decide)).counter
  omega

/-- A concrete instance: equal coefficients, counters zero and five. -/
theorem init_counter_five_incoherent (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ)
    (lr wd b1 b2 epsilon : ℝ) (p₀ : TorchLean.Tensor ℝ Shape.scalar)
    (p₁ : TorchLean.Tensor ℝ (Shape.dim 2 Shape.scalar)) :
    ¬ AdamWCoherent c eta t #[true, true]
      (.cons (Optim.AdamW.init lr wd b1 b2 epsilon p₀)
        (.cons (withCounter (Optim.AdamW.init lr wd b1 b2 epsilon p₁) 5) .nil) :
        StateList (AdamWFamily ℝ) ℝ twoShapes) :=
  counters_zero_five_incoherent c eta t _ _ rfl rfl

/-- Unequal `beta1` values at the two trainable positions admit no common configuration. -/
theorem beta1_mismatch_incoherent (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ)
    (state₀ : Optim.AdamW.State ℝ Shape.scalar)
    (state₁ : Optim.AdamW.State ℝ (Shape.dim 2 Shape.scalar))
    (mismatch : state₀.beta1 ≠ state₁.beta1) :
    ¬ AdamWCoherent c eta t #[true, true]
      (.cons state₀ (.cons state₁ .nil) : StateList (AdamWFamily ℝ) ℝ twoShapes) := by
  intro coherent
  have a : state₀.beta1 = c.beta1 := (coherent 0 (by decide) (by decide)).beta1
  have b : state₁.beta1 = c.beta1 := (coherent 1 (by decide) (by decide)).beta1
  exact mismatch (a.trans b.symm)

/-- A concrete instance: initialized states with `beta1` equal to `9 / 10` and `1 / 2`. -/
theorem init_beta1_mismatch (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ) (lr wd b2 epsilon : ℝ)
    (p₀ : TorchLean.Tensor ℝ Shape.scalar) (p₁ : TorchLean.Tensor ℝ (Shape.dim 2 Shape.scalar)) :
    ¬ AdamWCoherent c eta t #[true, true]
      (.cons (Optim.AdamW.init lr wd (9 / 10) b2 epsilon p₀)
        (.cons (Optim.AdamW.init lr wd (1 / 2) b2 epsilon p₁) .nil) :
        StateList (AdamWFamily ℝ) ℝ twoShapes) := by
  refine beta1_mismatch_incoherent c eta t _ _ ?_
  show (9 / 10 : ℝ) ≠ 1 / 2
  norm_num

/-- Unequal momentum coefficients at the two trainable positions fail the momentum condition for
every `β`. -/
theorem momentum_mismatch_incoherent (β : ℝ)
    (state₀ : Optim.MomentumSGD.State ℝ Shape.scalar)
    (state₁ : Optim.MomentumSGD.State ℝ (Shape.dim 2 Shape.scalar))
    (mismatch : state₀.momentum ≠ state₁.momentum) :
    ¬ MomentumCoherent β #[true, true]
      (.cons state₀ (.cons state₁ .nil) : StateList Optim.MomentumSGD.State ℝ twoShapes) := by
  intro coherent
  have a : state₀.momentum = β := (coherent 0 (by decide) (by decide)).momentum
  have b : state₁.momentum = β := (coherent 1 (by decide) (by decide)).momentum
  exact mismatch (a.trans b.symm)

/-! ### Frozen positions are unconstrained -/

/-- With both positions frozen, arbitrary states satisfy the AdamW conditions. -/
theorem allFrozen_coherent (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ)
    (states : StateList (AdamWFamily ℝ) ℝ twoShapes) :
    AdamWCoherent c eta t #[false, false] states := by
  intro i hi trainable
  have hi2 : i < 2 := hi
  rcases i with _ | _ | i
  · exact absurd trainable (by decide)
  · exact absurd trainable (by decide)
  · exact absurd hi2 (by omega)

end ModernClassifierOptimizerCoherenceChecks
