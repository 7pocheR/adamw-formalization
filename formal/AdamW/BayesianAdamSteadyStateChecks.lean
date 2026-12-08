import AdamW.BayesianAdamSteadyState

/-!
# Closed checks for the steady-state Bayesian/Adam comparison

Synthetic exact-real values, not experiments. The positive match uses
`a = 1/10`, `eta = 1/2`, `rho = 1/5`, `s = 2`, `gbar = 3` and `w = 1` for the modified
step. Its substituted gain is `kpw = (1/5)/2 = 1/10`, the momentum fixed point is `3/2`
and the weight value is `33/20`. The comparator uses `beta = 9/10`, `c = 1`,
`lam = 1/10`, `alpha = 1/2`, `D = 2` and input `d = -3`, and also gives `33/20`.
Discriminating checks change one ingredient at a time. None concerns Algorithm 2.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace AdamW.BayesianAdamSteadyState.Checks

open AdamW.Bayesian AdamW.BayesianAdamSteadyState

/-! ## Modified step and comparator: positive match -/

def compInput : Vec 1 := fun _ => -3

/-- Parameter one and moment already at the input. -/
def compInit : ComparatorState 1 := ⟨fun _ => 1, compInput⟩

theorem comparator_fixture_fixed :
    (comparatorStep (9/10) 1 (1/10) (1/2) 2 compInit compInput).moment = compInit.moment :=
  firstMomentUpdate_self (9/10) compInput

theorem substituted_fixture_fixed :
    (modifiedStep (1/10) (1/2) (1/5) 0 ((1/5) / 2) 3 (compInit.param 0, 3/2)).2 = 3/2 := by
  norm_num [modifiedStep]

/-- The general comparison theorem, applied with every hypothesis discharged. -/
theorem positive_match_general :
    (comparatorStep (9/10) 1 (1/10) (1/2) 2 compInit compInput).param 0 =
      (modifiedStep (1/10) (1/2) (1/5) 0 ((1/5) / 2) 3 (compInit.param 0, 3/2)).1 :=
  comparator_agrees_with_substituted (1/10) (1/2) (by norm_num) 2 3 (by norm_num)
    (by norm_num) (by norm_num) compInit compInput 0 rfl comparator_fixture_fixed (3/2)
    substituted_fixture_fixed

/-- Closed-value reduction of both sides. -/
theorem positive_match_values :
    (comparatorStep (9/10) 1 (1/10) (1/2) 2 compInit compInput).param 0 = 33/20 ∧
      (modifiedStep (1/10) (1/2) (1/5) 0 ((1/5) / 2) 3 (compInit.param 0, 3/2)).1 = 33/20 := by
  constructor
  · norm_num [comparatorStep, firstMomentUpdate, compInit, compInput]
  · norm_num [modifiedStep, compInit]

/-! ## Discriminating checks -/

/-- Changed gain `kww = 1`: the momentum fixed point is unchanged, the weight value moves. -/
theorem changed_gain_values :
    (modifiedStep (1/10) (1/2) (1/5) 1 ((1/5) / 2) 3 (1, 3/2)).2 = 3/2 ∧
      (modifiedStep (1/10) (1/2) (1/5) 1 ((1/5) / 2) 3 (1, 3/2)).1 = 93/20 := by
  constructor <;> norm_num [modifiedStep]

theorem changed_gain_differs :
    (modifiedStep (1/10) (1/2) (1/5) 1 ((1/5) / 2) 3 (1, 3/2)).1 ≠
      (modifiedStep (1/10) (1/2) (1/5) 0 ((1/5) / 2) 3 (1, 3/2)).1 := by
  norm_num [modifiedStep]

/-- Changed normalizer `D = 1`: the scale condition fails and the value moves. -/
theorem changed_normalizer_scale_fails : (1 : ℝ) * (1/2) / 1 ≠ (1/2) / 2 := by
  norm_num

theorem changed_normalizer_value :
    (comparatorStep (9/10) 1 (1/10) (1/2) 1 compInit compInput).param 0 = 12/5 := by
  norm_num [comparatorStep, firstMomentUpdate, compInit, compInput]

theorem changed_normalizer_differs :
    (comparatorStep (9/10) 1 (1/10) (1/2) 1 compInit compInput).param 0 ≠
      (modifiedStep (1/10) (1/2) (1/5) 0 ((1/5) / 2) 3 (compInit.param 0, 3/2)).1 := by
  rw [changed_normalizer_value, positive_match_values.2]
  norm_num

/-- `rho = 0` with substituted gain `0 / 2 = 0`: every momentum is fixed. -/
theorem zero_rho_every_momentum_fixed (p : ℝ) :
    (modifiedStep (1/10) (1/2) 0 0 (0 / 2) 3 (1, p)).2 = p := by
  norm_num [modifiedStep]

theorem zero_rho_not_unique :
    ¬ ∃! p : ℝ, (modifiedStep (1/10) (1/2) 0 0 (0 / 2) 3 (1, p)).2 = p := by
  rintro ⟨p, -, huniq⟩
  have h1 := huniq (p + 1) (zero_rho_every_momentum_fixed (p + 1))
  linarith

/-- `rho = 0` with nonzero supplied `kpw * gbar = 3/10`: no momentum fixed point. -/
theorem zero_rho_no_fixed_point :
    ¬ ∃ p : ℝ, (modifiedStep (1/10) (1/2) 0 0 (1/10) 3 (1, p)).2 = p := by
  rintro ⟨p, hp⟩
  simp only [modifiedStep] at hp
  linarith

/-! ## Non-PSD and the zero-cross-gain boundary -/

theorem substituted_fixture_not_posSemidef :
    ¬ (!![0, (1/5) / 2; (1/5) / 2, 5] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
  substitutedGain_not_posSemidef (by norm_num) (by norm_num) 5

theorem tenth_gain_not_posSemidef :
    ¬ (!![0, 1/10; 1/10, 5] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
  zero_corner_not_posSemidef (by norm_num) 5

/-- With zero cross gain the same shape is PSD, so `k ≠ 0` is consumed. -/
theorem zero_cross_gain_posSemidef :
    (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have hd : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hd]
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num

/-! ## Actual posterior: direct weight score term

`S = 0`, `a = 1/2`, `eta = 1`, `rho = 1`, `etaW = 1`, `h = 1`, mean `(1, 1)`, mode `0`.
The predictive covariance is the identity, so the computed posterior covariance is the
existing `rankOnePosteriorCovariance = diag(1/2, 1)`. The score at the predicted mean
`3/2` is `-3/2`, and the posterior weight mean is `3/4`, not the score-free `3/2`. Here the
`(p, w)` covariance entry is zero, so the momentum score coupling is not exercised. -/

def fixtureMean : Euclid 2 := toEuclid ![1, 1]

theorem fixture_noise : noise 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [noise, Matrix.one_apply]

theorem fixture_predictive : predictiveCovariance 0 (1/2) 1 1 1 = 1 := by
  rw [predictiveCovariance, Matrix.mul_zero, Matrix.zero_mul, zero_add, fixture_noise]

theorem fixture_predictive_posDef : (predictiveCovariance 0 (1/2) 1 1 1).PosDef := by
  rw [fixture_predictive]
  exact Matrix.PosDef.one

theorem fixture_posteriorCovariance :
    posteriorCovariance 0 (1/2) 1 1 1 1 = BayesianQuadratic.rankOnePosteriorCovariance := by
  rw [posteriorCovariance, fixture_predictive]
  exact BayesianQuadratic.rankOne_inverse

theorem fixture_weightScore : weightScore fixtureMean 0 (1/2) 1 1 = -(3/2) := by
  norm_num [weightScore, fixtureMean, toEuclid]

theorem fixture_posterior_weight :
    (∫ x, x ∂posterior fixtureMean 0 (1/2) 1 1 1 1 0) 0 = 3/4 := by
  rw [posterior_mean_weight fixtureMean Matrix.PosSemidef.zero (1/2) 1 1 1 zero_le_one
    fixture_predictive_posDef 0, fixture_posteriorCovariance, fixture_weightScore]
  norm_num [fixtureMean, toEuclid, BayesianQuadratic.rankOnePosteriorCovariance]

theorem fixture_posterior_momentum :
    (∫ x, x ∂posterior fixtureMean 0 (1/2) 1 1 1 1 0) 1 = 0 := by
  rw [posterior_mean_momentum fixtureMean Matrix.PosSemidef.zero (1/2) 1 1 1 zero_le_one
    fixture_predictive_posDef 0, fixture_posteriorCovariance, fixture_weightScore]
  norm_num [fixtureMean, toEuclid, BayesianQuadratic.rankOnePosteriorCovariance]

/-- The direct score term is present: the actual posterior weight mean is not the
score-free value. -/
theorem fixture_direct_score_present :
    (∫ x, x ∂posterior fixtureMean 0 (1/2) 1 1 1 1 0) 0 ≠
      (1 - 1/2) * fixtureMean 0 + 1 * fixtureMean 1 := by
  rw [fixture_posterior_weight]
  norm_num [fixtureMean, toEuclid]

/-- The same conclusion through the general iff, from the nonzero score. -/
theorem fixture_direct_score_present_general :
    (∫ x, x ∂posterior fixtureMean 0 (1/2) 1 1 1 1 0) 0 ≠
      (1 - 1/2) * fixtureMean 0 + 1 * fixtureMean 1 := by
  rw [ne_eq, posterior_mean_weight_eq_scoreFree_iff fixtureMean Matrix.PosSemidef.zero
    (1/2) 1 1 1 zero_le_one fixture_predictive_posDef 0, fixture_weightScore]
  norm_num

/-- Boundary `h = 0`: zero score, so the posterior weight mean is score-free. -/
theorem fixture_zero_precision_scoreFree :
    (∫ x, x ∂posterior fixtureMean 0 (1/2) 1 1 1 0 0) 0 =
      (1 - 1/2) * fixtureMean 0 + 1 * fixtureMean 1 :=
  (posterior_mean_weight_eq_scoreFree_iff fixtureMean Matrix.PosSemidef.zero (1/2) 1 1 1
    (le_refl 0) fixture_predictive_posDef 0).mpr (by simp [weightScore])

end AdamW.BayesianAdamSteadyState.Checks
