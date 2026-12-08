import AdamW.BayesianL2

/-!
Concrete exact checks for `AdamW.BayesianL2` in two coordinates.

* Without data and with unequal transition variances, the L2 placement gives the two
  coordinates posterior variances `1` and `1/2` and shrinks them differently, while the
  decay placement shrinks both prior coordinates by the same factor; no decay rate
  reproduces the L2 mean.
* With equal transition variances and data on the second coordinate only, the data make
  the posterior variances unequal, and the change caused by the L2 term is proportional
  to them.
* With equal transition variances and no data, the posterior covariance of the L2
  placement is the identity and the two means agree, although the two posterior laws
  differ.
* Discriminating checks: the formula with the unpenalized covariance gives a wrong mean,
  and degenerate inputs are excluded by the stated hypotheses.

These are exact values in the stated Gaussian model, not observations of any optimizer.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace AdamW.BayesianL2.Checks

open AdamW.Bayesian AdamW.BayesianL2

/-- The mean `(1, 1)`. -/
def unitMean : Euclid 2 := toEuclid ![1, 1]

/-- Transition noise with unequal variances `2` and `2/3`. -/
def unequalNoise : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 2 / 3]

/-- Transition noise with equal variances `2`. -/
def equalNoise : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 2]

/-- Likelihood precision that observes only the second coordinate. -/
def secondPrecision : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]

theorem unequalNoise_posDef : unequalNoise.PosDef := by
  apply Matrix.posDef_diagonal_iff.mpr
  intro i
  fin_cases i <;> norm_num

theorem equalNoise_posDef : equalNoise.PosDef := by
  apply Matrix.posDef_diagonal_iff.mpr
  intro i
  fin_cases i <;> norm_num

theorem secondPrecision_posSemidef : secondPrecision.PosSemidef := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  fin_cases i <;> norm_num

theorem zero_matrix_eq_diagonal :
    (0 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![0, 0] := by
  rw [← diagonal_zero]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem unitMean_apply (i : Fin 2) : unitMean i = 1 := by
  fin_cases i <;> rfl

/-! ### Unequal transition variances, no data -/

theorem unequal_l2_eq_penalized :
    likelihoodL2Posterior unitMean 0 unequalNoise 0 0 (1 / 2) =
      penalizedPosterior unitMean (diagonal ![2, 2 / 3]) (diagonal ![0, 0]) 0 (1 / 2) := by
  rw [likelihoodL2Posterior_eq_penalizedPosterior _ Matrix.PosSemidef.zero
    unequalNoise_posDef.posSemidef, zero_add, ← zero_matrix_eq_diagonal]
  rfl

/-- Posterior mean of the L2 placement: `(1/2, 3/4)`. -/
theorem unequal_l2_mean :
    (∫ x, x ∂likelihoodL2Posterior unitMean 0 unequalNoise 0 0 (1 / 2)) =
      toEuclid ![1 / 2, 3 / 4] := by
  rw [unequal_l2_eq_penalized]
  ext i
  rw [penalizedPosterior_mean_diagonal (by intro j; fin_cases j <;> norm_num)
    (by intro j; fin_cases j <;> norm_num) (by norm_num)]
  fin_cases i <;> norm_num [unitMean, toEuclid]

/-- Posterior variances of the L2 placement: `1` and `1/2`. -/
theorem unequal_l2_variances :
    Var[fun x => x 0; likelihoodL2Posterior unitMean 0 unequalNoise 0 0 (1 / 2)] = 1 ∧
      Var[fun x => x 1; likelihoodL2Posterior unitMean 0 unequalNoise 0 0 (1 / 2)] = 1 / 2 := by
  rw [unequal_l2_eq_penalized]
  constructor
  · rw [penalizedPosterior_variance_diagonal (by intro j; fin_cases j <;> norm_num)
      (by intro j; fin_cases j <;> norm_num) (by norm_num)]
    norm_num
  · rw [penalizedPosterior_variance_diagonal (by intro j; fin_cases j <;> norm_num)
      (by intro j; fin_cases j <;> norm_num) (by norm_num)]
    norm_num

/-- The decay placement is the decayed prediction `N((1/2, 1/2), diag(2, 2/3))`. -/
theorem unequal_decay_eq :
    transitionDecayPosterior unitMean 0 unequalNoise 0 0 (1 / 2) =
      multivariateGaussian (toEuclid ![1 / 2, 1 / 2]) unequalNoise := by
  have hm : (1 - (1 / 2 : ℝ)) • unitMean = toEuclid ![1 / 2, 1 / 2] := by
    ext i
    fin_cases i <;> norm_num [unitMean, toEuclid]
  rw [transitionDecayPosterior_zero_precision,
    transitionDecay_prediction_eq_gaussian _ Matrix.PosSemidef.zero
      unequalNoise_posDef.posSemidef, smul_zero, zero_add, hm]

theorem unequal_decay_mean :
    (∫ x, x ∂transitionDecayPosterior unitMean 0 unequalNoise 0 0 (1 / 2)) =
      toEuclid ![1 / 2, 1 / 2] := by
  rw [unequal_decay_eq, integral_id_multivariateGaussian]

theorem unequal_decay_variances :
    Var[fun x => x 0; transitionDecayPosterior unitMean 0 unequalNoise 0 0 (1 / 2)] = 2 ∧
      Var[fun x => x 1; transitionDecayPosterior unitMean 0 unequalNoise 0 0 (1 / 2)] =
        2 / 3 := by
  rw [unequal_decay_eq, variance_eval_multivariateGaussian unequalNoise_posDef.posSemidef,
    variance_eval_multivariateGaussian unequalNoise_posDef.posSemidef]
  norm_num [unequalNoise]

/-- Exact difference of the two placements: `(0, 1/4)`. -/
theorem unequal_difference :
    (∫ x, x ∂likelihoodL2Posterior unitMean 0 unequalNoise 0 0 (1 / 2)) -
        (∫ x, x ∂transitionDecayPosterior unitMean 0 unequalNoise 0 0 (1 / 2)) =
      toEuclid ![0, 1 / 4] := by
  rw [unequal_l2_mean, unequal_decay_mean]
  ext i
  fin_cases i <;> norm_num [toEuclid]

theorem unequal_means_differ :
    (∫ x, x ∂likelihoodL2Posterior unitMean 0 unequalNoise 0 0 (1 / 2)) ≠
      (∫ x, x ∂transitionDecayPosterior unitMean 0 unequalNoise 0 0 (1 / 2)) := by
  rw [unequal_l2_mean, unequal_decay_mean]
  intro h
  have h1 := congrArg (fun v : Euclid 2 => v 1) h
  norm_num [toEuclid] at h1

/-- No decay rate reproduces the L2 mean: the decayed means have equal coordinates. -/
theorem unequal_no_decay_rate (lam : ℝ) :
    (∫ x, x ∂likelihoodL2Posterior unitMean 0 unequalNoise 0 0 (1 / 2)) ≠
      (∫ x, x ∂transitionDecayPosterior unitMean 0 unequalNoise 0 0 lam) := by
  rw [unequal_l2_mean, transitionDecayPosterior_zero_precision,
    transitionDecay_prediction_mean _ Matrix.PosSemidef.zero unequalNoise_posDef.posSemidef]
  intro h
  have h0 := congrArg (fun v : Euclid 2 => v 0) h
  have h1 := congrArg (fun v : Euclid 2 => v 1) h
  norm_num [unitMean, toEuclid] at h0 h1
  linarith

/-- Without data the L2 placement is the prior tilted by the L2 term alone. -/
theorem unequal_l2_eq_tilted_prior :
    likelihoodL2Posterior unitMean 0 unequalNoise 0 0 (1 / 2) =
      (multivariateGaussian unitMean unequalNoise).tilted (l2LogPenalty (1 / 2)) := by
  rw [likelihoodL2Posterior_eq_penalizedPosterior _ Matrix.PosSemidef.zero
    unequalNoise_posDef.posSemidef, zero_add, l2TiltedPrior_eq_penalizedPosterior _ _ 0]

/-! ### Equal transition variances, data on the second coordinate -/

theorem equalNoise_inv :
    ((0 : Matrix (Fin 2) (Fin 2) ℝ) + equalNoise)⁻¹ = diagonal ![1 / 2, 1 / 2] := by
  rw [zero_add]
  apply inv_eq_right_inv
  rw [equalNoise, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  fin_cases j <;> norm_num

theorem data_l2_eq_penalized (lam : ℝ) :
    likelihoodL2Posterior unitMean 0 equalNoise secondPrecision unitMean lam =
      penalizedPosterior unitMean (diagonal ![2, 2]) (diagonal ![0, 1]) unitMean lam := by
  rw [likelihoodL2Posterior_eq_penalizedPosterior _ Matrix.PosSemidef.zero
    equalNoise_posDef.posSemidef, zero_add]
  rfl

/-- Posterior mean of the L2 placement with data: `(1/2, 3/4)`. -/
theorem data_l2_mean :
    (∫ x, x ∂likelihoodL2Posterior unitMean 0 equalNoise secondPrecision unitMean (1 / 2)) =
      toEuclid ![1 / 2, 3 / 4] := by
  rw [data_l2_eq_penalized]
  ext i
  rw [penalizedPosterior_mean_diagonal (by intro j; fin_cases j <;> norm_num)
    (by intro j; fin_cases j <;> norm_num) (by norm_num)]
  fin_cases i <;> norm_num [unitMean, toEuclid]

/-- The data make the posterior variances unequal: `1` and `1/2`. -/
theorem data_l2_variances :
    Var[fun x => x 0;
        likelihoodL2Posterior unitMean 0 equalNoise secondPrecision unitMean (1 / 2)] = 1 ∧
      Var[fun x => x 1;
        likelihoodL2Posterior unitMean 0 equalNoise secondPrecision unitMean (1 / 2)] = 1 / 2 := by
  rw [data_l2_eq_penalized]
  constructor
  · rw [penalizedPosterior_variance_diagonal (by intro j; fin_cases j <;> norm_num)
      (by intro j; fin_cases j <;> norm_num) (by norm_num)]
    norm_num
  · rw [penalizedPosterior_variance_diagonal (by intro j; fin_cases j <;> norm_num)
      (by intro j; fin_cases j <;> norm_num) (by norm_num)]
    norm_num

/-- The unregularized step leaves the mean at `(1, 1)`, since the likelihood mode equals
the prior mean. -/
theorem data_unregularized_mean :
    (∫ x, x ∂likelihoodL2Posterior unitMean 0 equalNoise secondPrecision unitMean 0) =
      unitMean := by
  rw [data_l2_eq_penalized]
  ext i
  rw [penalizedPosterior_mean_diagonal (by intro j; fin_cases j <;> norm_num)
    (by intro j; fin_cases j <;> norm_num) le_rfl]
  fin_cases i <;> norm_num [unitMean, toEuclid]

/-- The change caused by the L2 term is `(-1/2, -1/4)`: in each coordinate `-(1/2)` times the
posterior variance (`1` or `1/2`) times the unregularized mean `1`. -/
theorem data_l2_change :
    (∫ x, x ∂likelihoodL2Posterior unitMean 0 equalNoise secondPrecision unitMean (1 / 2)) -
        (∫ x, x ∂likelihoodL2Posterior unitMean 0 equalNoise secondPrecision unitMean 0) =
      toEuclid ![-(1 / 2) * 1 * 1, -(1 / 2) * (1 / 2) * 1] := by
  rw [data_l2_mean, data_unregularized_mean]
  ext i
  fin_cases i <;> norm_num [unitMean, toEuclid]

/-- The decay acts on the prior mean uniformly: `(1/2, 1/2)`. -/
theorem data_decay_prediction_mean :
    (∫ x, x ∂prediction unitMean 0 (1 - (1 / 2 : ℝ) • 1) equalNoise) =
      toEuclid ![1 / 2, 1 / 2] := by
  rw [transitionDecay_prediction_mean _ Matrix.PosSemidef.zero equalNoise_posDef.posSemidef]
  ext i
  fin_cases i <;> norm_num [unitMean, toEuclid]

theorem data_decay_eq_penalized :
    transitionDecayPosterior unitMean 0 equalNoise secondPrecision unitMean (1 / 2) =
      penalizedPosterior (toEuclid ![1 / 2, 1 / 2]) (diagonal ![2, 2]) (diagonal ![0, 1])
        unitMean 0 := by
  have hm : (1 - (1 / 2 : ℝ)) • unitMean = toEuclid ![1 / 2, 1 / 2] := by
    ext i
    fin_cases i <;> norm_num [unitMean, toEuclid]
  rw [transitionDecayPosterior_eq_penalizedPosterior _ Matrix.PosSemidef.zero
    equalNoise_posDef.posSemidef, smul_zero, zero_add, hm]
  rfl

/-- Posterior mean of the decay placement with data: `(1/2, 5/6)`. -/
theorem data_decay_mean :
    (∫ x, x ∂transitionDecayPosterior unitMean 0 equalNoise secondPrecision unitMean (1 / 2)) =
      toEuclid ![1 / 2, 5 / 6] := by
  rw [data_decay_eq_penalized]
  ext i
  rw [penalizedPosterior_mean_diagonal (by intro j; fin_cases j <;> norm_num)
    (by intro j; fin_cases j <;> norm_num) le_rfl]
  fin_cases i <;> norm_num [unitMean, toEuclid]

theorem data_means_differ :
    (∫ x, x ∂likelihoodL2Posterior unitMean 0 equalNoise secondPrecision unitMean (1 / 2)) ≠
      (∫ x, x ∂transitionDecayPosterior unitMean 0 equalNoise secondPrecision unitMean (1 / 2)) := by
  rw [data_l2_mean, data_decay_mean]
  intro h
  have h1 := congrArg (fun v : Euclid 2 => v 1) h
  norm_num [toEuclid] at h1

/-- Discriminating check: the update formula with the unpenalized covariance
`((S + Q)⁻¹ + H)⁻¹` in place of the penalized posterior covariance gives `(0, 2/3)`, not the
actual posterior mean `(1/2, 3/4)`. -/
theorem data_unpenalized_covariance_formula_wrong :
    unitMean + toEuclideanCLM (𝕜 := ℝ) (((0 + equalNoise)⁻¹ + secondPrecision)⁻¹)
        (penalizedScore secondPrecision unitMean (1 / 2) unitMean) ≠
      (∫ x, x ∂likelihoodL2Posterior unitMean 0 equalNoise secondPrecision unitMean (1 / 2)) := by
  have hcov : (diagonal ![1 / 2, 1 / 2] + secondPrecision)⁻¹ = diagonal ![2, 2 / 3] := by
    apply inv_eq_right_inv
    rw [secondPrecision, diagonal_add, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    fin_cases j <;> norm_num
  have hscore : penalizedScore secondPrecision unitMean (1 / 2) unitMean =
      toEuclid ![-(1 / 2), -(1 / 2)] := by
    rw [penalizedScore, matrixScore, sub_self, map_zero, zero_sub]
    ext i
    fin_cases i <;> norm_num [unitMean, toEuclid]
  have hval : unitMean + toEuclideanCLM (𝕜 := ℝ) (diagonal ![2, 2 / 3])
      (toEuclid ![-(1 / 2), -(1 / 2)]) = toEuclid ![0, 2 / 3] := by
    ext i
    rw [PiLp.add_apply, toEuclideanCLM_diagonal_apply]
    fin_cases i <;> norm_num [unitMean, toEuclid]
  rw [equalNoise_inv, hcov, hscore, hval, data_l2_mean]
  intro h
  have h0 := congrArg (fun v : Euclid 2 => v 0) h
  norm_num [toEuclid] at h0

/-! ### Degenerate agreement: unit posterior covariance without data -/

theorem equal_l2_covariance_eq_one :
    (((0 : Matrix (Fin 2) (Fin 2) ℝ) + equalNoise)⁻¹ + (1 / 2 : ℝ) • 1)⁻¹ = 1 := by
  have hsum : diagonal ![1 / 2, 1 / 2] + (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [smul_one_eq_diagonal, diagonal_add, ← diagonal_one]
    congr 1
    funext j
    fin_cases j <;> norm_num
  rw [equalNoise_inv, hsum, inv_one]

/-- With unit posterior covariance the two placements give the same mean for every `m`. -/
theorem equal_means_agree (m : Euclid 2) :
    (∫ x, x ∂likelihoodL2Posterior m 0 equalNoise 0 0 (1 / 2)) =
      (∫ x, x ∂transitionDecayPosterior m 0 equalNoise 0 0 (1 / 2)) :=
  (placements_mean_eq_iff_same_coefficient Matrix.PosSemidef.zero
    equalNoise_posDef.posSemidef (by rw [zero_add]; exact equalNoise_posDef)
    (by norm_num) 0).mpr (Or.inr equal_l2_covariance_eq_one) m

/-- Agreement of the means does not make the posterior laws equal: the coordinate variances
are `1` for the L2 placement and `2` for the decay placement. -/
theorem equal_laws_differ :
    likelihoodL2Posterior unitMean 0 equalNoise 0 0 (1 / 2) ≠
      transitionDecayPosterior unitMean 0 equalNoise 0 0 (1 / 2) := by
  intro h
  have hl : Var[fun x => x 0; likelihoodL2Posterior unitMean 0 equalNoise 0 0 (1 / 2)] = 1 := by
    rw [likelihoodL2Posterior_eq_penalizedPosterior _ Matrix.PosSemidef.zero
      equalNoise_posDef.posSemidef, zero_add, equalNoise, zero_matrix_eq_diagonal,
      penalizedPosterior_variance_diagonal (by intro j; fin_cases j <;> norm_num)
        (by intro j; fin_cases j <;> norm_num) (by norm_num)]
    norm_num
  have hd : Var[fun x => x 0; transitionDecayPosterior unitMean 0 equalNoise 0 0 (1 / 2)] = 2 := by
    rw [transitionDecayPosterior_zero_precision,
      transitionDecay_prediction_eq_gaussian _ Matrix.PosSemidef.zero
        equalNoise_posDef.posSemidef, smul_zero, zero_add,
      variance_eval_multivariateGaussian equalNoise_posDef.posSemidef]
    norm_num [equalNoise]
  rw [h, hd] at hl
  norm_num at hl

/-- The decay mean does not depend on the transition variances. -/
theorem decay_mean_independent_of_noise :
    (∫ x, x ∂transitionDecayPosterior unitMean 0 equalNoise 0 0 (1 / 2)) =
      (∫ x, x ∂transitionDecayPosterior unitMean 0 unequalNoise 0 0 (1 / 2)) := by
  rw [transitionDecayPosterior_zero_precision, transitionDecayPosterior_zero_precision,
    transitionDecay_prediction_mean _ Matrix.PosSemidef.zero equalNoise_posDef.posSemidef,
    transitionDecay_prediction_mean _ Matrix.PosSemidef.zero unequalNoise_posDef.posSemidef]

/-- The L2 mean does depend on the transition variances. -/
theorem l2_mean_depends_on_noise :
    (∫ x, x ∂likelihoodL2Posterior unitMean 0 equalNoise 0 0 (1 / 2)) ≠
      (∫ x, x ∂likelihoodL2Posterior unitMean 0 unequalNoise 0 0 (1 / 2)) := by
  rw [equal_means_agree, unequal_l2_mean, transitionDecayPosterior_zero_precision,
    transitionDecay_prediction_mean _ Matrix.PosSemidef.zero equalNoise_posDef.posSemidef]
  intro h
  have h1 := congrArg (fun v : Euclid 2 => v 1) h
  norm_num [unitMean, toEuclid] at h1

/-! ### Inputs excluded by the hypotheses -/

/-- A negative coefficient can make the would-be posterior covariance invalid. -/
theorem negative_coefficient_covariance_not_posSemidef :
    ¬ (((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ + (0 + (-2 : ℝ) • 1))⁻¹).PosSemidef := by
  have h : ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ + (0 + (-2 : ℝ) • 1))⁻¹ = -1 := by
    rw [inv_one, zero_add]
    apply inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    norm_num
  rw [h]
  intro hp
  have := hp.diag_nonneg (i := 0)
  norm_num at this

/-- At `λ = 1` with zero noise the decayed predictive covariance is zero, which the decay
law excludes. -/
theorem full_decay_predictive_not_posDef :
    ¬ ((1 - (1 : ℝ)) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) + 0).PosDef := by
  intro hp
  have := hp.diag_pos (i := 0)
  norm_num at this

/-- With coefficient `-1`, prior `N(0, 1)` in one coordinate and no data, the exponential of
the penalized log likelihood, `exp (x²/2)`, is not integrable against the prior. -/
theorem negative_coefficient_not_integrable :
    ¬ Integrable (fun x => Real.exp
        (penalizedLogLikelihood (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (-1) x))
      (multivariateGaussian (0 : Euclid 1) 1) := by
  have hfun : (fun x : Euclid 1 => Real.exp
      (penalizedLogLikelihood (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (-1) x)) =
      (fun t : ℝ => Real.exp (t ^ 2 / 2)) ∘ (fun x : Euclid 1 => x 0) := by
    funext x
    have hx : ‖x‖ ^ 2 = (x 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have hl : matrixLogLikelihood (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 x = 0 := by
      rw [matrixLogLikelihood_zero_curvature]
    simp only [Function.comp_apply, penalizedLogLikelihood, l2LogPenalty, hl, hx]
    congr 1
    ring
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : Euclid 1))
    (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosSemidef.one (i := 0)
  rw [hfun, hmp.integrable_comp (by fun_prop)]
  have hv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0).toNNReal = 1 := by simp
  rw [hv, PiLp.zero_apply, gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hconst : (fun t : ℝ => (gaussianPDF 0 1 t).toReal • Real.exp (t ^ 2 / 2)) =
      fun _ => (Real.sqrt (2 * Real.pi))⁻¹ := by
    funext t
    rw [toReal_gaussianPDF, smul_eq_mul]
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    rw [mul_assoc, ← Real.exp_add, show -t ^ 2 / 2 + t ^ 2 / 2 = 0 by ring, Real.exp_zero,
      mul_one]
  rw [hconst, integrable_const_iff, not_or]
  refine ⟨(by positivity : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0), ?_⟩
  intro hfin
  have h := measure_lt_top (volume : Measure ℝ) Set.univ
  rw [Real.volume_univ] at h
  exact lt_irrefl _ h

/-- Consequently Bayes' rule gives the zero measure for these inputs: the hypothesis
`0 ≤ λ` of the posterior law cannot simply be dropped. Here `C⁻¹ + H + λ I = 0`. -/
theorem negative_coefficient_posterior_eq_zero :
    penalizedPosterior (0 : Euclid 1) 1 0 0 (-1) = 0 :=
  tilted_of_not_integrable negative_coefficient_not_integrable

theorem negative_coefficient_posterior_not_probability :
    ¬ IsProbabilityMeasure (penalizedPosterior (0 : Euclid 1) 1 0 0 (-1)) := by
  rw [negative_coefficient_posterior_eq_zero]
  intro h
  exact IsProbabilityMeasure.ne_zero (0 : Measure (Euclid 1)) rfl

end AdamW.BayesianL2.Checks
