import AdamW.BayesianAdamComparison

/-!
# A quadratic filtering step and a defined AdamW step

The previous parameter is one. The Gaussian transition has previous
covariance zero, noise covariance one and decay one half. The log likelihood
is exactly minus the loss x²/2. The resulting predictive mean is one half,
and Bayes updating gives posterior mean one quarter and variance one half.

AdamW starts at the same parameter with zero moments and uses the derivative
of that loss at the old parameter. Learning rate and schedule multiplier are
one, both moment coefficients are zero, epsilon is one, and decay is one half.
Its computed direction is one half and its next parameter is zero. The
posterior variance and the effective Adam multiplier are computed separately,
not assumed equal. All arithmetic and probability measures are exact real.

These admissible synthetic settings are not the paper's printed defaults.
The example distinguishes two specified updates; it does not exclude all
state-space representations of Adam, prove a native program discrepancy,
or discharge the broader Adam-identification obligation.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

namespace AdamW.BayesianAdamComparison.Checks

open AdamW.Bayesian AdamW.BayesianL2

/-- Scalar embedding in the existing Euclidean representation. -/
def point (x : ℝ) : Euclid 1 := toEuclid (fun _ => x)

def loss (x : ℝ) : ℝ := x ^ 2 / 2

def config : AdamConfig := ⟨1, 0, 0, 1, 1 / 2⟩

def initial : AdamState 1 := initialAdamState (fun _ => 1)

/-- The actual loss derivative at the old parameter, not a supplied moment. -/
def gradient : Vec 1 := fun i => deriv loss (initial.param i)

def updated : AdamState 1 := adamWStep config 1 initial gradient

/-- The existing transition and Bayes update, not a prescribed Gaussian law. -/
def filtered : Measure (Euclid 1) :=
  transitionDecayPosterior (point 1) 0 1 1 0 (1 / 2)

theorem config_admissible :
    0 < config.learningRate ∧ 0 ≤ config.beta1 ∧ config.beta1 < 1 ∧
    0 ≤ config.beta2 ∧ config.beta2 < 1 ∧ 0 < config.epsilon ∧
    0 < config.regularization ∧ config.regularization < 1 := by
  norm_num [config]

theorem initial_state :
    initial.step = 0 ∧ initial.param = (fun _ => 1) ∧
      initial.firstMoment = 0 ∧ initial.secondMoment = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem loss_hasDerivAt (x : ℝ) : HasDerivAt loss x x := by
  change HasDerivAt (fun z : ℝ => z ^ 2 / 2) x x
  simpa [div_eq_mul_inv, mul_comm] using quadratic_hasDerivAt 1 x

theorem loss_deriv (x : ℝ) : deriv loss x = x := (loss_hasDerivAt x).deriv

theorem gradient_eq_one : gradient = fun _ => 1 := by
  funext i
  simp [gradient, loss_deriv, initial, initialAdamState]

private theorem unit_apply (x : Euclid 1) :
    toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) x = x := by
  rw [map_one, one_apply_eq_self]

private theorem half_apply (x : Euclid 1) :
    toEuclideanCLM (𝕜 := ℝ) ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x =
      (1 / 2 : ℝ) • x := by
  rw [map_smul, _root_.smul_apply, unit_apply]

/-- The filter's complete quadratic log likelihood is the negative loss. -/
theorem likelihood_eq_neg_loss (x : Euclid 1) :
    matrixLogLikelihood (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 x = -loss (x 0) := by
  have hn : ‖x‖ ^ 2 = (x 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  rw [matrixLogLikelihood, sub_zero, unit_apply, real_inner_self_eq_norm_sq, hn]
  unfold loss
  ring

/-- The ascent score is the negative loss derivative at the same point. -/
theorem score_eq_neg_derivative (x : Euclid 1) :
    matrixScore (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 x 0 = -deriv loss (x 0) := by
  simp [matrixScore, unit_apply, loss_deriv]

theorem prediction_law :
    prediction (point 1) 0 (1 - (1 / 2 : ℝ) • 1) 1 =
      multivariateGaussian (point (1 / 2)) 1 := by
  rw [transitionDecay_prediction_eq_gaussian (point 1)
    Matrix.PosSemidef.zero Matrix.PosSemidef.one (1 / 2), smul_zero, zero_add]
  congr 1
  ext i
  norm_num [point, toEuclid]

theorem prediction_mean :
    (∫ x, x ∂prediction (point 1) 0 (1 - (1 / 2 : ℝ) • 1) 1) = point (1 / 2) := by
  rw [prediction_law, integral_id_multivariateGaussian]

theorem old_and_predicted_scores :
    matrixScore (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (point 1) 0 = -1 ∧
      matrixScore (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (point (1 / 2)) 0 = -(1 / 2 : ℝ) := by
  simp [score_eq_neg_derivative, loss_deriv, point, toEuclid]

/-- The inverse is calculated from the actual prior and likelihood precisions. -/
theorem posterior_covariance_matrix :
    (((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ + 1)⁻¹) = (1 / 2 : ℝ) • 1 := by
  rw [inv_one]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Pi.add_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  norm_num [Matrix.one_apply]

private theorem half_covariance_posDef :
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
  rw [← posterior_covariance_matrix]
  exact BayesianQuadratic.posterior_covariance_posDef Matrix.PosDef.one Matrix.PosSemidef.one

theorem posterior_law :
    filtered = multivariateGaussian (point (1 / 4))
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have hp : ((1 - (1 / 2 : ℝ)) ^ 2 • (0 : Matrix (Fin 1) (Fin 1) ℝ) + 1).PosDef := by
    simpa only [smul_zero, zero_add] using
      (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
  rw [filtered, transitionDecayPosterior_eq_gaussian (point 1)
    Matrix.PosSemidef.zero Matrix.PosSemidef.one hp Matrix.PosSemidef.one 0,
    smul_zero, zero_add, posterior_covariance_matrix]
  congr 1
  rw [half_apply]
  simp only [matrixScore, unit_apply, zero_sub]
  ext i
  norm_num [point, toEuclid]

theorem posterior_probability : IsProbabilityMeasure filtered := by
  rw [posterior_law]
  infer_instance

theorem posterior_mean : (∫ x, x ∂filtered) = point (1 / 4) := by
  rw [posterior_law, integral_id_multivariateGaussian]

theorem posterior_variance : Var[fun x => x 0; filtered] = (1 / 2 : ℝ) := by
  rw [posterior_law, variance_eval_multivariateGaussian half_covariance_posDef.posSemidef]
  norm_num

/-- Every component is computed by the existing AdamW step from the derivative. -/
theorem updated_state :
    updated = ⟨1, (fun _ => 0), (fun _ => 1), (fun _ => 1)⟩ := by
  rw [updated, gradient_eq_one]
  norm_num [config, initial, initialAdamState, adamWStep, adamStep,
    firstMomentUpdate, secondMomentUpdate, adamDirection, biasCorrect]
  constructor <;> funext i <;> norm_num [firstMomentUpdate, secondMomentUpdate]

theorem corrected_moments :
    biasCorrect config.beta1 updated.step updated.firstMoment 0 = 1 ∧
      biasCorrect config.beta2 updated.step updated.secondMoment 0 = 1 := by
  rw [updated_state]
  norm_num [config, biasCorrect]

theorem computed_direction :
    adamDirection config updated.step updated.firstMoment updated.secondMoment 0 = 1 / 2 := by
  rw [updated_state]
  norm_num [config, adamDirection, biasCorrect]

theorem effective_multiplier :
    config.learningRate /
      (Real.sqrt (biasCorrect config.beta2 updated.step updated.secondMoment 0) +
        config.epsilon) = 1 / 2 := by
  rw [updated_state]
  norm_num [config, biasCorrect]

/-- The actual posterior variance and the actual Adam multiplier coincide here.
Their equality is a conclusion, not a correspondence hypothesis. -/
theorem variance_eq_effective_multiplier :
    Var[fun x => x 0; filtered] =
      config.learningRate /
        (Real.sqrt (biasCorrect config.beta2 updated.step updated.secondMoment 0) +
          config.epsilon) := by
  rw [posterior_variance, effective_multiplier]

theorem posterior_quarter_adam_zero :
    (fromEuclid (∫ x, x ∂filtered)) 0 = (1 / 4 : ℝ) ∧ updated.param 0 = 0 := by
  rw [posterior_mean, updated_state]
  exact ⟨rfl, rfl⟩

theorem posterior_mean_ne_adam_parameter :
    (∫ x, x ∂filtered) ≠ toEuclid updated.param := by
  rw [posterior_mean, updated_state]
  intro h
  have hi := congrArg (fun x : Euclid 1 => x 0) h
  norm_num [point, toEuclid] at hi

/-- With the same computed covariance, evaluating the score at the old mean
gives the actual AdamW parameter in this fixture, not the posterior mean. -/
theorem old_score_expression_eq_adam_parameter :
    (1 - (1 / 2 : ℝ)) • point 1 +
        toEuclideanCLM (𝕜 := ℝ) (((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ + 1)⁻¹)
          (matrixScore 1 0 (point 1)) = toEuclid updated.param := by
  rw [posterior_covariance_matrix, half_apply, updated_state]
  simp only [matrixScore, unit_apply, zero_sub]
  ext i
  norm_num [point, toEuclid]

/-- Specialization of the general discrepancy identity to this actual filter. -/
theorem counterexample_discrepancy :
    (∫ x, x ∂filtered) - toEuclid updated.param = point (1 / 4) := by
  rw [← old_score_expression_eq_adam_parameter]
  have hp : ((1 - (1 / 2 : ℝ)) ^ 2 • (0 : Matrix (Fin 1) (Fin 1) ℝ) + 1).PosDef := by
    simpa only [smul_zero, zero_add] using
      (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
  have h := posterior_mean_old_score_difference (point 1)
    Matrix.PosSemidef.zero Matrix.PosSemidef.one (1 / 2) hp Matrix.PosSemidef.one 0
  simp only [smul_zero, zero_add] at h
  change (∫ x, x ∂transitionDecayPosterior (point 1) 0 1 1 0 (1 / 2)) - _ = _
  rw [h, posterior_covariance_matrix, unit_apply, half_apply]
  ext i
  norm_num [point, toEuclid]

end AdamW.BayesianAdamComparison.Checks
