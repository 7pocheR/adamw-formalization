import AdamW.BayesianQuadratic

/-!
# The L2 side of the Section 3 contrast

The paper does not state how an L2 penalty enters the filter. Read as a penalty added to
each step's loss, the L2 term enters Bayes' rule as the additive log-likelihood term
`-(λ/2)‖x‖²`. The posterior is the Gaussian prior tilted by the penalized log
likelihood, with the actual prior integral as denominator; its Gaussian law is derived,
not assumed. The posterior covariance is applied to the gradient `-λ μ` of the L2 term
at the prior mean, so the change of the posterior mean depends on the posterior
uncertainty. Decay `A = λ I` in the transition instead multiplies the predictive mean
by `1 - λ` for every covariance.

These are properties of the stated Gaussian model. They do not establish that Adam is
this filter, and they do not compare the two regularizers empirically. See
`docs/bayesian-l2.md`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal RealInnerProductSpace MatrixOrder

namespace AdamW.BayesianL2

open AdamW.Bayesian

variable {n : ℕ}

/-! ## Definitions -/

/-- The L2 regularization term `-(λ/2)‖x‖²`, written as an additive log-likelihood term.
Adding `(λ/2)‖x‖²` to a loss subtracts it from the log likelihood. -/
def l2LogPenalty (lam : ℝ) (x : Euclid n) : ℝ := -(lam / 2) * ‖x‖ ^ 2

/-- The quadratic log likelihood of `AdamW.Bayesian` with the L2 term added. -/
def penalizedLogLikelihood (H : Matrix (Fin n) (Fin n) ℝ) (b : Euclid n) (lam : ℝ)
    (x : Euclid n) : ℝ :=
  matrixLogLikelihood H b x + l2LogPenalty lam x

/-- The gradient of `penalizedLogLikelihood` (proved below): the score `H (b - x)` of the
unpenalized likelihood minus `λ x`. -/
def penalizedScore (H : Matrix (Fin n) (Fin n) ℝ) (b : Euclid n) (lam : ℝ)
    (x : Euclid n) : Euclid n :=
  matrixScore H b x - lam • x

/-- Bayes' rule with the penalized log likelihood: the Gaussian prior tilted by it, with
the actual prior integral of the likelihood as denominator. -/
def penalizedPosterior (μ : Euclid n) (C H : Matrix (Fin n) (Fin n) ℝ) (b : Euclid n)
    (lam : ℝ) : Measure (Euclid n) :=
  (multivariateGaussian μ C).tilted (penalizedLogLikelihood H b lam)

/-- Prediction by the transition kernel of `AdamW.Bayesian`, followed by Bayes updating
with the penalized log likelihood. -/
def penalizedFilteringPosterior (m : Euclid n) (S F Q H : Matrix (Fin n) (Fin n) ℝ)
    (b : Euclid n) (lam : ℝ) : Measure (Euclid n) :=
  (prediction m S F Q).tilted (penalizedLogLikelihood H b lam)

/-- One filtering step with the L2 term in the likelihood (the L2 placement of the
coefficient): transition without decay (`A = 0`, drift `I`) and likelihood
`matrixLogLikelihood H b - (λ/2)‖x‖²`. -/
def likelihoodL2Posterior (m : Euclid n) (S Q H : Matrix (Fin n) (Fin n) ℝ)
    (b : Euclid n) (lam : ℝ) : Measure (Euclid n) :=
  penalizedFilteringPosterior m S 1 Q H b lam

/-- One filtering step with the decay in the transition (the decay placement of the
coefficient): `A = λ I` (drift `I - λ I`) and the unpenalized likelihood
`matrixLogLikelihood H b`. -/
def transitionDecayPosterior (m : Euclid n) (S Q H : Matrix (Fin n) (Fin n) ℝ)
    (b : Euclid n) (lam : ℝ) : Measure (Euclid n) :=
  matrixFilteringPosterior m S (1 - lam • 1) Q H b

/-! ## Elementary identities -/

theorem l2LogPenalty_zero : (l2LogPenalty 0 : Euclid n → ℝ) = 0 := by
  funext x
  simp [l2LogPenalty]

theorem penalizedLogLikelihood_zero (H : Matrix (Fin n) (Fin n) ℝ) (b : Euclid n) :
    penalizedLogLikelihood H b 0 = matrixLogLikelihood H b := by
  funext x
  simp [penalizedLogLikelihood, l2LogPenalty]

theorem penalizedScore_zero (H : Matrix (Fin n) (Fin n) ℝ) (b : Euclid n) :
    penalizedScore H b 0 = matrixScore H b := by
  funext x
  simp [penalizedScore]

/-- Without the L2 term the definition is the matrix-input posterior of `AdamW.Bayesian`. -/
theorem penalizedPosterior_zero (μ : Euclid n) (C H : Matrix (Fin n) (Fin n) ℝ)
    (b : Euclid n) : penalizedPosterior μ C H b 0 = matrixPosterior μ C H b := by
  rw [penalizedPosterior, penalizedLogLikelihood_zero]
  rfl

theorem penalizedFilteringPosterior_zero (m : Euclid n) (S F Q H : Matrix (Fin n) (Fin n) ℝ)
    (b : Euclid n) :
    penalizedFilteringPosterior m S F Q H b 0 = matrixFilteringPosterior m S F Q H b := by
  rw [penalizedFilteringPosterior, penalizedLogLikelihood_zero]
  rfl

theorem matrixLogLikelihood_zero_curvature (b : Euclid n) :
    matrixLogLikelihood (0 : Matrix (Fin n) (Fin n) ℝ) b = fun _ => 0 := by
  funext x
  simp [matrixLogLikelihood]

/-- The prediction measure is a probability measure for all matrix arguments. -/
theorem prediction_probability (m : Euclid n) (S F Q : Matrix (Fin n) (Fin n) ℝ) :
    IsProbabilityMeasure (prediction m S F Q) := by
  unfold prediction
  infer_instance

/-! ## Derivatives -/

theorem l2LogPenalty_hasFDerivAt (lam : ℝ) (x : Euclid n) :
    HasFDerivAt (l2LogPenalty lam) (innerSL ℝ (-(lam • x))) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-(lam / 2))
  convert! h using 1
  ext v
  simp only [innerSL_apply_apply, inner_neg_left, real_inner_smul_left,
    _root_.smul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- The penalized score is the gradient of the penalized log likelihood. -/
theorem penalizedLogLikelihood_hasFDerivAt {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (b : Euclid n) (lam : ℝ) (x : Euclid n) :
    HasFDerivAt (penalizedLogLikelihood H b lam) (innerSL ℝ (penalizedScore H b lam x)) x := by
  have h := (matrixLogLikelihood_hasFDerivAt hH b x).add (l2LogPenalty_hasFDerivAt lam x)
  convert! h using 1
  rw [penalizedScore, sub_eq_add_neg, map_add]

/-- A vector representing the derivative of the penalized log likelihood is the
penalized score. -/
theorem penalizedScore_unique {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef)
    (b : Euclid n) (lam : ℝ) (x : Euclid n) {g : Euclid n}
    (hg : HasFDerivAt (penalizedLogLikelihood H b lam) (innerSL ℝ g) x) :
    g = penalizedScore H b lam x := by
  have h := hg.unique (penalizedLogLikelihood_hasFDerivAt hH b lam x)
  apply ext_inner_right ℝ
  intro v
  have hv := congrArg (fun T : Euclid n →L[ℝ] ℝ => T v) h
  simpa only [innerSL_apply_apply] using hv

/-! ## Reduction to the local quadratic posterior -/

/-- The bilinear form `(u, v) ↦ ⟪u, H v⟫` of a Hermitian real matrix is symmetric. -/
theorem inner_toEuclideanCLM_comm {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (u v : Euclid n) :
    inner ℝ u (toEuclideanCLM (𝕜 := ℝ) H v) = inner ℝ (toEuclideanCLM (𝕜 := ℝ) H u) v := by
  have hT : H.transpose = H := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hH.eq
  have hA : (toEuclideanCLM (𝕜 := ℝ) H).adjoint = toEuclideanCLM (𝕜 := ℝ) H := by
    rw [← toEuclideanCLM_transpose, hT]
  rw [← ContinuousLinearMap.adjoint_inner_left, hA]

/-- Expansion about an arbitrary point `μ`: the penalized log likelihood is a constant plus
the local quadratic log weight of `AdamW.BayesianQuadratic` with curvature `H + λ I` and
linear coefficient equal to the penalized score at `μ`. -/
theorem penalizedLogLikelihood_expansion {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (b : Euclid n) (lam : ℝ) (μ x : Euclid n) :
    penalizedLogLikelihood H b lam x =
      penalizedLogLikelihood H b lam μ +
        BayesianQuadratic.logWeight (H + lam • 1) μ (penalizedScore H b lam μ) x := by
  obtain ⟨d, rfl⟩ : ∃ d, x = μ + d := ⟨x - μ, by abel⟩
  have hquad : inner ℝ (μ + d - b) (toEuclideanCLM (𝕜 := ℝ) H (μ + d - b)) =
      inner ℝ d (toEuclideanCLM (𝕜 := ℝ) H d) +
        2 * inner ℝ (toEuclideanCLM (𝕜 := ℝ) H (μ - b)) d +
        inner ℝ (μ - b) (toEuclideanCLM (𝕜 := ℝ) H (μ - b)) := by
    rw [show μ + d - b = d + (μ - b) by abel, map_add, inner_add_left, inner_add_right,
      inner_add_right, inner_toEuclideanCLM_comm hH (μ - b) d,
      real_inner_comm (toEuclideanCLM (𝕜 := ℝ) H (μ - b)) d]
    ring
  have hpen : ‖μ + d‖ ^ 2 = ‖μ‖ ^ 2 + 2 * inner ℝ μ d + ‖d‖ ^ 2 := norm_add_sq_real μ d
  have hlin : inner ℝ (penalizedScore H b lam μ) (μ + d - μ) =
      -inner ℝ (toEuclideanCLM (𝕜 := ℝ) H (μ - b)) d - lam * inner ℝ μ d := by
    rw [show μ + d - μ = d by abel, penalizedScore, matrixScore, inner_sub_left,
      real_inner_smul_left, show b - μ = -(μ - b) by abel, map_neg, inner_neg_left]
  have hcurv : inner ℝ (μ + d - μ) (toEuclideanCLM (𝕜 := ℝ) (H + lam • 1) (μ + d - μ)) =
      inner ℝ d (toEuclideanCLM (𝕜 := ℝ) H d) + lam * ‖d‖ ^ 2 := by
    rw [show μ + d - μ = d by abel, map_add, map_smul, map_one, _root_.add_apply,
      _root_.smul_apply, one_apply_eq_self, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  simp only [penalizedLogLikelihood, l2LogPenalty, matrixLogLikelihood,
    BayesianQuadratic.logWeight]
  rw [hquad, hpen, hlin, hcurv]
  ring

theorem penalizedLogLikelihood_eq_const_add {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (b : Euclid n) (lam : ℝ) (μ : Euclid n) :
    penalizedLogLikelihood H b lam = fun x => penalizedLogLikelihood H b lam μ +
      BayesianQuadratic.logWeight (H + lam • 1) μ (penalizedScore H b lam μ) x :=
  funext (penalizedLogLikelihood_expansion hH b lam μ)

/-- The penalized posterior is literally the local quadratic posterior of
`AdamW.BayesianQuadratic` with curvature `H + λ I` and linear coefficient equal to the
penalized score at the prior mean. Only symmetry of `H` is used. -/
theorem penalizedPosterior_eq_quadraticPosterior {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (μ : Euclid n) (C : Matrix (Fin n) (Fin n) ℝ) (b : Euclid n)
    (lam : ℝ) :
    penalizedPosterior μ C H b lam =
      BayesianQuadratic.posterior μ C (H + lam • 1) (penalizedScore H b lam μ) := by
  rw [penalizedPosterior, penalizedLogLikelihood_eq_const_add hH b lam μ,
    BayesianQuadratic.tilted_const_add]
  rfl

theorem penalizedCurvature_posSemidef {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) : (H + lam • 1).PosSemidef :=
  hH.add ((Matrix.PosSemidef.one (n := Fin n) (R := ℝ)).smul hlam)

theorem penalizedCovariance_posDef {C H : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (hH : H.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) : ((C⁻¹ + (H + lam • 1))⁻¹).PosDef :=
  BayesianQuadratic.posterior_covariance_posDef hC (penalizedCurvature_posSemidef hH hlam)

/-! ## Exact posterior law with the L2 term -/

/-- Gaussian law of the penalized posterior. Hypotheses: positive-definite prior
covariance, positive-semidefinite likelihood precision and nonnegative L2 coefficient. -/
theorem penalizedPosterior_eq_gaussian {C H : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (hH : H.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) (μ b : Euclid n) :
    penalizedPosterior μ C H b lam = multivariateGaussian
      (μ + toEuclideanCLM (𝕜 := ℝ) ((C⁻¹ + (H + lam • 1))⁻¹) (penalizedScore H b lam μ))
      ((C⁻¹ + (H + lam • 1))⁻¹) := by
  rw [penalizedPosterior_eq_quadraticPosterior hH.isHermitian,
    BayesianQuadratic.posterior_eq_gaussian hC (penalizedCurvature_posSemidef hH hlam)]

theorem penalizedPosterior_probability {C H : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (hH : H.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) (μ b : Euclid n) :
    IsProbabilityMeasure (penalizedPosterior μ C H b lam) := by
  rw [penalizedPosterior_eq_gaussian hC hH hlam]
  infer_instance

/-- The actual Bayes normalizer is strictly positive and finite. -/
theorem penalized_normalizer_pos_finite {C H : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (hH : H.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) (μ b : Euclid n) :
    0 < (∫⁻ x, ENNReal.ofReal (Real.exp (penalizedLogLikelihood H b lam x))
      ∂multivariateGaussian μ C) ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (penalizedLogLikelihood H b lam x))
      ∂multivariateGaussian μ C) < ∞ := by
  rw [penalizedLogLikelihood_eq_const_add hH.isHermitian b lam μ]
  exact BayesianQuadratic.normalizer_withConstant_pos_finite hC
    (penalizedCurvature_posSemidef hH hlam) μ _ _

theorem penalizedPosterior_mean {C H : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (hH : H.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) (μ b : Euclid n) :
    (∫ x, x ∂penalizedPosterior μ C H b lam) =
      μ + toEuclideanCLM (𝕜 := ℝ) ((C⁻¹ + (H + lam • 1))⁻¹) (penalizedScore H b lam μ) := by
  rw [penalizedPosterior_eq_gaussian hC hH hlam, integral_id_multivariateGaussian]

theorem penalizedPosterior_covariance {C H : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (hH : H.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) (μ b : Euclid n) (i j : Fin n) :
    cov[fun x => x i, fun x => x j; penalizedPosterior μ C H b lam] =
      (C⁻¹ + (H + lam • 1))⁻¹ i j := by
  rw [penalizedPosterior_eq_gaussian hC hH hlam]
  exact covariance_eval_multivariateGaussian (penalizedCovariance_posDef hC hH hlam).posSemidef i j

/-- Section 3, Equation (3) for the penalized likelihood: the posterior mean is the prior
mean plus the posterior covariance applied to the gradient of the penalized log likelihood
at the prior mean. The gradient is characterized by its derivative property only. -/
theorem penalizedPosterior_mean_of_hasFDerivAt {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) (μ b : Euclid n)
    {g : Euclid n} (hg : HasFDerivAt (penalizedLogLikelihood H b lam) (innerSL ℝ g) μ) :
    (∫ x, x ∂penalizedPosterior μ C H b lam) =
      μ + toEuclideanCLM (𝕜 := ℝ) ((C⁻¹ + (H + lam • 1))⁻¹) g := by
  rw [penalizedScore_unique hH b lam μ hg, penalizedPosterior_mean hC hH hlam]

/-- The gradient `-λ μ` of the L2 term enters the posterior mean through the posterior
covariance, as the summand `-λ Σ_post μ`, where `Σ_post = (C⁻¹ + H + λ I)⁻¹` is the actual
posterior covariance. -/
theorem penalizedPosterior_mean_split {C H : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (hH : H.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) (μ b : Euclid n) :
    (∫ x, x ∂penalizedPosterior μ C H b lam) =
      μ + toEuclideanCLM (𝕜 := ℝ) ((C⁻¹ + (H + lam • 1))⁻¹) (matrixScore H b μ) -
        lam • toEuclideanCLM (𝕜 := ℝ) ((C⁻¹ + (H + lam • 1))⁻¹) μ := by
  rw [penalizedPosterior_mean hC hH hlam, penalizedScore, map_sub, map_smul]
  abel

/-- Exact change caused by the L2 term: the penalized posterior mean minus the unpenalized
posterior mean equals `-λ Σ_post` applied to the unpenalized posterior mean, where
`Σ_post = (C⁻¹ + H + λ I)⁻¹` is the covariance of the penalized posterior. Equivalently the
L2 term multiplies the unpenalized posterior mean by `I - λ Σ_post`. -/
theorem penalizedPosterior_mean_sub {C H : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (hH : H.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) (μ b : Euclid n) :
    (∫ x, x ∂penalizedPosterior μ C H b lam) - (∫ x, x ∂matrixPosterior μ C H b) =
      -(lam • toEuclideanCLM (𝕜 := ℝ) ((C⁻¹ + (H + lam • 1))⁻¹)
        (∫ x, x ∂matrixPosterior μ C H b)) := by
  rw [penalizedPosterior_mean hC hH hlam, matrixPosterior_mean hC hH, penalizedScore]
  have hP : (C⁻¹ + H).PosDef := hC.inv.add_posSemidef hH
  have hPl : (C⁻¹ + (H + lam • 1)).PosDef :=
    hC.inv.add_posSemidef (penalizedCurvature_posSemidef hH hlam)
  have h1 : (C⁻¹ + (H + lam • 1))⁻¹ * (C⁻¹ + (H + lam • 1)) = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hPl.isUnit)
  have h2 : (C⁻¹ + H) * (C⁻¹ + H)⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP.isUnit)
  set T := (C⁻¹ + (H + lam • 1))⁻¹ with hTdef
  set T₀ := (C⁻¹ + H)⁻¹ with hT₀def
  set s := matrixScore H b μ with hsdef
  have hres : T - T₀ = -(lam • (T * T₀)) := by
    have hT : T = T * ((C⁻¹ + H) * T₀) := by rw [h2, mul_one]
    have hT₀ : T₀ = (T * (C⁻¹ + (H + lam • 1))) * T₀ := by rw [h1, one_mul]
    rw [eq_neg_iff_add_eq_zero]
    calc T - T₀ + lam • (T * T₀)
        = T * ((C⁻¹ + H) * T₀) - (T * (C⁻¹ + (H + lam • 1))) * T₀ + lam • (T * T₀) := by
          rw [← hT, ← hT₀]
      _ = 0 := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
          abel
  have hv : toEuclideanCLM (𝕜 := ℝ) T s - toEuclideanCLM (𝕜 := ℝ) T₀ s =
      -(lam • toEuclideanCLM (𝕜 := ℝ) T (toEuclideanCLM (𝕜 := ℝ) T₀ s)) := by
    rw [← _root_.sub_apply, ← map_sub, hres, map_neg, map_smul, _root_.neg_apply,
      _root_.smul_apply, map_mul, mul_apply_eq_comp]
  calc μ + toEuclideanCLM (𝕜 := ℝ) T (s - lam • μ) - (μ + toEuclideanCLM (𝕜 := ℝ) T₀ s)
      = (toEuclideanCLM (𝕜 := ℝ) T s - toEuclideanCLM (𝕜 := ℝ) T₀ s) -
          lam • toEuclideanCLM (𝕜 := ℝ) T μ := by
        rw [map_sub, map_smul]
        abel
    _ = -(lam • toEuclideanCLM (𝕜 := ℝ) T (toEuclideanCLM (𝕜 := ℝ) T₀ s)) -
          lam • toEuclideanCLM (𝕜 := ℝ) T μ := by rw [hv]
    _ = -(lam • toEuclideanCLM (𝕜 := ℝ) T (μ + toEuclideanCLM (𝕜 := ℝ) T₀ s)) := by
        rw [map_add, smul_add]
        abel

/-- Precision-weighted form: the L2 term acts as an additional Gaussian factor centered at
zero with precision `λ I`, so the posterior mean is `Σ_post (C⁻¹ μ + H b)`. -/
theorem penalizedPosterior_mean_information {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) (μ b : Euclid n) :
    (∫ x, x ∂penalizedPosterior μ C H b lam) =
      toEuclideanCLM (𝕜 := ℝ) ((C⁻¹ + (H + lam • 1))⁻¹)
        (toEuclideanCLM (𝕜 := ℝ) C⁻¹ μ + toEuclideanCLM (𝕜 := ℝ) H b) := by
  rw [penalizedPosterior_mean hC hH hlam]
  have hPl : (C⁻¹ + (H + lam • 1)).PosDef :=
    hC.inv.add_posSemidef (penalizedCurvature_posSemidef hH hlam)
  have h1 : (C⁻¹ + (H + lam • 1))⁻¹ * (C⁻¹ + (H + lam • 1)) = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hPl.isUnit)
  set T := (C⁻¹ + (H + lam • 1))⁻¹ with hTdef
  have hμ : μ = toEuclideanCLM (𝕜 := ℝ) T (toEuclideanCLM (𝕜 := ℝ) (C⁻¹ + (H + lam • 1)) μ) := by
    rw [← mul_apply_eq_comp, ← map_mul, h1, map_one, one_apply_eq_self]
  calc μ + toEuclideanCLM (𝕜 := ℝ) T (penalizedScore H b lam μ)
      = toEuclideanCLM (𝕜 := ℝ) T (toEuclideanCLM (𝕜 := ℝ) (C⁻¹ + (H + lam • 1)) μ) +
          toEuclideanCLM (𝕜 := ℝ) T (penalizedScore H b lam μ) := by rw [← hμ]
    _ = toEuclideanCLM (𝕜 := ℝ) T
          (toEuclideanCLM (𝕜 := ℝ) C⁻¹ μ + toEuclideanCLM (𝕜 := ℝ) H b) := by
        rw [← map_add]
        congr 1
        rw [penalizedScore, matrixScore, map_add, map_add, map_smul, map_one, _root_.add_apply,
          _root_.add_apply, _root_.smul_apply, one_apply_eq_self, map_sub]
        abel

/-- With `λ > 0` the L2 term is the same as adding the precision `λ I` to the likelihood
and moving its mode to `(H + λ I)⁻¹ H b`. -/
theorem penalizedPosterior_eq_matrixPosterior {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (μ b : Euclid n) :
    penalizedPosterior μ C H b lam =
      matrixPosterior μ C (H + lam • 1) (toEuclideanCLM (𝕜 := ℝ) ((H + lam • 1)⁻¹ * H) b) := by
  have hK : (H + lam • 1).PosDef :=
    Matrix.PosDef.posSemidef_add hH ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hlam)
  have hKK : (H + lam • 1) * (H + lam • 1)⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hK.isUnit)
  rw [penalizedPosterior_eq_gaussian hC hH hlam.le, matrixPosterior_eq_gaussian hC hK.posSemidef]
  have hs : penalizedScore H b lam μ =
      matrixScore (H + lam • 1) (toEuclideanCLM (𝕜 := ℝ) ((H + lam • 1)⁻¹ * H) b) μ := by
    rw [penalizedScore, matrixScore, matrixScore, map_sub, map_sub, ← mul_apply_eq_comp,
      ← map_mul, ← mul_assoc, hKK, one_mul, map_add, map_smul, map_one, _root_.add_apply,
      _root_.smul_apply, one_apply_eq_self]
    abel
  rw [hs]

/-! ## Applying the L2 term to the prior alone -/

theorem l2LogPenalty_exp_integrable {lam : ℝ} (hlam : 0 ≤ lam) (P : Measure (Euclid n))
    [IsFiniteMeasure P] : Integrable (fun x => Real.exp (l2LogPenalty lam x)) P := by
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact (Real.continuous_exp.comp (by unfold l2LogPenalty; fun_prop)).aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    unfold l2LogPenalty
    rw [neg_mul]
    exact neg_nonpos.mpr (by positivity)

/-- Bayes' rule with the penalized likelihood equals tilting the prior by the L2 term
first and then updating with the unpenalized likelihood. -/
theorem penalizedPosterior_eq_tilted_tilted (μ : Euclid n) (C H : Matrix (Fin n) (Fin n) ℝ)
    (b : Euclid n) {lam : ℝ} (hlam : 0 ≤ lam) :
    penalizedPosterior μ C H b lam =
      ((multivariateGaussian μ C).tilted (l2LogPenalty lam)).tilted (matrixLogLikelihood H b) := by
  rw [tilted_tilted (l2LogPenalty_exp_integrable hlam _), penalizedPosterior]
  congr 1
  funext x
  simp only [penalizedLogLikelihood, Pi.add_apply]
  ring

theorem l2TiltedPrior_eq_penalizedPosterior (μ : Euclid n) (C : Matrix (Fin n) (Fin n) ℝ)
    (b : Euclid n) (lam : ℝ) :
    (multivariateGaussian μ C).tilted (l2LogPenalty lam) = penalizedPosterior μ C 0 b lam := by
  rw [penalizedPosterior]
  congr 1
  funext x
  simp [penalizedLogLikelihood, matrixLogLikelihood]

/-- Tilting the prior `N(μ, C)` by the L2 term gives mean `μ - λ (C⁻¹ + λ I)⁻¹ μ`: the
shrinkage of the prior mean depends on the prior covariance `C`. -/
theorem l2TiltedPrior_eq_gaussian {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) {lam : ℝ}
    (hlam : 0 ≤ lam) (μ : Euclid n) :
    (multivariateGaussian μ C).tilted (l2LogPenalty lam) = multivariateGaussian
      (μ - lam • toEuclideanCLM (𝕜 := ℝ) ((C⁻¹ + lam • 1)⁻¹) μ) ((C⁻¹ + lam • 1)⁻¹) := by
  rw [l2TiltedPrior_eq_penalizedPosterior μ C 0 lam,
    penalizedPosterior_eq_gaussian hC Matrix.PosSemidef.zero hlam, zero_add]
  congr 1
  rw [penalizedScore, matrixScore, map_zero, _root_.zero_apply, zero_sub, map_neg, map_smul,
    ← sub_eq_add_neg]

/-! ## Filtering with the penalized likelihood -/

theorem penalizedFilteringPosterior_eq_penalizedPosterior (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (F : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosSemidef) (H : Matrix (Fin n) (Fin n) ℝ) (b : Euclid n) (lam : ℝ) :
    penalizedFilteringPosterior m S F Q H b lam =
      penalizedPosterior (toEuclideanCLM (𝕜 := ℝ) F m) (F * S * F.transpose + Q) H b lam := by
  rw [penalizedFilteringPosterior, prediction_eq_gaussian m hS F hQ]
  rfl

theorem penalizedFilteringPosterior_eq_gaussian (m : Euclid n)
    {S Q H : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (F : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosSemidef) (hP : (F * S * F.transpose + Q).PosDef) (hH : H.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) (b : Euclid n) :
    penalizedFilteringPosterior m S F Q H b lam = multivariateGaussian
      (toEuclideanCLM (𝕜 := ℝ) F m +
        toEuclideanCLM (𝕜 := ℝ) (((F * S * F.transpose + Q)⁻¹ + (H + lam • 1))⁻¹)
          (penalizedScore H b lam (toEuclideanCLM (𝕜 := ℝ) F m)))
      (((F * S * F.transpose + Q)⁻¹ + (H + lam • 1))⁻¹) := by
  rw [penalizedFilteringPosterior_eq_penalizedPosterior m hS F hQ,
    penalizedPosterior_eq_gaussian hP hH hlam]

/-! ## The two placements of the regularization -/

theorem likelihoodL2Posterior_eq_penalizedPosterior (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (H : Matrix (Fin n) (Fin n) ℝ) (b : Euclid n) (lam : ℝ) :
    likelihoodL2Posterior m S Q H b lam = penalizedPosterior m (S + Q) H b lam := by
  rw [likelihoodL2Posterior, penalizedFilteringPosterior_eq_penalizedPosterior m hS 1 hQ,
    map_one, one_apply_eq_self, one_mul, transpose_one, mul_one]

/-- Law of the L2 placement. The prior of the step is the prediction `N(m, S + Q)`. -/
theorem likelihoodL2Posterior_eq_gaussian (m : Euclid n) {S Q H : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (hSQ : (S + Q).PosDef) (hH : H.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) (b : Euclid n) :
    likelihoodL2Posterior m S Q H b lam = multivariateGaussian
      (m + toEuclideanCLM (𝕜 := ℝ) (((S + Q)⁻¹ + (H + lam • 1))⁻¹) (penalizedScore H b lam m))
      (((S + Q)⁻¹ + (H + lam • 1))⁻¹) := by
  rw [likelihoodL2Posterior_eq_penalizedPosterior m hS hQ,
    penalizedPosterior_eq_gaussian hSQ hH hlam]

theorem likelihoodL2Posterior_mean (m : Euclid n) {S Q H : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (hSQ : (S + Q).PosDef) (hH : H.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) (b : Euclid n) :
    (∫ x, x ∂likelihoodL2Posterior m S Q H b lam) =
      m + toEuclideanCLM (𝕜 := ℝ) (((S + Q)⁻¹ + (H + lam • 1))⁻¹) (penalizedScore H b lam m) := by
  rw [likelihoodL2Posterior_eq_gaussian m hS hQ hSQ hH hlam, integral_id_multivariateGaussian]

theorem likelihoodL2Posterior_covariance (m : Euclid n) {S Q H : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (hSQ : (S + Q).PosDef) (hH : H.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) (b : Euclid n) (i j : Fin n) :
    cov[fun x => x i, fun x => x j; likelihoodL2Posterior m S Q H b lam] =
      ((S + Q)⁻¹ + (H + lam • 1))⁻¹ i j := by
  rw [likelihoodL2Posterior_eq_penalizedPosterior m hS hQ]
  exact penalizedPosterior_covariance hSQ hH hlam m b i j

/-- In the L2 placement the regularization multiplies the unregularized posterior mean of
the same step by `I - λ Σ_post`, where `Σ_post` is the posterior covariance of the L2
placement. -/
theorem likelihoodL2Posterior_mean_sub (m : Euclid n) {S Q H : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (hSQ : (S + Q).PosDef) (hH : H.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) (b : Euclid n) :
    (∫ x, x ∂likelihoodL2Posterior m S Q H b lam) -
        (∫ x, x ∂likelihoodL2Posterior m S Q H b 0) =
      -(lam • toEuclideanCLM (𝕜 := ℝ) (((S + Q)⁻¹ + (H + lam • 1))⁻¹)
        (∫ x, x ∂likelihoodL2Posterior m S Q H b 0)) := by
  rw [likelihoodL2Posterior_eq_penalizedPosterior m hS hQ,
    likelihoodL2Posterior_eq_penalizedPosterior m hS hQ, penalizedPosterior_zero]
  exact penalizedPosterior_mean_sub hSQ hH hlam m b

theorem decayDrift_apply (lam : ℝ) (m : Euclid n) :
    toEuclideanCLM (𝕜 := ℝ) (1 - lam • 1) m = (1 - lam) • m := by
  rw [map_sub, map_smul, map_one, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
    sub_smul, one_smul]

theorem decayDrift_covariance (lam : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (1 - lam • 1) * S * (1 - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).transpose =
      (1 - lam) ^ 2 • S := by
  have hF : (1 : Matrix (Fin n) (Fin n) ℝ) - lam • 1 = (1 - lam) • 1 := by
    rw [sub_smul, one_smul]
  rw [hF]
  simp [Matrix.transpose_smul, smul_smul, pow_two]

/-- The prior of the decay placement is the actual prediction with drift `I - λ I`; its mean
is `(1 - λ) m` for all positive-semidefinite `S` and `Q`, independently of the uncertainty. -/
theorem transitionDecay_prediction_mean (m : Euclid n) {S Q : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (lam : ℝ) :
    (∫ x, x ∂prediction m S (1 - lam • 1) Q) = (1 - lam) • m := by
  rw [prediction_mean m hS _ hQ, decayDrift_apply]

theorem transitionDecay_prediction_eq_gaussian (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef) (lam : ℝ) :
    prediction m S (1 - lam • 1) Q = multivariateGaussian ((1 - lam) • m) ((1 - lam) ^ 2 • S + Q) := by
  rw [prediction_eq_gaussian m hS _ hQ, decayDrift_apply, decayDrift_covariance]

/-- The decay placement is the unpenalized Bayes update of the decayed prediction. -/
theorem transitionDecayPosterior_eq_penalizedPosterior (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (H : Matrix (Fin n) (Fin n) ℝ) (b : Euclid n) (lam : ℝ) :
    transitionDecayPosterior m S Q H b lam =
      penalizedPosterior ((1 - lam) • m) ((1 - lam) ^ 2 • S + Q) H b 0 := by
  rw [transitionDecayPosterior, matrixFilteringPosterior_eq_matrixPosterior m hS _ hQ,
    decayDrift_apply, decayDrift_covariance, penalizedPosterior_zero]

/-- Law of the decay placement. -/
theorem transitionDecayPosterior_eq_gaussian (m : Euclid n) {S Q H : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) {lam : ℝ}
    (hP : ((1 - lam) ^ 2 • S + Q).PosDef) (hH : H.PosSemidef) (b : Euclid n) :
    transitionDecayPosterior m S Q H b lam = multivariateGaussian
      ((1 - lam) • m + toEuclideanCLM (𝕜 := ℝ) ((((1 - lam) ^ 2 • S + Q)⁻¹ + H)⁻¹)
        (matrixScore H b ((1 - lam) • m)))
      ((((1 - lam) ^ 2 • S + Q)⁻¹ + H)⁻¹) := by
  rw [transitionDecayPosterior_eq_penalizedPosterior m hS hQ,
    penalizedPosterior_zero, matrixPosterior_eq_gaussian hP hH]

theorem transitionDecayPosterior_mean (m : Euclid n) {S Q H : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) {lam : ℝ}
    (hP : ((1 - lam) ^ 2 • S + Q).PosDef) (hH : H.PosSemidef) (b : Euclid n) :
    (∫ x, x ∂transitionDecayPosterior m S Q H b lam) =
      (1 - lam) • m + toEuclideanCLM (𝕜 := ℝ) ((((1 - lam) ^ 2 • S + Q)⁻¹ + H)⁻¹)
        (matrixScore H b ((1 - lam) • m)) := by
  rw [transitionDecayPosterior_eq_gaussian m hS hQ hP hH, integral_id_multivariateGaussian]

theorem transitionDecayPosterior_covariance (m : Euclid n) {S Q H : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) {lam : ℝ}
    (hP : ((1 - lam) ^ 2 • S + Q).PosDef) (hH : H.PosSemidef) (b : Euclid n) (i j : Fin n) :
    cov[fun x => x i, fun x => x j; transitionDecayPosterior m S Q H b lam] =
      (((1 - lam) ^ 2 • S + Q)⁻¹ + H)⁻¹ i j := by
  rw [transitionDecayPosterior_eq_gaussian m hS hQ hP hH]
  exact covariance_eval_multivariateGaussian (hP.inv.add_posSemidef hH).inv.posSemidef i j

/-- Exact difference of the two placements, with data, for an L2 coefficient `κ` and a
decay rate `λ`. -/
theorem placements_mean_sub (m : Euclid n) {S Q H : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (hSQ : (S + Q).PosDef) (hH : H.PosSemidef)
    {kappa lam : ℝ} (hk : 0 ≤ kappa) (hP : ((1 - lam) ^ 2 • S + Q).PosDef) (b : Euclid n) :
    (∫ x, x ∂likelihoodL2Posterior m S Q H b kappa) -
        (∫ x, x ∂transitionDecayPosterior m S Q H b lam) =
      lam • m +
        toEuclideanCLM (𝕜 := ℝ) (((S + Q)⁻¹ + (H + kappa • 1))⁻¹) (penalizedScore H b kappa m) -
        toEuclideanCLM (𝕜 := ℝ) ((((1 - lam) ^ 2 • S + Q)⁻¹ + H)⁻¹)
          (matrixScore H b ((1 - lam) • m)) := by
  rw [likelihoodL2Posterior_mean m hS hQ hSQ hH hk, transitionDecayPosterior_mean m hS hQ hP hH,
    sub_smul, one_smul]
  abel

/-- With zero likelihood precision the decay placement is the decayed prediction itself;
no definiteness hypothesis is needed. -/
theorem transitionDecayPosterior_zero_precision (m : Euclid n)
    (S Q : Matrix (Fin n) (Fin n) ℝ) (b : Euclid n) (lam : ℝ) :
    transitionDecayPosterior m S Q 0 b lam = prediction m S (1 - lam • 1) Q := by
  have := prediction_probability m S (1 - lam • 1) Q
  rw [transitionDecayPosterior, matrixFilteringPosterior, matrixLogLikelihood_zero_curvature]
  exact tilted_const _ 0

theorem likelihoodL2Posterior_mean_zero_precision (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (hSQ : (S + Q).PosDef) {kappa : ℝ} (hk : 0 ≤ kappa) (b : Euclid n) :
    (∫ x, x ∂likelihoodL2Posterior m S Q 0 b kappa) =
      m - kappa • toEuclideanCLM (𝕜 := ℝ) (((S + Q)⁻¹ + kappa • 1)⁻¹) m := by
  rw [likelihoodL2Posterior_mean m hS hQ hSQ Matrix.PosSemidef.zero hk, zero_add,
    penalizedScore, matrixScore, map_zero, _root_.zero_apply, zero_sub, map_neg, map_smul,
    ← sub_eq_add_neg]

/-- Exact difference of the two placements without data (zero likelihood precision):
`(λ I - κ Σ_post) m`, where `Σ_post = ((S + Q)⁻¹ + κ I)⁻¹` is the posterior covariance of
the L2 placement. -/
theorem placements_mean_sub_zero_precision (m : Euclid n) {S Q : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (hSQ : (S + Q).PosDef) {kappa lam : ℝ}
    (hk : 0 ≤ kappa) (b : Euclid n) :
    (∫ x, x ∂likelihoodL2Posterior m S Q 0 b kappa) -
        (∫ x, x ∂transitionDecayPosterior m S Q 0 b lam) =
      toEuclideanCLM (𝕜 := ℝ) (lam • 1 - kappa • ((S + Q)⁻¹ + kappa • 1)⁻¹) m := by
  rw [likelihoodL2Posterior_mean_zero_precision m hS hQ hSQ hk b,
    transitionDecayPosterior_zero_precision, transitionDecay_prediction_mean m hS hQ lam,
    map_sub, map_smul, map_smul, map_one, _root_.sub_apply, _root_.smul_apply,
    _root_.smul_apply, one_apply_eq_self, sub_smul, one_smul]
  abel

/-- Without data, an L2 coefficient `κ` and a decay rate `λ` give the same posterior mean
for every `m` exactly when `κ Σ_post = λ I`, where `Σ_post` is the posterior covariance of the
L2 placement. For `κ > 0` this says `Σ_post = (λ/κ) I`: a decay rate reproducing the L2 mean
for every `m` exists only when `Σ_post` is a scalar multiple of the identity. -/
theorem placements_mean_eq_iff_zero_precision {S Q : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (hSQ : (S + Q).PosDef) {kappa lam : ℝ}
    (hk : 0 ≤ kappa) (b : Euclid n) :
    (∀ m : Euclid n, (∫ x, x ∂likelihoodL2Posterior m S Q 0 b kappa) =
        (∫ x, x ∂transitionDecayPosterior m S Q 0 b lam)) ↔
      kappa • ((S + Q)⁻¹ + kappa • 1)⁻¹ = lam • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  constructor
  · intro h
    have h0 : toEuclideanCLM (𝕜 := ℝ) (lam • 1 - kappa • ((S + Q)⁻¹ + kappa • 1)⁻¹) = 0 := by
      ext1 m
      rw [← placements_mean_sub_zero_precision m hS hQ hSQ hk b, h m, sub_self,
        _root_.zero_apply]
    have h1 := (map_eq_zero_iff _ (toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).injective).mp h0
    exact (sub_eq_zero.mp h1).symm
  · intro h m
    rw [← sub_eq_zero, placements_mean_sub_zero_precision m hS hQ hSQ hk b, h, sub_self,
      map_zero, _root_.zero_apply]

/-- Without data and with the same coefficient `λ` in both placements, the posterior means
agree for every `m` exactly when `λ = 0` or the posterior covariance of the L2 placement is
the identity. -/
theorem placements_mean_eq_iff_same_coefficient {S Q : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (hSQ : (S + Q).PosDef) {lam : ℝ}
    (hlam : 0 ≤ lam) (b : Euclid n) :
    (∀ m : Euclid n, (∫ x, x ∂likelihoodL2Posterior m S Q 0 b lam) =
        (∫ x, x ∂transitionDecayPosterior m S Q 0 b lam)) ↔
      lam = 0 ∨ ((S + Q)⁻¹ + lam • 1)⁻¹ = 1 := by
  rw [placements_mean_eq_iff_zero_precision hS hQ hSQ hlam b]
  constructor
  · intro h
    by_cases h0 : lam = 0
    · exact Or.inl h0
    · exact Or.inr (smul_right_injective (Matrix (Fin n) (Fin n) ℝ) h0 h)
  · rintro (h0 | h1)
    · rw [h0, zero_smul, zero_smul]
    · rw [h1]

/-- Without data, if two diagonal entries of the posterior covariance of the L2 placement
differ (two coordinates with different posterior variances, see
`likelihoodL2Posterior_covariance`) and `κ ≠ 0`, then for every decay rate `λ` some mean `m`
gives different posterior means in the two placements. -/
theorem no_decay_rate_of_unequal_variances {S Q : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (hSQ : (S + Q).PosDef) {kappa : ℝ}
    (hk : 0 ≤ kappa) (hk0 : kappa ≠ 0) (b : Euclid n) {i j : Fin n}
    (hij : ((S + Q)⁻¹ + kappa • 1)⁻¹ i i ≠ ((S + Q)⁻¹ + kappa • 1)⁻¹ j j) (lam : ℝ) :
    ∃ m : Euclid n, (∫ x, x ∂likelihoodL2Posterior m S Q 0 b kappa) ≠
      (∫ x, x ∂transitionDecayPosterior m S Q 0 b lam) := by
  by_contra h
  have h' : ∀ m : Euclid n, (∫ x, x ∂likelihoodL2Posterior m S Q 0 b kappa) =
      (∫ x, x ∂transitionDecayPosterior m S Q 0 b lam) := fun m => by
    by_contra hm
    exact h ⟨m, hm⟩
  have hM := (placements_mean_eq_iff_zero_precision hS hQ hSQ hk b).mp h'
  have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hM
  have hj := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j j) hM
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hi hj
  exact hij (mul_left_cancel₀ hk0 (hi.trans hj.symm))

/-- Degenerate agreement without data: if the posterior covariance of the L2 placement is
`s I`, the L2 coefficient `κ` and the decay rate `κ s` give the same posterior mean. -/
theorem placements_mean_eq_of_isotropic {S Q : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (hSQ : (S + Q).PosDef) {kappa s : ℝ}
    (hk : 0 ≤ kappa) (hiso : ((S + Q)⁻¹ + kappa • 1)⁻¹ = s • 1) (b m : Euclid n) :
    (∫ x, x ∂likelihoodL2Posterior m S Q 0 b kappa) =
      (∫ x, x ∂transitionDecayPosterior m S Q 0 b (kappa * s)) :=
  (placements_mean_eq_iff_zero_precision hS hQ hSQ hk b).mpr (by rw [hiso, smul_smul]) m

/-- Degenerate agreement with data: at coefficient zero the two placements are the same
measure (the unregularized filtering posterior); no hypothesis is needed. -/
theorem placements_eq_of_zero (m : Euclid n) (S Q H : Matrix (Fin n) (Fin n) ℝ)
    (b : Euclid n) :
    likelihoodL2Posterior m S Q H b 0 = transitionDecayPosterior m S Q H b 0 := by
  rw [likelihoodL2Posterior, penalizedFilteringPosterior_zero, transitionDecayPosterior,
    zero_smul, sub_zero]

/-! ## Independent coordinates -/

theorem inv_diagonal_of_ne_zero {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
  apply inv_eq_right_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (hd i)

theorem toEuclideanCLM_diagonal_apply (d : Fin n → ℝ) (x : Euclid n) (i : Fin n) :
    toEuclideanCLM (𝕜 := ℝ) (diagonal d) x i = d i * x i := by
  change (diagonal d *ᵥ WithLp.ofLp x) i = d i * x i
  rw [mulVec_diagonal]

theorem penalizedCovariance_diagonal {c h : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hh : ∀ i, 0 ≤ h i) {lam : ℝ} (hlam : 0 ≤ lam) :
    ((diagonal c)⁻¹ + (diagonal h + lam • 1))⁻¹ =
      diagonal (fun i => ((c i)⁻¹ + h i + lam)⁻¹) := by
  rw [inv_diagonal_of_ne_zero (fun i => (hc i).ne'), smul_one_eq_diagonal, diagonal_add,
    diagonal_add, inv_diagonal_of_ne_zero]
  · congr 1
    funext i
    rw [add_assoc]
  · intro i
    exact (add_pos_of_pos_of_nonneg (inv_pos.mpr (hc i)) (add_nonneg (hh i) hlam)).ne'

/-- Independent coordinates: coordinate `i` of the penalized posterior mean. The summand of
the L2 term is `-λ t_i μ_i`, where `t_i = (1/c_i + h_i + λ)⁻¹` is the posterior variance of
coordinate `i` (`penalizedPosterior_variance_diagonal`). -/
theorem penalizedPosterior_mean_diagonal {c h : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hh : ∀ i, 0 ≤ h i) {lam : ℝ} (hlam : 0 ≤ lam) (μ b : Euclid n) (i : Fin n) :
    (∫ x, x ∂penalizedPosterior μ (diagonal c) (diagonal h) b lam) i =
      μ i + ((c i)⁻¹ + h i + lam)⁻¹ * (h i * (b i - μ i)) -
        lam * ((c i)⁻¹ + h i + lam)⁻¹ * μ i := by
  have hC : (diagonal c).PosDef := Matrix.PosDef.diagonal hc
  have hH : (diagonal h).PosSemidef := Matrix.PosSemidef.diagonal (fun i => hh i)
  rw [penalizedPosterior_mean_split hC hH hlam, penalizedCovariance_diagonal hc hh hlam]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, matrixScore,
    toEuclideanCLM_diagonal_apply]
  ring

theorem penalizedPosterior_variance_diagonal {c h : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hh : ∀ i, 0 ≤ h i) {lam : ℝ} (hlam : 0 ≤ lam) (μ b : Euclid n) (i : Fin n) :
    Var[fun x => x i; penalizedPosterior μ (diagonal c) (diagonal h) b lam] =
      ((c i)⁻¹ + h i + lam)⁻¹ := by
  have hC : (diagonal c).PosDef := Matrix.PosDef.diagonal hc
  have hH : (diagonal h).PosSemidef := Matrix.PosSemidef.diagonal (fun i => hh i)
  rw [penalizedPosterior_eq_gaussian hC hH hlam,
    variance_eval_multivariateGaussian (penalizedCovariance_posDef hC hH hlam).posSemidef,
    penalizedCovariance_diagonal hc hh hlam, diagonal_apply_eq]

/-- Independent coordinates without data: the L2 placement multiplies coordinate `i` of the
mean by `1 - κ t_i`, where `t_i = (1/(s_i + q_i) + κ)⁻¹` is the posterior variance of that
coordinate, whereas the decay placement multiplies every coordinate by `1 - λ`
(`transitionDecay_prediction_mean`). -/
theorem likelihoodL2Posterior_mean_diagonal_zero_precision {s q : Fin n → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hq : ∀ i, 0 ≤ q i) (hsq : ∀ i, 0 < s i + q i) {kappa : ℝ}
    (hk : 0 ≤ kappa) (m b : Euclid n) (i : Fin n) :
    (∫ x, x ∂likelihoodL2Posterior m (diagonal s) (diagonal q) 0 b kappa) i =
      (1 - kappa * ((s i + q i)⁻¹ + kappa)⁻¹) * m i := by
  rw [likelihoodL2Posterior_eq_penalizedPosterior m (Matrix.posSemidef_diagonal_iff.mpr hs)
    (Matrix.posSemidef_diagonal_iff.mpr hq), diagonal_add, ← diagonal_zero,
    penalizedPosterior_mean_diagonal hsq (fun _ => le_rfl) hk]
  simp only [add_zero, zero_mul, mul_zero]
  ring

end AdamW.BayesianL2
