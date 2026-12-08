import AdamW.Algebra
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Gaussian filtering for AdamW Section 3

The transition is a Markov kernel. Prediction is integration of that kernel
against the previous distribution. Covariance hypotheses are explicit, since
`multivariateGaussian` does not interpret a non-positive-semidefinite matrix
as a covariance. See `docs/bayesian.md` for the precise source correspondence.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal RealInnerProductSpace MatrixOrder

namespace AdamW.Bayesian

abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Conversion from the shared optimizer vector representation. -/
def toEuclid {n : ℕ} (x : Vec n) : Euclid n := WithLp.toLp 2 x

/-- Conversion back to the shared optimizer vector representation. -/
def fromEuclid {n : ℕ} (x : Euclid n) : Vec n := WithLp.ofLp x

@[simp] theorem from_toEuclid {n : ℕ} (x : Vec n) :
    fromEuclid (toEuclid x) = x := rfl

@[simp] theorem to_fromEuclid {n : ℕ} (x : Euclid n) :
    toEuclid (fromEuclid x) = x := rfl

variable {n : ℕ}

theorem gaussian_map_linear (m : Euclid n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (F : Matrix (Fin n) (Fin n) ℝ) :
    (multivariateGaussian m S).map (toEuclideanCLM (𝕜 := ℝ) F) =
      multivariateGaussian (toEuclideanCLM (𝕜 := ℝ) F m) (F * S * F.transpose) := by
  have hFS : (F * S * F.transpose).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same F
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id]
    simp
  · ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS, covarianceBilin_multivariateGaussian hFS]
    rw [← inner_toEuclideanCLM, ← inner_toEuclideanCLM,
      ContinuousLinearMap.adjoint_inner_left]
    congr 1
    have hstar : toEuclideanCLM (𝕜 := ℝ) F.transpose =
        (toEuclideanCLM (𝕜 := ℝ) F).adjoint := by
      change toEuclideanCLM (𝕜 := ℝ) F.transpose = star (toEuclideanCLM (𝕜 := ℝ) F)
      exact (congrArg (toEuclideanCLM (𝕜 := ℝ))
        (conjTranspose_eq_transpose_of_trivial F)).symm.trans
        (map_star (toEuclideanCLM (𝕜 := ℝ)) F)
    simp only [map_mul, mul_apply_eq_comp, hstar]

theorem gaussian_convolution (m u : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef) :
    (multivariateGaussian m S) ∗ (multivariateGaussian u Q) =
      multivariateGaussian (m + u) (S + Q) := by
  apply Measure.ext_of_charFun
  ext x
  rw [charFun_conv, charFun_multivariateGaussian hS, charFun_multivariateGaussian hQ,
    charFun_multivariateGaussian (hS.add hQ), ← Complex.exp_add]
  congr 1
  simp only [inner_add_right, add_mulVec, dotProduct_add, Complex.ofReal_add]
  ring

/-- The state transition with linear drift `F` and independent Gaussian noise. -/
def transition (F Q : Matrix (Fin n) (Fin n) ℝ) : Kernel (Euclid n) (Euclid n) :=
  (Kernel.id ×ₖ Kernel.const (Euclid n) (multivariateGaussian 0 Q)).map
    (fun p : Euclid n × Euclid n => toEuclideanCLM (𝕜 := ℝ) F p.1 + p.2)

instance transition_isMarkov (F Q : Matrix (Fin n) (Fin n) ℝ) :
    IsMarkovKernel (transition F Q) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem transition_apply (F Q : Matrix (Fin n) (Fin n) ℝ) (x : Euclid n) :
    transition F Q x = multivariateGaussian (toEuclideanCLM (𝕜 := ℝ) F x) Q := by
  rw [transition, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  unfold multivariateGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext z
  simp

/-- One-step prediction is the actual marginal obtained by kernel integration. -/
def prediction (m : Euclid n) (S F Q : Matrix (Fin n) (Fin n) ℝ) : Measure (Euclid n) :=
  transition F Q ∘ₘ multivariateGaussian m S

theorem prediction_eq_gaussian (m : Euclid n) {S Q : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (F : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) :
    prediction m S F Q =
      multivariateGaussian (toEuclideanCLM (𝕜 := ℝ) F m) (F * S * F.transpose + Q) := by
  have hm : (F * S * F.transpose).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same F
  have heq : prediction m S F Q =
      ((multivariateGaussian m S).map (toEuclideanCLM (𝕜 := ℝ) F)) ∗
        multivariateGaussian 0 Q := by
    rw [prediction, transition, ← Measure.map_comp _ _ (by fun_prop),
      ← Measure.compProd_eq_comp_prod, Measure.compProd_const]
    rw [Measure.conv]
    conv_rhs => rw [← Measure.map_id (μ := multivariateGaussian 0 Q)]
    rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [heq, gaussian_map_linear m hS F, gaussian_convolution _ _ hm hQ, add_zero]

theorem prediction_mean (m : Euclid n) {S Q : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (F : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) :
    ∫ x, x ∂prediction m S F Q = toEuclideanCLM (𝕜 := ℝ) F m := by
  rw [prediction_eq_gaussian m hS F hQ, integral_id_multivariateGaussian]

theorem prediction_covariance (m : Euclid n) {S Q : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (F : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (i j : Fin n) :
    cov[fun x => x i, fun x => x j; prediction m S F Q] = (F * S * F.transpose + Q) i j := by
  rw [prediction_eq_gaussian m hS F hQ]
  apply covariance_eval_multivariateGaussian
  have hm : (F * S * F.transpose).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same F
  exact hm.add hQ

/-- `A = λ I` yields decay of the predictive mean, for every valid covariance. -/
theorem prediction_mean_decay (m : Vec n) {S Q : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (lam : ℝ) :
    fromEuclid (∫ x, x ∂prediction (toEuclid m) S (1 - lam • 1) Q) = (1 - lam) • m := by
  rw [prediction_mean _ hS _ hQ]
  simp [fromEuclid, toEuclid, sub_smul]

/-! ## A conjugate quadratic likelihood in one coordinate

`p` is prior precision and `r` is likelihood precision. Zero likelihood precision
is permitted; prior precision must be strictly positive. The likelihood is
unnormalized as a function of the parameter, as permitted in Bayes' rule.
-/

def scalarLogLikelihood (r : ℝ≥0) (a x : ℝ) : ℝ := -(r : ℝ) * (x - a) ^ 2 / 2

def scalarUpdatedMean (p r : ℝ≥0) (m a : ℝ) : ℝ :=
  ((p : ℝ) * m + (r : ℝ) * a) / (p + r : ℝ≥0)

def scalarNormalizer (p r : ℝ≥0) (m a : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * ((p + r : ℝ≥0)⁻¹ : ℝ≥0)) /
    Real.sqrt (2 * Real.pi * (p⁻¹ : ℝ≥0)) *
    Real.exp (-((p : ℝ) * r) * (m - a) ^ 2 / (2 * (p + r : ℝ≥0)))

theorem scalarNormalizer_pos {p : ℝ≥0} (hp : 0 < p) (r : ℝ≥0) (m a : ℝ) :
    0 < scalarNormalizer p r m a := by
  unfold scalarNormalizer
  positivity

theorem scalar_complete_square {p : ℝ≥0} (hp : 0 < p) (r : ℝ≥0) (m a x : ℝ) :
    -(x - m) ^ 2 / (2 * (p⁻¹ : ℝ≥0)) + scalarLogLikelihood r a x =
      -((p : ℝ) * r) * (m - a) ^ 2 / (2 * (p + r : ℝ≥0)) -
        (x - scalarUpdatedMean p r m a) ^ 2 / (2 * ((p + r : ℝ≥0)⁻¹ : ℝ≥0)) := by
  have hp' : (p : ℝ) ≠ 0 := ne_of_gt (by exact hp)
  have hs : (p : ℝ) + r ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hp r.2)
  simp only [scalarLogLikelihood, scalarUpdatedMean, NNReal.coe_inv, NNReal.coe_add]
  field_simp
  ring

/-- Completing the square as an equality of actual Gaussian densities. -/
theorem scalar_density_product {p : ℝ≥0} (hp : 0 < p) (r : ℝ≥0) (m a x : ℝ) :
    gaussianPDFReal m p⁻¹ x * Real.exp (scalarLogLikelihood r a x) =
      scalarNormalizer p r m a *
        gaussianPDFReal (scalarUpdatedMean p r m a) (p + r)⁻¹ x := by
  have hs : (0 : ℝ) < Real.sqrt (2 * Real.pi * ((p + r : ℝ≥0)⁻¹ : ℝ≥0)) := by
    positivity
  simp only [gaussianPDFReal]
  rw [mul_assoc, ← Real.exp_add, scalar_complete_square hp, sub_eq_add_neg, Real.exp_add]
  unfold scalarNormalizer
  field_simp

theorem scalar_likelihood_integrable (p r : ℝ≥0) (m a : ℝ) :
    Integrable (fun x => Real.exp (scalarLogLikelihood r a x)) (gaussianReal m p⁻¹) := by
  refine (integrable_const (1 : ℝ)).mono' (by unfold scalarLogLikelihood; fun_prop) ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  unfold scalarLogLikelihood
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r.2) (sq_nonneg _)) (by norm_num)

/-- The denominator is computed by integrating the likelihood against the prior. -/
theorem scalar_normalizer_integral {p : ℝ≥0} (hp : 0 < p) (r : ℝ≥0) (m a : ℝ) :
    (∫ x, Real.exp (scalarLogLikelihood r a x) ∂gaussianReal m p⁻¹) =
      scalarNormalizer p r m a := by
  rw [integral_gaussianReal_eq_integral_smul (inv_ne_zero hp.ne')]
  simp only [smul_eq_mul]
  simp_rw [scalar_density_product hp]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (inv_ne_zero (by positivity)), mul_one]

/-- Bayes' rule, with its denominator given by the actual prior integral. -/
def scalarPosterior (p r : ℝ≥0) (m a : ℝ) : Measure ℝ :=
  (gaussianReal m p⁻¹).tilted (scalarLogLikelihood r a)

theorem scalarPosterior_eq_gaussian {p : ℝ≥0} (hp : 0 < p) (r : ℝ≥0) (m a : ℝ) :
    scalarPosterior p r m a = gaussianReal (scalarUpdatedMean p r m a) (p + r)⁻¹ := by
  rw [scalarPosterior, Measure.tilted, scalar_normalizer_integral hp,
    gaussianReal_of_var_ne_zero _ (inv_ne_zero hp.ne'),
    gaussianReal_of_var_ne_zero _ (inv_ne_zero (by positivity))]
  rw [← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold scalarLogLikelihood; fun_prop)]
  apply withDensity_congr_ae
  filter_upwards [] with x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [← mul_div_assoc, scalar_density_product hp]
  field_simp [(scalarNormalizer_pos hp r m a).ne']

theorem scalarPosterior_probability {p : ℝ≥0} (hp : 0 < p) (r : ℝ≥0) (m a : ℝ) :
    IsProbabilityMeasure (scalarPosterior p r m a) := by
  rw [scalarPosterior_eq_gaussian hp]
  infer_instance

theorem scalarPosterior_mean {p : ℝ≥0} (hp : 0 < p) (r : ℝ≥0) (m a : ℝ) :
    (∫ x, x ∂scalarPosterior p r m a) = m + ((p + r : ℝ≥0)⁻¹ : ℝ≥0) * (r * (a - m)) := by
  rw [scalarPosterior_eq_gaussian hp, integral_id_gaussianReal]
  have hs : (p : ℝ) + r ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hp r.2)
  simp only [scalarUpdatedMean, NNReal.coe_inv, NNReal.coe_add]
  field_simp
  ring

theorem scalarPosterior_variance {p : ℝ≥0} (hp : 0 < p) (r : ℝ≥0) (m a : ℝ) :
    Var[id; scalarPosterior p r m a] = ((p + r : ℝ≥0)⁻¹ : ℝ≥0) := by
  rw [scalarPosterior_eq_gaussian hp, variance_id_gaussianReal]

theorem scalarLogLikelihood_hasDerivAt (r : ℝ≥0) (a x : ℝ) :
    HasDerivAt (scalarLogLikelihood r a) (r * (a - x)) x := by
  convert! (((hasDerivAt_id x).sub_const a).pow 2).const_mul (-(r : ℝ) / 2) using 1
  · ext z
    simp [scalarLogLikelihood]
    ring
  · norm_num
    ring

theorem scalarPosterior_mean_score {p : ℝ≥0} (hp : 0 < p) (r : ℝ≥0) (m a : ℝ) :
    (∫ x, x ∂scalarPosterior p r m a) =
      m + Var[id; scalarPosterior p r m a] * deriv (scalarLogLikelihood r a) m := by
  rw [scalarPosterior_mean hp, scalarPosterior_variance hp,
    (scalarLogLikelihood_hasDerivAt r a m).deriv]

/-! ## Finite products and changes of coordinates -/

def diagonalPrior (p : Fin n → ℝ≥0) (m : Vec n) : Measure (Vec n) :=
  Measure.pi (fun i => gaussianReal (m i) (p i)⁻¹)

def diagonalLogLikelihood (r : Fin n → ℝ≥0) (a x : Vec n) : ℝ :=
  ∑ i, scalarLogLikelihood (r i) (a i) (x i)

def diagonalNormalizer (p r : Fin n → ℝ≥0) (m a : Vec n) : ℝ :=
  ∏ i, scalarNormalizer (p i) (r i) (m i) (a i)

def diagonalPosterior (p r : Fin n → ℝ≥0) (m a : Vec n) : Measure (Vec n) :=
  (diagonalPrior p m).tilted (diagonalLogLikelihood r a)

theorem diagonal_normalizer_integral {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i)
    (r : Fin n → ℝ≥0) (m a : Vec n) :
    (∫ x, Real.exp (diagonalLogLikelihood r a x) ∂diagonalPrior p m) =
      diagonalNormalizer p r m a := by
  simp only [diagonalLogLikelihood, Real.exp_sum, diagonalPrior, diagonalNormalizer]
  rw [integral_fintype_prod_eq_prod (fun i x => Real.exp (scalarLogLikelihood (r i) (a i) x))]
  simp_rw [scalar_normalizer_integral (hp _)]

theorem diagonalNormalizer_pos {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i)
    (r : Fin n → ℝ≥0) (m a : Vec n) : 0 < diagonalNormalizer p r m a := by
  exact Finset.prod_pos (fun i _ => scalarNormalizer_pos (hp i) _ _ _)

/-- Bayes normalization factorizes for the stated product likelihood and prior. -/
theorem diagonalPosterior_eq_pi {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i)
    (r : Fin n → ℝ≥0) (m a : Vec n) :
    diagonalPosterior p r m a =
      Measure.pi (fun i => gaussianReal (scalarUpdatedMean (p i) (r i) (m i) (a i))
        (p i + r i)⁻¹) := by
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [diagonalPosterior, tilted_apply_eq_ofReal_integral' _ (MeasurableSet.univ_pi hs),
    diagonal_normalizer_integral hp]
  simp only [diagonalLogLikelihood, Real.exp_sum, diagonalNormalizer, ← Finset.prod_div_distrib]
  rw [diagonalPrior, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i x => Real.exp (scalarLogLikelihood (r i) (a i) x) /
      scalarNormalizer (p i) (r i) (m i) (a i))]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg
    (fun x => div_nonneg (Real.exp_pos _).le (scalarNormalizer_pos (hp i) _ _ _).le))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← scalarPosterior_eq_gaussian (hp i), scalarPosterior,
    tilted_apply_eq_ofReal_integral' _ (hs i), scalar_normalizer_integral (hp i)]

theorem piGaussian_map_toEuclid (m : Vec n) (v : Fin n → ℝ≥0) :
    (Measure.pi (fun i => gaussianReal (m i) (v i))).map toEuclid =
      multivariateGaussian (toEuclid m) (diagonal (fun i => (v i : ℝ))) := by
  apply Measure.ext_of_charFun
  ext t
  have hd : (diagonal (fun i => (v i : ℝ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => (v i).2)
  change charFun ((Measure.pi (fun i => gaussianReal (m i) (v i))).map (WithLp.toLp 2)) t = _
  simp only [toEuclid, charFun_pi, charFun_gaussianReal, ← Complex.exp_sum,
    charFun_multivariateGaussian hd]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec_diagonal,
    dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem diagonalPosterior_eq_gaussian {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i)
    (r : Fin n → ℝ≥0) (m a : Vec n) :
    (diagonalPosterior p r m a).map toEuclid =
      multivariateGaussian (toEuclid (fun i => scalarUpdatedMean (p i) (r i) (m i) (a i)))
        (diagonal (fun i => ((p i + r i)⁻¹ : ℝ≥0))) := by
  rw [diagonalPosterior_eq_pi hp, piGaussian_map_toEuclid]

/-- Bayes normalization commutes with a measurable change of coordinates. -/
theorem tilted_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (e : X ≃ᵐ Y) (f : Y → ℝ) :
    (μ.map e).tilted f = (μ.tilted (fun x => f (e x))).map e := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, tilted_apply_eq_ofReal_integral' _ hs,
    tilted_apply_eq_ofReal_integral' _ (e.measurable hs),
    integral_map_equiv, setIntegral_map_equiv]

def coordinates (L : Euclid n ≃L[ℝ] Euclid n) : Vec n ≃L[ℝ] Euclid n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.trans L

@[simp] theorem coordinates_apply (L : Euclid n ≃L[ℝ] Euclid n) (x : Vec n) :
    coordinates L x = L (toEuclid x) := rfl

@[simp] theorem coordinates_symm_apply (L : Euclid n ≃L[ℝ] Euclid n) (x : Euclid n) :
    (coordinates L).symm x = fromEuclid (L.symm x) := rfl

/-- The matrix of a continuous linear equivalence in the standard orthonormal basis. -/
def coordinateMatrix (L : Euclid n ≃L[ℝ] Euclid n) : Matrix (Fin n) (Fin n) ℝ :=
  (toEuclideanCLM (𝕜 := ℝ)).symm L.toContinuousLinearMap

@[simp] theorem toEuclideanCLM_coordinateMatrix (L : Euclid n ≃L[ℝ] Euclid n) :
    toEuclideanCLM (𝕜 := ℝ) (coordinateMatrix L) = L.toContinuousLinearMap :=
  (toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _

/-- Covariance in physical coordinates. `L` may mix all coordinates. -/
def transformedCovariance (L : Euclid n ≃L[ℝ] Euclid n) (v : Fin n → ℝ≥0) :
    Matrix (Fin n) (Fin n) ℝ :=
  coordinateMatrix L * diagonal (fun i => (v i : ℝ)) * (coordinateMatrix L).transpose

theorem transformedCovariance_posSemidef (L : Euclid n ≃L[ℝ] Euclid n)
    (v : Fin n → ℝ≥0) : (transformedCovariance L v).PosSemidef := by
  unfold transformedCovariance
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosSemidef.diagonal (fun i => (v i).2)).mul_mul_conjTranspose_same
    (coordinateMatrix L)

def conjugatePrior (L : Euclid n ≃L[ℝ] Euclid n) (p : Fin n → ℝ≥0) (m : Vec n) :
    Measure (Euclid n) := (diagonalPrior p m).map (coordinates L)

/-- A quadratic log likelihood, expressed in arbitrary invertible coordinates. -/
def conjugateLogLikelihood (L : Euclid n ≃L[ℝ] Euclid n) (r : Fin n → ℝ≥0)
    (a : Vec n) (x : Euclid n) : ℝ :=
  diagonalLogLikelihood r a ((coordinates L).symm x)

/-- The posterior is defined by Bayes' density, not by its intended Gaussian law. -/
def conjugatePosterior (L : Euclid n ≃L[ℝ] Euclid n) (p r : Fin n → ℝ≥0)
    (m a : Vec n) : Measure (Euclid n) :=
  (conjugatePrior L p m).tilted (conjugateLogLikelihood L r a)

theorem piGaussian_map_coordinates (L : Euclid n ≃L[ℝ] Euclid n)
    (m : Vec n) (v : Fin n → ℝ≥0) :
    (Measure.pi (fun i => gaussianReal (m i) (v i))).map (coordinates L) =
      multivariateGaussian (coordinates L m) (transformedCovariance L v) := by
  have hcomp : (coordinates L : Vec n → Euclid n) = L ∘ toEuclid := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by unfold toEuclid; fun_prop),
    piGaussian_map_toEuclid]
  have h := gaussian_map_linear (toEuclid m)
    (Matrix.PosSemidef.diagonal (fun i => (v i).2)) (coordinateMatrix L)
  rw [toEuclideanCLM_coordinateMatrix] at h
  exact h

theorem conjugatePrior_eq_gaussian (L : Euclid n ≃L[ℝ] Euclid n)
    (p : Fin n → ℝ≥0) (m : Vec n) :
    conjugatePrior L p m = multivariateGaussian (coordinates L m)
      (transformedCovariance L (fun i => (p i)⁻¹)) :=
  piGaussian_map_coordinates L m _

theorem conjugate_normalizer_integral (L : Euclid n ≃L[ℝ] Euclid n)
    {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i) (r : Fin n → ℝ≥0) (m a : Vec n) :
    (∫ x, Real.exp (conjugateLogLikelihood L r a x) ∂conjugatePrior L p m) =
      diagonalNormalizer p r m a := by
  unfold conjugatePrior
  erw [integral_map_equiv (coordinates L).toHomeomorph.toMeasurableEquiv]
  simpa only [conjugateLogLikelihood, Homeomorph.toMeasurableEquiv_coe,
    ContinuousLinearEquiv.coe_toHomeomorph, ContinuousLinearEquiv.symm_apply_apply] using
    diagonal_normalizer_integral hp r m a

theorem conjugatePosterior_eq_gaussian (L : Euclid n ≃L[ℝ] Euclid n)
    {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i) (r : Fin n → ℝ≥0) (m a : Vec n) :
    conjugatePosterior L p r m a =
      multivariateGaussian (coordinates L (fun i => scalarUpdatedMean (p i) (r i) (m i) (a i)))
        (transformedCovariance L (fun i => (p i + r i)⁻¹)) := by
  unfold conjugatePosterior conjugatePrior
  erw [tilted_map_equiv _ (coordinates L).toHomeomorph.toMeasurableEquiv]
  simp only [conjugateLogLikelihood, Homeomorph.toMeasurableEquiv_coe,
    ContinuousLinearEquiv.coe_toHomeomorph, ContinuousLinearEquiv.symm_apply_apply]
  rw [← diagonalPosterior, diagonalPosterior_eq_pi hp, piGaussian_map_coordinates]

theorem conjugatePosterior_covariance (L : Euclid n ≃L[ℝ] Euclid n)
    {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i) (r : Fin n → ℝ≥0) (m a : Vec n) (i j : Fin n) :
    cov[fun x => x i, fun x => x j; conjugatePosterior L p r m a] =
      transformedCovariance L (fun i => (p i + r i)⁻¹) i j := by
  rw [conjugatePosterior_eq_gaussian L hp]
  exact covariance_eval_multivariateGaussian (transformedCovariance_posSemidef L _) i j

theorem conjugate_likelihood_integrable (L : Euclid n ≃L[ℝ] Euclid n)
    {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i) (r : Fin n → ℝ≥0) (m a : Vec n) :
    Integrable (fun x => Real.exp (conjugateLogLikelihood L r a x)) (conjugatePrior L p m) := by
  by_contra h
  have hz := conjugate_normalizer_integral L hp r m a
  rw [integral_undef h] at hz
  exact (diagonalNormalizer_pos hp r m a).ne' hz.symm

/-- In particular, the actual likelihood integral is positive and finite. -/
theorem conjugate_normalizer_pos_finite (L : Euclid n ≃L[ℝ] Euclid n)
    {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i) (r : Fin n → ℝ≥0) (m a : Vec n) :
    0 < (∫⁻ x, ENNReal.ofReal (Real.exp (conjugateLogLikelihood L r a x))
      ∂conjugatePrior L p m) ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (conjugateLogLikelihood L r a x))
      ∂conjugatePrior L p m) < ∞ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (conjugate_likelihood_integrable L hp r m a)
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)), conjugate_normalizer_integral L hp]
  exact ⟨ENNReal.ofReal_pos.mpr (diagonalNormalizer_pos hp r m a), ENNReal.ofReal_lt_top⟩

theorem conjugatePosterior_probability (L : Euclid n ≃L[ℝ] Euclid n)
    {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i) (r : Fin n → ℝ≥0) (m a : Vec n) :
    IsProbabilityMeasure (conjugatePosterior L p r m a) := by
  rw [conjugatePosterior_eq_gaussian L hp]
  infer_instance

theorem diagonalLogLikelihood_hasGradientAt (r : Fin n → ℝ≥0) (a x : Vec n) :
    AdamW.HasGradientAt (diagonalLogLikelihood r a) (fun i => r i * (a i - x i)) x := by
  have hi (i : Fin n) : HasFDerivAt (fun z : Vec n => scalarLogLikelihood (r i) (a i) (z i))
      ((r i * (a i - x i)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) x := by
    convert! (scalarLogLikelihood_hasDerivAt (r i) (a i) (x i)).comp_hasFDerivAt x
      (hasFDerivAt_apply (𝕜 := ℝ) i x) using 1
  exact HasFDerivAt.fun_sum (fun i _ => hi i)

/-- The score is the gradient of the specified log likelihood in Euclidean coordinates. -/
def conjugateScore (L : Euclid n ≃L[ℝ] Euclid n) (r : Fin n → ℝ≥0)
    (a : Vec n) (x : Euclid n) : Euclid n :=
  L.symm.toContinuousLinearMap.adjoint
    (toEuclid (fun i => r i * (a i - (coordinates L).symm x i)))

theorem conjugateLogLikelihood_hasFDerivAt (L : Euclid n ≃L[ℝ] Euclid n)
    (r : Fin n → ℝ≥0) (a : Vec n) (x : Euclid n) :
    HasFDerivAt (conjugateLogLikelihood L r a) (innerSL ℝ (conjugateScore L r a x)) x := by
  have h := (diagonalLogLikelihood_hasGradientAt r a ((coordinates L).symm x)).comp x
    (coordinates L).symm.hasFDerivAt
  convert! h using 1
  ext y
  simp only [conjugateScore, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply, dotFunctional, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
    smul_eq_mul, coordinates_symm_apply, toEuclid, fromEuclid, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem toEuclideanCLM_transpose (F : Matrix (Fin n) (Fin n) ℝ) :
    toEuclideanCLM (𝕜 := ℝ) F.transpose = (toEuclideanCLM (𝕜 := ℝ) F).adjoint := by
  change toEuclideanCLM (𝕜 := ℝ) F.transpose = star (toEuclideanCLM (𝕜 := ℝ) F)
  exact (congrArg (toEuclideanCLM (𝕜 := ℝ))
    (conjTranspose_eq_transpose_of_trivial F)).symm.trans
    (map_star (toEuclideanCLM (𝕜 := ℝ)) F)

theorem adjoint_inverse_cancel (L : Euclid n ≃L[ℝ] Euclid n) (x : Euclid n) :
    L.toContinuousLinearMap.adjoint (L.symm.toContinuousLinearMap.adjoint x) = x := by
  have h : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (Euclid n) := by ext y; simp
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, h,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

/-- Precision matrices transform contravariantly under the coordinate map. -/
def transformedPrecision (L : Euclid n ≃L[ℝ] Euclid n) (p : Fin n → ℝ≥0) :
    Matrix (Fin n) (Fin n) ℝ :=
  (coordinateMatrix L.symm).transpose * diagonal (fun i => (p i : ℝ)) * coordinateMatrix L.symm

theorem transformedPrecision_posSemidef (L : Euclid n ≃L[ℝ] Euclid n)
    (p : Fin n → ℝ≥0) : (transformedPrecision L p).PosSemidef := by
  unfold transformedPrecision
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosSemidef.diagonal (fun i => (p i).2)).conjTranspose_mul_mul_same
    (coordinateMatrix L.symm)

theorem transformedPrecision_add (L : Euclid n ≃L[ℝ] Euclid n) (p r : Fin n → ℝ≥0) :
    transformedPrecision L (fun i => p i + r i) =
      transformedPrecision L p + transformedPrecision L r := by
  simp only [transformedPrecision, NNReal.coe_add, ← diagonal_add, mul_add, add_mul]

theorem transformedCovariance_mul_precision (L : Euclid n ≃L[ℝ] Euclid n)
    {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i) :
    transformedCovariance L (fun i => (p i)⁻¹) * transformedPrecision L p = 1 := by
  have hd : diagonal (fun i => (((p i)⁻¹ : ℝ≥0) : ℝ)) * diagonal (fun i => (p i : ℝ)) =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp only [NNReal.coe_inv]
    exact inv_mul_cancel₀ (ne_of_gt (hp i))
  have hcancel (y : Euclid n) :
      toEuclideanCLM (𝕜 := ℝ) (diagonal (fun i => (((p i)⁻¹ : ℝ≥0) : ℝ)))
        (toEuclideanCLM (𝕜 := ℝ) (diagonal (fun i => (p i : ℝ))) y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul, hd, map_one]
    rfl
  apply (toEuclideanCLM (𝕜 := ℝ)).injective
  change toEuclideanCLM (𝕜 := ℝ)
    (transformedCovariance L (fun i => (p i)⁻¹) * transformedPrecision L p) =
      toEuclideanCLM (𝕜 := ℝ) 1
  apply ContinuousLinearMap.ext
  intro x
  simp only [transformedCovariance, transformedPrecision, map_mul, map_one,
    mul_apply_eq_comp, toEuclideanCLM_transpose, toEuclideanCLM_coordinateMatrix,
    adjoint_inverse_cancel]
  rw [hcancel]
  simp

/-- The covariance inverse formula in Aitchison v2, Eq. (3a), for the stated
finite-dimensional conjugate model. -/
theorem posteriorCovariance_inverse_formula (L : Euclid n ≃L[ℝ] Euclid n)
    {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i) (r : Fin n → ℝ≥0) :
    transformedCovariance L (fun i => (p i + r i)⁻¹) =
      ((transformedCovariance L (fun i => (p i)⁻¹))⁻¹ + transformedPrecision L r)⁻¹ := by
  rw [Matrix.inv_eq_right_inv (transformedCovariance_mul_precision L hp),
    ← transformedPrecision_add]
  exact (Matrix.inv_eq_left_inv
    (transformedCovariance_mul_precision L (fun i => add_pos_of_pos_of_nonneg (hp i) (r i).2))).symm

theorem conjugateScore_eq_precision (L : Euclid n ≃L[ℝ] Euclid n)
    (r : Fin n → ℝ≥0) (a : Vec n) (x : Euclid n) :
    conjugateScore L r a x =
      toEuclideanCLM (𝕜 := ℝ) (transformedPrecision L r) (coordinates L a - x) := by
  simp only [conjugateScore, transformedPrecision, map_mul, mul_apply_eq_comp,
    toEuclideanCLM_transpose, toEuclideanCLM_coordinateMatrix, ContinuousLinearEquiv.coe_coe,
    coordinates_apply]
  rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]
  apply congrArg L.symm.toContinuousLinearMap.adjoint
  ext i
  change _ = ((diagonal (fun j => (r j : ℝ))) *ᵥ
    (fromEuclid (toEuclid a - L.symm x))) i
  rw [mulVec_diagonal]
  rfl

theorem transformedCovariance_apply_score (L : Euclid n ≃L[ℝ] Euclid n)
    (v r : Fin n → ℝ≥0) (a m : Vec n) :
    toEuclideanCLM (𝕜 := ℝ) (transformedCovariance L v)
        (conjugateScore L r a (coordinates L m)) =
      coordinates L (fun i => v i * (r i * (a i - m i))) := by
  simp only [transformedCovariance, map_mul, mul_apply_eq_comp, toEuclideanCLM_transpose,
    toEuclideanCLM_coordinateMatrix, conjugateScore, ContinuousLinearEquiv.symm_apply_apply,
    adjoint_inverse_cancel]
  simp only [coordinates_apply, toEuclid, Matrix.toEuclideanCLM_toLp,
    ContinuousLinearEquiv.coe_coe]
  apply congrArg L
  apply congrArg (WithLp.toLp 2)
  funext i
  exact mulVec_diagonal _ _ i

/-- Posterior mean equals prior mean plus actual posterior covariance times
the likelihood score evaluated at the prior mean. -/
theorem conjugatePosterior_mean_score (L : Euclid n ≃L[ℝ] Euclid n)
    {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i) (r : Fin n → ℝ≥0) (m a : Vec n) :
    (∫ x, x ∂conjugatePosterior L p r m a) = coordinates L m +
      toEuclideanCLM (𝕜 := ℝ) (transformedCovariance L (fun i => (p i + r i)⁻¹))
        (conjugateScore L r a (coordinates L m)) := by
  rw [conjugatePosterior_eq_gaussian L hp, integral_id_multivariateGaussian,
    transformedCovariance_apply_score, ← map_add]
  apply congrArg (coordinates L)
  funext i
  have h := scalarPosterior_mean (hp i) (r i) (m i) (a i)
  rw [scalarPosterior_eq_gaussian (hp i), integral_id_gaussianReal] at h
  exact h

/-- The score theorem also applies to the literal logarithm of the likelihood. -/
theorem conjugate_likelihood_log_hasFDerivAt (L : Euclid n ≃L[ℝ] Euclid n)
    (r : Fin n → ℝ≥0) (a : Vec n) (x : Euclid n) :
    HasFDerivAt (fun z => Real.log (Real.exp (conjugateLogLikelihood L r a z)))
      (innerSL ℝ (conjugateScore L r a x)) x := by
  simpa only [Real.log_exp] using conjugateLogLikelihood_hasFDerivAt L r a x

/-- Prediction followed by the actual Bayes density update. -/
def filteringPosterior (m : Euclid n) (S F Q : Matrix (Fin n) (Fin n) ℝ)
    (L : Euclid n ≃L[ℝ] Euclid n) (r : Fin n → ℝ≥0) (a : Vec n) : Measure (Euclid n) :=
  (prediction m S F Q).tilted (conjugateLogLikelihood L r a)

/-- The covariance factorization is an explicit premise about the predictive
covariance, not an assumption about a posterior distribution or its moments. -/
theorem filteringPosterior_mean_score (m : Euclid n) {S Q : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (F : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (L : Euclid n ≃L[ℝ] Euclid n) {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i)
    (hfactor : F * S * F.transpose + Q = transformedCovariance L (fun i => (p i)⁻¹))
    (r : Fin n → ℝ≥0) (a : Vec n) :
    (∫ x, x ∂filteringPosterior m S F Q L r a) = toEuclideanCLM (𝕜 := ℝ) F m +
      toEuclideanCLM (𝕜 := ℝ) (transformedCovariance L (fun i => (p i + r i)⁻¹))
        (conjugateScore L r a (toEuclideanCLM (𝕜 := ℝ) F m)) := by
  let z := (coordinates L).symm (toEuclideanCLM (𝕜 := ℝ) F m)
  have hz : coordinates L z = toEuclideanCLM (𝕜 := ℝ) F m :=
    (coordinates L).apply_symm_apply _
  have hprior : prediction m S F Q = conjugatePrior L p z := by
    rw [prediction_eq_gaussian m hS F hQ, conjugatePrior_eq_gaussian, hz, hfactor]
  rw [filteringPosterior, hprior, ← conjugatePosterior,
    conjugatePosterior_mean_score L hp, hz]

/-- Specialization `F = I - λ I`: decay is in the prediction, before the score
is evaluated. No relation to an Adam moment recursion is assumed. -/
theorem filteringPosterior_mean_decay (m : Vec n) {S Q : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (lam : ℝ)
    (L : Euclid n ≃L[ℝ] Euclid n) {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i)
    (hfactor : (1 - lam • 1) * S * ((1 : Matrix (Fin n) (Fin n) ℝ) - lam • 1).transpose + Q =
      transformedCovariance L (fun i => (p i)⁻¹)) (r : Fin n → ℝ≥0) (a : Vec n) :
    (∫ x, x ∂filteringPosterior (toEuclid m) S (1 - lam • 1) Q L r a) =
      toEuclid ((1 - lam) • m) +
      toEuclideanCLM (𝕜 := ℝ) (transformedCovariance L (fun i => (p i + r i)⁻¹))
        (conjugateScore L r a (toEuclid ((1 - lam) • m))) := by
  rw [filteringPosterior_mean_score _ hS _ hQ L hp hfactor]
  have hmean : toEuclideanCLM (𝕜 := ℝ) (1 - lam • 1) (toEuclid m) =
      toEuclid ((1 - lam) • m) := by
    simp [toEuclid, sub_smul]
  rw [hmean]

/-! ## Arbitrary positive-definite prior covariance and semidefinite precision -/

/-- The continuous linear equivalence induced by an invertible real matrix. -/
def matrixUnitEquiv (B : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Euclid n ≃L[ℝ] Euclid n :=
  ContinuousLinearEquiv.ofUnit (Units.map (toEuclideanCLM (𝕜 := ℝ)).toMonoidHom B)

@[simp] theorem coordinateMatrix_matrixUnitEquiv (B : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
    coordinateMatrix (matrixUnitEquiv B) = B := by
  apply (toEuclideanCLM (𝕜 := ℝ)).injective
  change toEuclideanCLM (𝕜 := ℝ) (coordinateMatrix (matrixUnitEquiv B)) =
    toEuclideanCLM (𝕜 := ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
  rw [toEuclideanCLM_coordinateMatrix]
  rfl

@[simp] theorem coordinateMatrix_matrixUnitEquiv_symm (B : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
    coordinateMatrix (matrixUnitEquiv B).symm = (↑(B⁻¹) : Matrix (Fin n) (Fin n) ℝ) := by
  apply (toEuclideanCLM (𝕜 := ℝ)).injective
  change toEuclideanCLM (𝕜 := ℝ) (coordinateMatrix (matrixUnitEquiv B).symm) =
    toEuclideanCLM (𝕜 := ℝ) (↑(B⁻¹) : Matrix (Fin n) (Fin n) ℝ)
  rw [toEuclideanCLM_coordinateMatrix]
  rfl

/-- Whitening and the real spectral theorem provide simultaneous coordinates.
The prior precisions can all be chosen equal to one. -/
theorem exists_simultaneous_coordinates {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) :
    ∃ (L : Euclid n ≃L[ℝ] Euclid n) (r : Fin n → ℝ≥0),
      C = transformedCovariance L (fun _ => 1) ∧ H = transformedPrecision L r := by
  obtain ⟨R, hR⟩ := (CFC.isUnit_sqrt_iff C hC.posSemidef.nonneg).mpr hC.isUnit
  have hRs : star (R : Matrix (Fin n) (Fin n) ℝ) = R := by
    rw [hR]
    exact (CFC.sqrt_nonneg C).isSelfAdjoint.star_eq
  have hRC : C = (R : Matrix (Fin n) (Fin n) ℝ) * star (R : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hRs, hR, CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg]
  let K := star (R : Matrix (Fin n) (Fin n) ℝ) * H * R
  have hK : K.PosSemidef := by
    change ((R : Matrix (Fin n) (Fin n) ℝ)ᴴ * H * (R : Matrix (Fin n) (Fin n) ℝ)).PosSemidef
    exact hH.conjTranspose_mul_mul_same (R : Matrix (Fin n) (Fin n) ℝ)
  let U := hK.isHermitian.eigenvectorUnitary
  let r : Fin n → ℝ≥0 := fun i => ⟨hK.isHermitian.eigenvalues i, hK.eigenvalues_nonneg i⟩
  let B : (Matrix (Fin n) (Fin n) ℝ)ˣ := R * Unitary.toUnits U
  have hBB : (B : Matrix (Fin n) (Fin n) ℝ) * star (B : Matrix (Fin n) (Fin n) ℝ) = C := by
    change ((R : Matrix (Fin n) (Fin n) ℝ) * U) * star ((R : Matrix (Fin n) (Fin n) ℝ) * U) = C
    rw [star_mul, mul_assoc, ← mul_assoc (U : Matrix (Fin n) (Fin n) ℝ),
      ← Unitary.coe_star, Unitary.coe_mul_star_self, one_mul, ← hRC]
  have hdiag : star (B : Matrix (Fin n) (Fin n) ℝ) * H * B = diagonal (fun i => (r i : ℝ)) := by
    have hd := hK.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hd
    change star (U : Matrix (Fin n) (Fin n) ℝ) * K * U = diagonal (fun i => (r i : ℝ)) at hd
    change star ((R : Matrix (Fin n) (Fin n) ℝ) * U) * H *
      ((R : Matrix (Fin n) (Fin n) ℝ) * U) = _
    rw [star_mul]
    simpa only [K, mul_assoc] using hd
  have hHrep : H = star (↑(B⁻¹) : Matrix (Fin n) (Fin n) ℝ) *
      diagonal (fun i => (r i : ℝ)) * (↑(B⁻¹) : Matrix (Fin n) (Fin n) ℝ) := by
    calc
      H = (star (↑(B⁻¹) : Matrix (Fin n) (Fin n) ℝ) * star (B : Matrix (Fin n) (Fin n) ℝ)) *
          H * ((B : Matrix (Fin n) (Fin n) ℝ) * ↑(B⁻¹)) := by simp [← star_mul]
      _ = star (↑(B⁻¹) : Matrix (Fin n) (Fin n) ℝ) *
          (star (B : Matrix (Fin n) (Fin n) ℝ) * H * B) * ↑(B⁻¹) := by simp only [mul_assoc]
      _ = _ := by rw [hdiag]
  refine ⟨matrixUnitEquiv B, r, ?_, ?_⟩
  · simpa only [transformedCovariance, coordinateMatrix_matrixUnitEquiv, NNReal.coe_one,
      diagonal_one, mul_one, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hBB.symm
  · simpa only [transformedPrecision, coordinateMatrix_matrixUnitEquiv_symm,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hHrep

/-- The specified quadratic approximation, now accepting a matrix directly. -/
def matrixLogLikelihood (H : Matrix (Fin n) (Fin n) ℝ) (b x : Euclid n) : ℝ :=
  -inner ℝ (x - b) (toEuclideanCLM (𝕜 := ℝ) H (x - b)) / 2

def matrixScore (H : Matrix (Fin n) (Fin n) ℝ) (b x : Euclid n) : Euclid n :=
  toEuclideanCLM (𝕜 := ℝ) H (b - x)

/-- Equality of the likelihood functions, not only of their desired updates. -/
theorem matrixLogLikelihood_transformed (L : Euclid n ≃L[ℝ] Euclid n)
    (r : Fin n → ℝ≥0) (a : Vec n) :
    matrixLogLikelihood (transformedPrecision L r) (coordinates L a) =
      conjugateLogLikelihood L r a := by
  funext x
  have hd : L.symm (x - coordinates L a) =
      toEuclid (fun i => (coordinates L).symm x i - a i) := by
    rw [map_sub, coordinates_apply, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  simp only [matrixLogLikelihood, transformedPrecision, map_mul, mul_apply_eq_comp,
    toEuclideanCLM_transpose, toEuclideanCLM_coordinateMatrix,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe]
  rw [hd]
  simp only [toEuclid, Matrix.toEuclideanCLM_toLp, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, mulVec_diagonal, conjugateLogLikelihood, diagonalLogLikelihood, scalarLogLikelihood,
    ← Finset.sum_div, ← Finset.sum_neg_distrib, neg_mul]
  congr 2
  funext i
  ring

theorem matrixLogLikelihood_hasFDerivAt {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (b x : Euclid n) :
    HasFDerivAt (matrixLogLikelihood H b) (innerSL ℝ (matrixScore H b x)) x := by
  obtain ⟨L, r, _, hHr⟩ := exists_simultaneous_coordinates
    (C := (1 : Matrix (Fin n) (Fin n) ℝ)) Matrix.PosDef.one hH
  let a := (coordinates L).symm b
  have hb : coordinates L a = b := (coordinates L).apply_symm_apply b
  have hd := conjugateLogLikelihood_hasFDerivAt L r a x
  rw [conjugateScore_eq_precision, ← matrixLogLikelihood_transformed, hb, ← hHr] at hd
  exact hd

theorem matrix_likelihood_log_hasFDerivAt {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (b x : Euclid n) :
    HasFDerivAt (fun z => Real.log (Real.exp (matrixLogLikelihood H b z)))
      (innerSL ℝ (matrixScore H b x)) x := by
  simpa only [Real.log_exp] using matrixLogLikelihood_hasFDerivAt hH b x

/-- Bayes' rule for matrix inputs, with its actual prior-integral denominator. -/
def matrixPosterior (μ : Euclid n) (C H : Matrix (Fin n) (Fin n) ℝ)
    (b : Euclid n) : Measure (Euclid n) :=
  (multivariateGaussian μ C).tilted (matrixLogLikelihood H b)

theorem matrixPosterior_withDensity (μ : Euclid n) (C H : Matrix (Fin n) (Fin n) ℝ)
    (b : Euclid n) :
    matrixPosterior μ C H b = (multivariateGaussian μ C).withDensity
      (fun x => ENNReal.ofReal (Real.exp (matrixLogLikelihood H b x) /
        ∫ z, Real.exp (matrixLogLikelihood H b z) ∂multivariateGaussian μ C)) := rfl

theorem matrixPosterior_transformed (L : Euclid n ≃L[ℝ] Euclid n)
    (r : Fin n → ℝ≥0) (m a : Vec n) :
    matrixPosterior (coordinates L m) (transformedCovariance L (fun _ => 1))
      (transformedPrecision L r) (coordinates L a) =
      conjugatePosterior L (fun _ => 1) r m a := by
  simp only [matrixPosterior, conjugatePosterior, conjugatePrior_eq_gaussian,
    inv_one, matrixLogLikelihood_transformed]

/-- The real Bayes normalizer is strictly positive and its integrand is integrable. -/
theorem matrix_normalizer_pos_integrable {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ b : Euclid n) :
    0 < (∫ x, Real.exp (matrixLogLikelihood H b x) ∂multivariateGaussian μ C) ∧
      Integrable (fun x => Real.exp (matrixLogLikelihood H b x)) (multivariateGaussian μ C) := by
  obtain ⟨L, r, hCr, hHr⟩ := exists_simultaneous_coordinates hC hH
  let m := (coordinates L).symm μ
  let a := (coordinates L).symm b
  have hm : coordinates L m = μ := (coordinates L).apply_symm_apply μ
  have hb : coordinates L a = b := (coordinates L).apply_symm_apply b
  have hz := conjugate_normalizer_integral L (p := fun _ => 1) (fun _ => zero_lt_one) r m a
  have hi := conjugate_likelihood_integrable L (p := fun _ => 1) (fun _ => zero_lt_one) r m a
  have hp := diagonalNormalizer_pos (p := fun _ => 1) (fun _ => zero_lt_one) r m a
  rw [← hz] at hp
  simp only [conjugatePrior_eq_gaussian, inv_one, ← matrixLogLikelihood_transformed,
    hm, hb, ← hCr, ← hHr] at hp hi
  exact ⟨hp, hi⟩

theorem matrix_normalizer_pos_finite {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ b : Euclid n) :
    0 < (∫⁻ x, ENNReal.ofReal (Real.exp (matrixLogLikelihood H b x))
      ∂multivariateGaussian μ C) ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (matrixLogLikelihood H b x))
      ∂multivariateGaussian μ C) < ∞ := by
  obtain ⟨hp, hi⟩ := matrix_normalizer_pos_integrable hC hH μ b
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))]
  exact ⟨ENNReal.ofReal_pos.mpr hp, ENNReal.ofReal_lt_top⟩

/-- General finite-dimensional conjugacy. The coordinate representation is
constructed in the proof, not required as an input hypothesis. -/
theorem matrixPosterior_eq_gaussian {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ b : Euclid n) :
    matrixPosterior μ C H b = multivariateGaussian
      (μ + toEuclideanCLM (𝕜 := ℝ) ((C⁻¹ + H)⁻¹) (matrixScore H b μ)) ((C⁻¹ + H)⁻¹) := by
  obtain ⟨L, r, hCr, hHr⟩ := exists_simultaneous_coordinates hC hH
  let m := (coordinates L).symm μ
  let a := (coordinates L).symm b
  have hm : coordinates L m = μ := (coordinates L).apply_symm_apply μ
  have hb : coordinates L a = b := (coordinates L).apply_symm_apply b
  have hcov := posteriorCovariance_inverse_formula L (p := fun _ => 1) (fun _ => zero_lt_one) r
  simp only [inv_one, ← hCr, ← hHr] at hcov
  have hmean := conjugatePosterior_mean_score L (p := fun _ => 1) (fun _ => zero_lt_one) r m a
  rw [conjugatePosterior_eq_gaussian L (fun _ => zero_lt_one), integral_id_multivariateGaussian,
    hcov, conjugateScore_eq_precision, hm, hb, ← hHr] at hmean
  calc
    matrixPosterior μ C H b = conjugatePosterior L (fun _ => 1) r m a := by
      rw [← hm, ← hb, hCr, hHr, matrixPosterior_transformed]
    _ = _ := by
      rw [conjugatePosterior_eq_gaussian L (fun _ => zero_lt_one), hcov, hmean]
      rfl

theorem matrixPosterior_probability {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ b : Euclid n) :
    IsProbabilityMeasure (matrixPosterior μ C H b) := by
  rw [matrixPosterior_eq_gaussian hC hH]
  infer_instance

theorem matrixPosterior_mean {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ b : Euclid n) :
    (∫ x, x ∂matrixPosterior μ C H b) =
      μ + toEuclideanCLM (𝕜 := ℝ) ((C⁻¹ + H)⁻¹) (matrixScore H b μ) := by
  rw [matrixPosterior_eq_gaussian hC hH, integral_id_multivariateGaussian]

theorem matrixPosterior_covariance {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ b : Euclid n) (i j : Fin n) :
    cov[fun x => x i, fun x => x j; matrixPosterior μ C H b] = (C⁻¹ + H)⁻¹ i j := by
  rw [matrixPosterior_eq_gaussian hC hH]
  exact covariance_eval_multivariateGaussian (hC.inv.add_posSemidef hH).inv.posSemidef i j

/-- The matrix-input likelihood applied to the actual predictive measure. -/
def matrixFilteringPosterior (m : Euclid n) (S F Q H : Matrix (Fin n) (Fin n) ℝ)
    (b : Euclid n) : Measure (Euclid n) :=
  (prediction m S F Q).tilted (matrixLogLikelihood H b)

theorem matrixFilteringPosterior_eq_matrixPosterior (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (F : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (H : Matrix (Fin n) (Fin n) ℝ) (b : Euclid n) :
    matrixFilteringPosterior m S F Q H b =
      matrixPosterior (toEuclideanCLM (𝕜 := ℝ) F m) (F * S * F.transpose + Q) H b := by
  rw [matrixFilteringPosterior, prediction_eq_gaussian m hS F hQ]
  rfl

theorem matrixFiltering_normalizer_pos_finite (m : Euclid n)
    {S Q H : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (F : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (hP : (F * S * F.transpose + Q).PosDef) (hH : H.PosSemidef) (b : Euclid n) :
    0 < (∫⁻ x, ENNReal.ofReal (Real.exp (matrixLogLikelihood H b x)) ∂prediction m S F Q) ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (matrixLogLikelihood H b x)) ∂prediction m S F Q) < ∞ := by
  rw [prediction_eq_gaussian m hS F hQ]
  exact matrix_normalizer_pos_finite hP hH _ b

theorem matrixFilteringPosterior_eq_gaussian (m : Euclid n)
    {S Q H : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (F : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (hP : (F * S * F.transpose + Q).PosDef) (hH : H.PosSemidef) (b : Euclid n) :
    matrixFilteringPosterior m S F Q H b = multivariateGaussian
      (toEuclideanCLM (𝕜 := ℝ) F m +
        toEuclideanCLM (𝕜 := ℝ) (((F * S * F.transpose + Q)⁻¹ + H)⁻¹)
          (matrixScore H b (toEuclideanCLM (𝕜 := ℝ) F m)))
      (((F * S * F.transpose + Q)⁻¹ + H)⁻¹) := by
  rw [matrixFilteringPosterior_eq_matrixPosterior m hS F hQ,
    matrixPosterior_eq_gaussian hP hH]

/-- Matrix-input decay specialization. Nondegeneracy is required of the
predictive covariance; no coordinate factorization is assumed. -/
theorem matrixFilteringPosterior_mean_decay (m : Vec n)
    {S Q H : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (lam : ℝ)
    (hP : ((1 - lam • 1) * S * ((1 : Matrix (Fin n) (Fin n) ℝ) - lam • 1).transpose + Q).PosDef)
    (hH : H.PosSemidef) (b : Euclid n) :
    (∫ x, x ∂matrixFilteringPosterior (toEuclid m) S (1 - lam • 1) Q H b) =
      toEuclid ((1 - lam) • m) +
        toEuclideanCLM (𝕜 := ℝ)
          ((((1 - lam • 1) * S * ((1 : Matrix (Fin n) (Fin n) ℝ) - lam • 1).transpose + Q)⁻¹ + H)⁻¹)
          (matrixScore H b (toEuclid ((1 - lam) • m))) := by
  rw [matrixFilteringPosterior_eq_gaussian _ hS _ hQ hP hH, integral_id_multivariateGaussian]
  have hmean : toEuclideanCLM (𝕜 := ℝ) (1 - lam • 1) (toEuclid m) =
      toEuclid ((1 - lam) • m) := by simp [toEuclid, sub_smul]
  rw [hmean]

#print axioms exists_simultaneous_coordinates
#print axioms matrixUnitEquiv
#print axioms coordinateMatrix_matrixUnitEquiv
#print axioms coordinateMatrix_matrixUnitEquiv_symm
#print axioms matrixLogLikelihood_transformed
#print axioms matrixLogLikelihood
#print axioms matrixScore
#print axioms matrixLogLikelihood_hasFDerivAt
#print axioms matrix_likelihood_log_hasFDerivAt
#print axioms matrixPosterior
#print axioms matrixPosterior_withDensity
#print axioms matrixPosterior_transformed
#print axioms matrix_normalizer_pos_integrable
#print axioms matrix_normalizer_pos_finite
#print axioms matrixPosterior_eq_gaussian
#print axioms matrixPosterior_probability
#print axioms matrixPosterior_mean
#print axioms matrixPosterior_covariance
#print axioms matrixFilteringPosterior
#print axioms matrixFilteringPosterior_eq_matrixPosterior
#print axioms matrixFiltering_normalizer_pos_finite
#print axioms matrixFilteringPosterior_eq_gaussian
#print axioms matrixFilteringPosterior_mean_decay
#print axioms prediction_eq_gaussian
#print axioms prediction_covariance
#print axioms conjugate_normalizer_pos_finite
#print axioms conjugatePosterior_eq_gaussian
#print axioms conjugateLogLikelihood_hasFDerivAt
#print axioms posteriorCovariance_inverse_formula
#print axioms conjugateScore_eq_precision
#print axioms conjugatePosterior_mean_score
#print axioms conjugatePosterior_covariance
#print axioms filteringPosterior_mean_decay

end AdamW.Bayesian
