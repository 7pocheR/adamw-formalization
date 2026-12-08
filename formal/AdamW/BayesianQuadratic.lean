import AdamW.Bayesian

/-!
# Local quadratic Gaussian tilts with independent linear coefficients

The log weight is a local quadratic approximation. Its linear coefficient
is independent of its positive-semidefinite curvature. The normalized measure
is defined by its density against the prior, and its Gaussian law is proved.
This does not specify a generative observation model or an Adam trajectory.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal RealInnerProductSpace MatrixOrder

namespace AdamW.BayesianQuadratic

open AdamW.Bayesian

variable {n : ℕ}

/-! ## Scalar completion of the square -/

def scalarLogWeight (r : ℝ≥0) (m g x : ℝ) : ℝ :=
  g * (x - m) - (r : ℝ) * (x - m) ^ 2 / 2

def scalarMean (p r : ℝ≥0) (m g : ℝ) : ℝ := m + g / (p + r : ℝ≥0)

def scalarNormalizer (p r : ℝ≥0) (g : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * ((p + r : ℝ≥0)⁻¹ : ℝ≥0)) /
    Real.sqrt (2 * Real.pi * (p⁻¹ : ℝ≥0)) *
    Real.exp (g ^ 2 / (2 * (p + r : ℝ≥0)))

theorem scalarNormalizer_pos {p : ℝ≥0} (hp : 0 < p) (r : ℝ≥0) (g : ℝ) :
    0 < scalarNormalizer p r g := by
  unfold scalarNormalizer
  positivity

theorem scalar_complete_square {p : ℝ≥0} (hp : 0 < p)
    (r : ℝ≥0) (m g x : ℝ) :
    -(x - m) ^ 2 / (2 * (p⁻¹ : ℝ≥0)) + scalarLogWeight r m g x =
      g ^ 2 / (2 * (p + r : ℝ≥0)) -
        (x - scalarMean p r m g) ^ 2 / (2 * ((p + r : ℝ≥0)⁻¹ : ℝ≥0)) := by
  have hp' : (p : ℝ) ≠ 0 := ne_of_gt (by exact hp)
  have hs : (p : ℝ) + r ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hp r.2)
  simp only [scalarLogWeight, scalarMean, NNReal.coe_inv, NNReal.coe_add]
  field_simp
  ring

theorem scalar_density_product {p : ℝ≥0} (hp : 0 < p)
    (r : ℝ≥0) (m g x : ℝ) :
    gaussianPDFReal m p⁻¹ x * Real.exp (scalarLogWeight r m g x) =
      scalarNormalizer p r g * gaussianPDFReal (scalarMean p r m g) (p + r)⁻¹ x := by
  have hs : (0 : ℝ) < Real.sqrt (2 * Real.pi * ((p + r : ℝ≥0)⁻¹ : ℝ≥0)) := by
    positivity
  simp only [gaussianPDFReal]
  rw [mul_assoc, ← Real.exp_add, scalar_complete_square hp, sub_eq_add_neg, Real.exp_add]
  unfold scalarNormalizer
  field_simp

theorem scalar_normalizer_integral {p : ℝ≥0} (hp : 0 < p)
    (r : ℝ≥0) (m g : ℝ) :
    (∫ x, Real.exp (scalarLogWeight r m g x) ∂gaussianReal m p⁻¹) =
      scalarNormalizer p r g := by
  rw [integral_gaussianReal_eq_integral_smul (inv_ne_zero hp.ne')]
  simp only [smul_eq_mul]
  simp_rw [scalar_density_product hp]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (inv_ne_zero (by positivity)), mul_one]

theorem scalar_weight_integrable {p : ℝ≥0} (hp : 0 < p)
    (r : ℝ≥0) (m g : ℝ) :
    Integrable (fun x => Real.exp (scalarLogWeight r m g x)) (gaussianReal m p⁻¹) := by
  by_contra h
  have hz := scalar_normalizer_integral hp r m g
  rw [integral_undef h] at hz
  exact (scalarNormalizer_pos hp r g).ne' hz.symm

theorem scalar_tilt_eq_gaussian {p : ℝ≥0} (hp : 0 < p)
    (r : ℝ≥0) (m g : ℝ) :
    (gaussianReal m p⁻¹).tilted (scalarLogWeight r m g) =
      gaussianReal (scalarMean p r m g) (p + r)⁻¹ := by
  rw [Measure.tilted, scalar_normalizer_integral hp,
    gaussianReal_of_var_ne_zero _ (inv_ne_zero hp.ne'),
    gaussianReal_of_var_ne_zero _ (inv_ne_zero (by positivity))]
  rw [← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold scalarLogWeight; fun_prop)]
  apply withDensity_congr_ae
  filter_upwards [] with x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [← mul_div_assoc, scalar_density_product hp]
  field_simp [(scalarNormalizer_pos hp r g).ne']

/-! ## Finite product measures -/

def diagonalLogWeight (r : Fin n → ℝ≥0) (m g x : Vec n) : ℝ :=
  ∑ i, scalarLogWeight (r i) (m i) (g i) (x i)

def diagonalNormalizer (p r : Fin n → ℝ≥0) (g : Vec n) : ℝ :=
  ∏ i, scalarNormalizer (p i) (r i) (g i)

theorem diagonal_normalizer_integral {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i)
    (r : Fin n → ℝ≥0) (m g : Vec n) :
    (∫ x, Real.exp (diagonalLogWeight r m g x) ∂diagonalPrior p m) =
      diagonalNormalizer p r g := by
  simp only [diagonalLogWeight, Real.exp_sum, diagonalPrior, diagonalNormalizer]
  rw [integral_fintype_prod_eq_prod (fun i x => Real.exp (scalarLogWeight (r i) (m i) (g i) x))]
  simp_rw [scalar_normalizer_integral (hp _)]

theorem diagonalNormalizer_pos {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i)
    (r : Fin n → ℝ≥0) (g : Vec n) : 0 < diagonalNormalizer p r g :=
  Finset.prod_pos (fun i _ => scalarNormalizer_pos (hp i) _ _)

theorem diagonal_tilt_eq_pi {p : Fin n → ℝ≥0} (hp : ∀ i, 0 < p i)
    (r : Fin n → ℝ≥0) (m g : Vec n) :
    (diagonalPrior p m).tilted (diagonalLogWeight r m g) =
      Measure.pi (fun i => gaussianReal (scalarMean (p i) (r i) (m i) (g i))
        (p i + r i)⁻¹) := by
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [tilted_apply_eq_ofReal_integral' _ (MeasurableSet.univ_pi hs),
    diagonal_normalizer_integral hp]
  simp only [diagonalLogWeight, Real.exp_sum, diagonalNormalizer, ← Finset.prod_div_distrib]
  rw [diagonalPrior, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i x => Real.exp (scalarLogWeight (r i) (m i) (g i) x) /
      scalarNormalizer (p i) (r i) (g i))]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg
    (fun x => div_nonneg (Real.exp_pos _).le (scalarNormalizer_pos (hp i) _ _).le))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← scalar_tilt_eq_gaussian (hp i),
    tilted_apply_eq_ofReal_integral' _ (hs i), scalar_normalizer_integral (hp i)]

/-! ## The actual matrix-input log weight and its derivatives -/

/-- The constant term is zero; `posteriorWithConstant` below allows any constant.
The linear coefficient is an arbitrary vector, with no range condition on `H`. -/
def logWeight (H : Matrix (Fin n) (Fin n) ℝ) (μ g x : Euclid n) : ℝ :=
  inner ℝ g (x - μ) + matrixLogLikelihood H μ x

theorem logWeight_eq (H : Matrix (Fin n) (Fin n) ℝ) (μ g x : Euclid n) :
    logWeight H μ g x =
      inner ℝ g (x - μ) - inner ℝ (x - μ) (toEuclideanCLM (𝕜 := ℝ) H (x - μ)) / 2 := by
  unfold logWeight matrixLogLikelihood
  ring

theorem logWeight_continuous (H : Matrix (Fin n) (Fin n) ℝ) (μ g : Euclid n) :
    Continuous (logWeight H μ g) := by
  unfold logWeight matrixLogLikelihood
  fun_prop

theorem logWeight_measurable (H : Matrix (Fin n) (Fin n) ℝ) (μ g : Euclid n) :
    Measurable (logWeight H μ g) := (logWeight_continuous H μ g).measurable

theorem weight_measurable (H : Matrix (Fin n) (Fin n) ℝ) (μ g : Euclid n) :
    Measurable (fun x => Real.exp (logWeight H μ g x)) :=
  (Real.continuous_exp.comp (logWeight_continuous H μ g)).measurable

def score (H : Matrix (Fin n) (Fin n) ℝ) (μ g x : Euclid n) : Euclid n :=
  g + matrixScore H μ x

theorem score_at_mean (H : Matrix (Fin n) (Fin n) ℝ) (μ g : Euclid n) :
    score H μ g μ = g := by simp [score, matrixScore]

theorem logWeight_hasFDerivAt {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (μ g x : Euclid n) :
    HasFDerivAt (logWeight H μ g) (innerSL ℝ (score H μ g x)) x := by
  have hl : HasFDerivAt (fun z => inner ℝ g (z - μ)) (innerSL ℝ g) x := by
    convert! (innerSL ℝ g).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const μ) using 1
  convert! hl.add (matrixLogLikelihood_hasFDerivAt hH μ x) using 1
  simp [score]

theorem logWeight_hasFDerivAt_mean {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (μ g : Euclid n) :
    HasFDerivAt (logWeight H μ g) (innerSL ℝ g) μ := by
  simpa only [score_at_mean] using logWeight_hasFDerivAt hH μ g μ

theorem log_weight_hasFDerivAt_mean {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (μ g : Euclid n) :
    HasFDerivAt (fun x => Real.log (Real.exp (logWeight H μ g x))) (innerSL ℝ g) μ := by
  simpa only [Real.log_exp] using logWeight_hasFDerivAt_mean hH μ g

/-- The derivative of the score is the negative supplied curvature matrix. -/
theorem score_hasFDerivAt (H : Matrix (Fin n) (Fin n) ℝ) (μ g x : Euclid n) :
    HasFDerivAt (score H μ g) (-toEuclideanCLM (𝕜 := ℝ) H) x := by
  have h := (hasFDerivAt_const (g + toEuclideanCLM (𝕜 := ℝ) H μ) x).sub
    (toEuclideanCLM (𝕜 := ℝ) H).hasFDerivAt
  convert! h using 1
  · ext z
    simp [score, matrixScore, add_sub_assoc]
  · simp

/-! ## Change of coordinates preserves the specified log weight -/

def coordinateScore (L : Euclid n ≃L[ℝ] Euclid n) (g : Euclid n) : Vec n :=
  fromEuclid (L.toContinuousLinearMap.adjoint g)

theorem logWeight_coordinates (L : Euclid n ≃L[ℝ] Euclid n)
    (r : Fin n → ℝ≥0) (m : Vec n) (g : Euclid n) (x : Vec n) :
    logWeight (transformedPrecision L r) (coordinates L m) g (coordinates L x) =
      diagonalLogWeight r m (coordinateScore L g) x := by
  rw [logWeight, matrixLogLikelihood_transformed]
  have hinner : inner ℝ g (coordinates L x - coordinates L m) =
      ∑ i, coordinateScore L g i * (x i - m i) := by
    rw [← map_sub]
    change inner ℝ g (L.toContinuousLinearMap (toEuclid (x - m))) = _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    simp only [coordinateScore, fromEuclid, toEuclid, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Pi.sub_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hinner]
  simp only [conjugateLogLikelihood, ContinuousLinearEquiv.symm_apply_apply,
    diagonalLogLikelihood, scalarLogLikelihood, diagonalLogWeight, scalarLogWeight,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem coordinate_mean_update (L : Euclid n ≃L[ℝ] Euclid n)
    (r : Fin n → ℝ≥0) (m : Vec n) (g : Euclid n) :
    coordinates L (fun i => scalarMean 1 (r i) (m i) (coordinateScore L g i)) =
      coordinates L m +
        toEuclideanCLM (𝕜 := ℝ) (transformedCovariance L (fun i => (1 + r i)⁻¹)) g := by
  have hcov : toEuclideanCLM (𝕜 := ℝ)
      (transformedCovariance L (fun i => (1 + r i)⁻¹)) g =
      coordinates L (fun i => ((1 + r i)⁻¹ : ℝ≥0) * coordinateScore L g i) := by
    simp only [transformedCovariance, map_mul, mul_apply_eq_comp,
      toEuclideanCLM_transpose, toEuclideanCLM_coordinateMatrix,
      coordinates_apply, coordinateScore]
    apply congrArg L
    ext i
    exact mulVec_diagonal _ _ i
  rw [hcov, ← map_add]
  apply congrArg (coordinates L)
  funext i
  simp [scalarMean, div_eq_mul_inv, mul_comm]

/-- Normalization is computed in the constructed independent coordinates. -/
theorem normalizer_integral_coordinates (L : Euclid n ≃L[ℝ] Euclid n)
    (r : Fin n → ℝ≥0) (m : Vec n) (g : Euclid n) :
    (∫ x, Real.exp (logWeight (transformedPrecision L r) (coordinates L m) g x)
      ∂multivariateGaussian (coordinates L m) (transformedCovariance L (fun _ => 1))) =
        diagonalNormalizer (fun _ => 1) r (coordinateScore L g) := by
  have hp : multivariateGaussian (coordinates L m) (transformedCovariance L (fun _ => 1)) =
      conjugatePrior L (fun _ => 1) m := by simp [conjugatePrior_eq_gaussian]
  rw [hp, conjugatePrior]
  erw [integral_map_equiv (coordinates L).toHomeomorph.toMeasurableEquiv]
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
    logWeight_coordinates]
  exact diagonal_normalizer_integral (fun _ => zero_lt_one) r m _

/-- The posterior is defined using the actual exponential weight and prior integral. -/
def posterior (μ : Euclid n) (C H : Matrix (Fin n) (Fin n) ℝ)
    (g : Euclid n) : Measure (Euclid n) :=
  (multivariateGaussian μ C).tilted (logWeight H μ g)

theorem posterior_withDensity (μ : Euclid n) (C H : Matrix (Fin n) (Fin n) ℝ)
    (g : Euclid n) :
    posterior μ C H g = (multivariateGaussian μ C).withDensity
      (fun x => ENNReal.ofReal (Real.exp (logWeight H μ g x) /
        ∫ z, Real.exp (logWeight H μ g z) ∂multivariateGaussian μ C)) := rfl

theorem posterior_coordinates (L : Euclid n ≃L[ℝ] Euclid n)
    (r : Fin n → ℝ≥0) (m : Vec n) (g : Euclid n) :
    posterior (coordinates L m) (transformedCovariance L (fun _ => 1))
      (transformedPrecision L r) g =
        multivariateGaussian
          (coordinates L m + toEuclideanCLM (𝕜 := ℝ)
            (transformedCovariance L (fun i => (1 + r i)⁻¹)) g)
          (transformedCovariance L (fun i => (1 + r i)⁻¹)) := by
  have hp : multivariateGaussian (coordinates L m) (transformedCovariance L (fun _ => 1)) =
      conjugatePrior L (fun _ => 1) m := by simp [conjugatePrior_eq_gaussian]
  rw [posterior, hp, conjugatePrior]
  erw [tilted_map_equiv _ (coordinates L).toHomeomorph.toMeasurableEquiv]
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
    logWeight_coordinates]
  rw [diagonal_tilt_eq_pi (fun _ => zero_lt_one), piGaussian_map_coordinates,
    coordinate_mean_update]

/-! ## Arbitrary positive-definite covariance and semidefinite curvature -/

theorem normalizer_pos_integrable {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ g : Euclid n) :
    0 < (∫ x, Real.exp (logWeight H μ g x) ∂multivariateGaussian μ C) ∧
      Integrable (fun x => Real.exp (logWeight H μ g x)) (multivariateGaussian μ C) := by
  obtain ⟨L, r, hCr, hHr⟩ := exists_simultaneous_coordinates hC hH
  let m := (coordinates L).symm μ
  have hm : coordinates L m = μ := (coordinates L).apply_symm_apply μ
  have hz := normalizer_integral_coordinates L r m g
  rw [hm, ← hCr, ← hHr] at hz
  have hp : 0 < (∫ x, Real.exp (logWeight H μ g x) ∂multivariateGaussian μ C) := by
    rw [hz]
    exact diagonalNormalizer_pos (fun _ => zero_lt_one) r _
  refine ⟨hp, ?_⟩
  by_contra hi
  rw [integral_undef hi] at hp
  exact (lt_irrefl 0) hp

theorem normalizer_pos_finite {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ g : Euclid n) :
    0 < (∫⁻ x, ENNReal.ofReal (Real.exp (logWeight H μ g x)) ∂multivariateGaussian μ C) ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (logWeight H μ g x)) ∂multivariateGaussian μ C) < ∞ := by
  obtain ⟨hp, hi⟩ := normalizer_pos_integrable hC hH μ g
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))]
  exact ⟨ENNReal.ofReal_pos.mpr hp, ENNReal.ofReal_lt_top⟩

/-- Equality of the actual normalized weighted measure and the derived Gaussian.
Only covariance definiteness and curvature semidefiniteness are hypotheses. -/
theorem posterior_eq_gaussian {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ g : Euclid n) :
    posterior μ C H g = multivariateGaussian
      (μ + toEuclideanCLM (𝕜 := ℝ) ((C⁻¹ + H)⁻¹) g) ((C⁻¹ + H)⁻¹) := by
  obtain ⟨L, r, hCr, hHr⟩ := exists_simultaneous_coordinates hC hH
  let m := (coordinates L).symm μ
  have hm : coordinates L m = μ := (coordinates L).apply_symm_apply μ
  have hcov := posteriorCovariance_inverse_formula L (p := fun _ => 1) (fun _ => zero_lt_one) r
  simp only [inv_one, ← hCr, ← hHr] at hcov
  calc
    posterior μ C H g = posterior (coordinates L m)
        (transformedCovariance L (fun _ => 1)) (transformedPrecision L r) g := by
      rw [hm, ← hCr, ← hHr]
    _ = _ := by rw [posterior_coordinates, hm, hcov]

theorem posterior_covariance_posDef {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) : ((C⁻¹ + H)⁻¹).PosDef :=
  (hC.inv.add_posSemidef hH).inv

theorem posterior_probability {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ g : Euclid n) :
    IsProbabilityMeasure (posterior μ C H g) := by
  rw [posterior_eq_gaussian hC hH]
  infer_instance

theorem posterior_integrable_id {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ g : Euclid n) :
    Integrable (fun x => x) (posterior μ C H g) := by
  rw [posterior_eq_gaussian hC hH]
  exact IsGaussian.integrable_id

theorem posterior_memLp_two_id {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ g : Euclid n) :
    MemLp (fun x => x) 2 (posterior μ C H g) := by
  rw [posterior_eq_gaussian hC hH]
  exact IsGaussian.memLp_two_id

theorem posterior_mean {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ g : Euclid n) :
    (∫ x, x ∂posterior μ C H g) = μ + toEuclideanCLM (𝕜 := ℝ) ((C⁻¹ + H)⁻¹) g := by
  rw [posterior_eq_gaussian hC hH, integral_id_multivariateGaussian]

theorem posterior_covariance {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ g : Euclid n) (i j : Fin n) :
    cov[fun x => x i, fun x => x j; posterior μ C H g] = (C⁻¹ + H)⁻¹ i j := by
  rw [posterior_eq_gaussian hC hH]
  exact covariance_eval_multivariateGaussian (posterior_covariance_posDef hC hH).posSemidef i j

/-! ## An arbitrary additive constant cancels -/

theorem tilted_const_add {X : Type*} [MeasurableSpace X]
    (P : Measure X) (f : X → ℝ) (a : ℝ) :
    P.tilted (fun x => a + f x) = P.tilted f := by
  unfold Measure.tilted
  simp_rw [Real.exp_add]
  rw [integral_const_mul]
  congr 1
  funext x
  congr 1
  exact mul_div_mul_left _ _ (Real.exp_ne_zero a)

def posteriorWithConstant (μ : Euclid n) (C H : Matrix (Fin n) (Fin n) ℝ)
    (g : Euclid n) (a : ℝ) : Measure (Euclid n) :=
  (multivariateGaussian μ C).tilted (fun x => a + logWeight H μ g x)

theorem posteriorWithConstant_eq (μ : Euclid n) (C H : Matrix (Fin n) (Fin n) ℝ)
    (g : Euclid n) (a : ℝ) : posteriorWithConstant μ C H g a = posterior μ C H g :=
  tilted_const_add _ _ a

theorem normalizer_withConstant (μ : Euclid n) (C H : Matrix (Fin n) (Fin n) ℝ)
    (g : Euclid n) (a : ℝ) :
    (∫ x, Real.exp (a + logWeight H μ g x) ∂multivariateGaussian μ C) =
      Real.exp a * ∫ x, Real.exp (logWeight H μ g x) ∂multivariateGaussian μ C := by
  simp_rw [Real.exp_add]
  exact integral_const_mul _ _

theorem normalizer_withConstant_pos_integrable {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ g : Euclid n) (a : ℝ) :
    0 < (∫ x, Real.exp (a + logWeight H μ g x) ∂multivariateGaussian μ C) ∧
      Integrable (fun x => Real.exp (a + logWeight H μ g x)) (multivariateGaussian μ C) := by
  obtain ⟨hp, hi⟩ := normalizer_pos_integrable hC hH μ g
  refine ⟨?_, ?_⟩
  · rw [normalizer_withConstant]
    exact mul_pos (Real.exp_pos a) hp
  · simpa only [Real.exp_add] using hi.const_mul (Real.exp a)

theorem weight_withConstant_measurable (H : Matrix (Fin n) (Fin n) ℝ)
    (μ g : Euclid n) (a : ℝ) :
    Measurable (fun x => Real.exp (a + logWeight H μ g x)) :=
  (measurable_const.add (logWeight_measurable H μ g)).exp

theorem normalizer_withConstant_pos_finite {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ g : Euclid n) (a : ℝ) :
    0 < (∫⁻ x, ENNReal.ofReal (Real.exp (a + logWeight H μ g x)) ∂multivariateGaussian μ C) ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (a + logWeight H μ g x)) ∂multivariateGaussian μ C) < ∞ := by
  obtain ⟨hp, hi⟩ := normalizer_withConstant_pos_integrable hC hH μ g a
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))]
  exact ⟨ENNReal.ofReal_pos.mpr hp, ENNReal.ofReal_lt_top⟩

theorem posteriorWithConstant_eq_gaussian {C H : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) (hH : H.PosSemidef) (μ g : Euclid n) (a : ℝ) :
    posteriorWithConstant μ C H g a = multivariateGaussian
      (μ + toEuclideanCLM (𝕜 := ℝ) ((C⁻¹ + H)⁻¹) g) ((C⁻¹ + H)⁻¹) := by
  rw [posteriorWithConstant_eq, posterior_eq_gaussian hC hH]

theorem logWeight_withConstant_hasFDerivAt_mean {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (μ g : Euclid n) (a : ℝ) :
    HasFDerivAt (fun x => a + logWeight H μ g x) (innerSL ℝ g) μ :=
  (logWeight_hasFDerivAt_mean hH μ g).const_add a

theorem logWeight_fderiv {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (μ g x : Euclid n) :
    fderiv ℝ (logWeight H μ g) x = innerSL ℝ (score H μ g x) :=
  (logWeight_hasFDerivAt hH μ g x).fderiv

/-- The second Fréchet derivative is the bilinear form represented by `-H`. -/
theorem logWeight_hessian {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (μ g x : Euclid n) :
    HasFDerivAt (fun z => fderiv ℝ (logWeight H μ g) z)
      ((innerSL ℝ).comp (-toEuclideanCLM (𝕜 := ℝ) H)) x := by
  simp_rw [logWeight_fderiv hH]
  exact (innerSL ℝ).hasFDerivAt.comp x (score_hasFDerivAt H μ g x)

/-! ## Concrete singular-curvature and zero-curvature examples -/

def rankOneCurvature : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]

def nullDirectionScore : Euclid 2 := toEuclid ![0, 1]

def rankOnePosteriorCovariance : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1]

theorem rankOneCurvature_posSemidef : rankOneCurvature.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num

theorem rankOneCurvature_singular : rankOneCurvature.det = 0 := by
  simp [rankOneCurvature, det_diagonal, Fin.prod_univ_two]

theorem nullDirectionScore_ne_zero : nullDirectionScore ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : Euclid 2 => x 1) h
  norm_num [nullDirectionScore, toEuclid] at h1

/-- This gradient cannot be produced by any mode in the centered construction. -/
theorem nullDirectionScore_not_in_range :
    ¬ ∃ v : Euclid 2, toEuclideanCLM (𝕜 := ℝ) rankOneCurvature v = nullDirectionScore := by
  rintro ⟨v, hv⟩
  have h1 := congrArg (fun x : Euclid 2 => x 1) hv
  change (rankOneCurvature *ᵥ fromEuclid v) 1 = 1 at h1
  norm_num [rankOneCurvature, mulVec_diagonal] at h1

theorem no_centered_mode :
    ¬ ∃ b : Euclid 2, matrixScore rankOneCurvature b 0 = nullDirectionScore := by
  simpa only [matrixScore, sub_zero] using nullDirectionScore_not_in_range

theorem rankOne_inverse :
    (((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ + rankOneCurvature)⁻¹) =
      rankOnePosteriorCovariance := by
  simp only [inv_one]
  have hd : (1 : Matrix (Fin 2) (Fin 2) ℝ) + rankOneCurvature = diagonal ![2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rankOneCurvature, Matrix.one_apply, diagonal]
  rw [hd]
  apply Matrix.inv_eq_right_inv
  rw [rankOnePosteriorCovariance, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.one_apply, diagonal]

theorem rankOne_covariance_apply_score :
    toEuclideanCLM (𝕜 := ℝ) rankOnePosteriorCovariance nullDirectionScore =
      nullDirectionScore := by
  ext i
  change (rankOnePosteriorCovariance *ᵥ ![0, 1]) i = (![0, 1] : Vec 2) i
  fin_cases i <;> norm_num [rankOnePosteriorCovariance, mulVec_diagonal]

theorem rankOne_posterior_law :
    posterior 0 1 rankOneCurvature nullDirectionScore =
      multivariateGaussian nullDirectionScore rankOnePosteriorCovariance := by
  rw [posterior_eq_gaussian Matrix.PosDef.one rankOneCurvature_posSemidef,
    rankOne_inverse, rankOne_covariance_apply_score, zero_add]

theorem rankOne_posterior_mean :
    (∫ x, x ∂posterior 0 1 rankOneCurvature nullDirectionScore) = nullDirectionScore := by
  rw [rankOne_posterior_law, integral_id_multivariateGaussian]

theorem rankOne_posterior_covariance (i j : Fin 2) :
    cov[fun x => x i, fun x => x j; posterior 0 1 rankOneCurvature nullDirectionScore] =
      rankOnePosteriorCovariance i j := by
  rw [posterior_covariance Matrix.PosDef.one rankOneCurvature_posSemidef, rankOne_inverse]

theorem rankOne_posterior_mass :
    posterior 0 1 rankOneCurvature nullDirectionScore Set.univ = 1 := by
  rw [rankOne_posterior_law]
  exact measure_univ

theorem rankOne_normalizer_pos_finite :
    0 < (∫⁻ x, ENNReal.ofReal (Real.exp (logWeight rankOneCurvature 0 nullDirectionScore x))
      ∂multivariateGaussian 0 1) ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (logWeight rankOneCurvature 0 nullDirectionScore x))
      ∂multivariateGaussian 0 1) < ∞ :=
  normalizer_pos_finite Matrix.PosDef.one rankOneCurvature_posSemidef 0 nullDirectionScore

theorem rankOne_score_at_mean :
    HasFDerivAt (logWeight rankOneCurvature 0 nullDirectionScore) (innerSL ℝ nullDirectionScore) 0 :=
  logWeight_hasFDerivAt_mean rankOneCurvature_posSemidef 0 nullDirectionScore

theorem zero_curvature_logWeight (μ g x : Euclid n) :
    logWeight 0 μ g x = inner ℝ g (x - μ) := by
  simp [logWeight, matrixLogLikelihood]

theorem zero_curvature_posterior_law :
    posterior 0 1 0 nullDirectionScore = multivariateGaussian nullDirectionScore 1 := by
  rw [posterior_eq_gaussian Matrix.PosDef.one Matrix.PosSemidef.zero]
  simp

theorem zero_curvature_posterior_mean :
    (∫ x, x ∂posterior 0 1 0 nullDirectionScore) = nullDirectionScore := by
  rw [zero_curvature_posterior_law, integral_id_multivariateGaussian]

theorem zero_curvature_nonzero_update :
    (∫ x, x ∂posterior 0 1 0 nullDirectionScore) ≠ 0 := by
  rw [zero_curvature_posterior_mean]
  exact nullDirectionScore_ne_zero

theorem zero_curvature_posterior_mass : posterior 0 1 0 nullDirectionScore Set.univ = 1 := by
  rw [zero_curvature_posterior_law]
  exact measure_univ

theorem zero_curvature_normalizer_pos_finite :
    0 < (∫⁻ x, ENNReal.ofReal (Real.exp (logWeight 0 0 nullDirectionScore x))
      ∂multivariateGaussian 0 1) ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (logWeight 0 0 nullDirectionScore x))
      ∂multivariateGaussian 0 1) < ∞ :=
  normalizer_pos_finite Matrix.PosDef.one Matrix.PosSemidef.zero 0 nullDirectionScore

end AdamW.BayesianQuadratic
