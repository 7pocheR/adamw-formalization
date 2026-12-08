import AdamW.Bayesian

/-!
# Moments of iterated Gaussian transitions

The marginal measures are constructed by repeated composition of the existing
transition kernel. Gaussian laws and moment formulas are consequences of this
recursion. The bounds concern unconditioned marginal distributions, not bounded
infinite sample paths or stability after observation updates.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal RealInnerProductSpace MatrixOrder

namespace AdamW.Bayesian

variable {n : ℕ}

/-- Marginals of the time-homogeneous transition, before any observations. -/
def transitionMarginal (m : Euclid n) (S F Q : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Measure (Euclid n)
  | 0 => multivariateGaussian m S
  | t + 1 => transition F Q ∘ₘ transitionMarginal m S F Q t

instance transitionMarginal_probability (m : Euclid n)
    (S F Q : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    IsProbabilityMeasure (transitionMarginal m S F Q t) := by
  induction t with
  | zero => dsimp [transitionMarginal]; infer_instance
  | succ t ih =>
    let := ih
    dsimp only [transitionMarginal]
    infer_instance

/-- Explicit candidate covariance for scalar drift; identified with the actual
covariance of `transitionMarginal` below. -/
def scalarCovariance (r : ℝ) (S Q : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (r ^ 2) ^ t • S + (∑ k ∈ Finset.range t, (r ^ 2) ^ k) • Q

theorem scalarCovariance_posSemidef (r : ℝ)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (t : ℕ) : (scalarCovariance r S Q t).PosSemidef :=
  (hS.smul (pow_nonneg (sq_nonneg r) t)).add
    (hQ.smul (Finset.sum_nonneg fun k _ => pow_nonneg (sq_nonneg r) k))

theorem scalar_drift_covariance (r : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    (r • (1 : Matrix (Fin n) (Fin n) ℝ)) * C *
      (r • (1 : Matrix (Fin n) (Fin n) ℝ)).transpose = r ^ 2 • C := by
  simp [Matrix.transpose_smul, smul_smul, pow_two]

theorem scalarCovariance_succ (r : ℝ) (S Q : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    scalarCovariance r S Q (t + 1) =
      (r • (1 : Matrix (Fin n) (Fin n) ℝ)) * scalarCovariance r S Q t *
        (r • (1 : Matrix (Fin n) (Fin n) ℝ)).transpose + Q := by
  rw [scalar_drift_covariance]
  simp only [scalarCovariance, geom_sum_succ, pow_succ', smul_add, smul_smul,
    add_smul, one_smul]
  abel

/-- Finite-time law, derived from kernel composition and one-step prediction. -/
theorem transitionMarginal_eq_gaussian (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (r : ℝ) (t : ℕ) :
    transitionMarginal m S (r • 1) Q t =
      multivariateGaussian (r ^ t • m) (scalarCovariance r S Q t) := by
  induction t with
  | zero => simp [transitionMarginal, scalarCovariance]
  | succ t ih =>
    rw [transitionMarginal, ih]
    change prediction (r ^ t • m) (scalarCovariance r S Q t) (r • 1) Q = _
    rw [prediction_eq_gaussian _ (scalarCovariance_posSemidef r hS hQ t) _ hQ,
      ← scalarCovariance_succ]
    congr 1
    simp [pow_succ', smul_smul, mul_comm]

theorem transitionMarginal_memLp (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (r : ℝ) (t : ℕ) : MemLp id 2 (transitionMarginal m S (r • 1) Q t) := by
  rw [transitionMarginal_eq_gaussian m hS hQ]
  exact IsGaussian.memLp_two_id

theorem transitionMarginal_coordinate_memLp (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (r : ℝ) (t : ℕ) (i : Fin n) :
    MemLp (fun x : Euclid n => x i) 2 (transitionMarginal m S (r • 1) Q t) := by
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).comp_memLp'
    (transitionMarginal_memLp m hS hQ r t)

theorem transitionMarginal_mean (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (r : ℝ) (t : ℕ) :
    (∫ x, x ∂transitionMarginal m S (r • 1) Q t) = r ^ t • m := by
  rw [transitionMarginal_eq_gaussian m hS hQ, integral_id_multivariateGaussian]

theorem transitionMarginal_coordinate_mean (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (r : ℝ) (t : ℕ) (i : Fin n) :
    (∫ x, x i ∂transitionMarginal m S (r • 1) Q t) = r ^ t * m i := by
  have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).integral_comp_comm
    ((transitionMarginal_memLp m hS hQ r t).integrable (by norm_num))
  simpa [transitionMarginal_mean m hS hQ r t] using h

theorem transitionMarginal_covariance (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (r : ℝ) (t : ℕ) (i j : Fin n) :
    cov[fun x => x i, fun x => x j; transitionMarginal m S (r • 1) Q t] =
      (r ^ 2) ^ t * S i j + (∑ k ∈ Finset.range t, (r ^ 2) ^ k) * Q i j := by
  rw [transitionMarginal_eq_gaussian m hS hQ,
    covariance_eval_multivariateGaussian (scalarCovariance_posSemidef r hS hQ t)]
  rfl

theorem transitionMarginal_variance (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (r : ℝ) (t : ℕ) (i : Fin n) :
    Var[fun x => x i; transitionMarginal m S (r • 1) Q t] =
      (r ^ 2) ^ t * S i i + (∑ k ∈ Finset.range t, (r ^ 2) ^ k) * Q i i := by
  rw [← covariance_self (by fun_prop)]
  exact transitionMarginal_covariance m hS hQ r t i i

theorem transitionMarginal_coordinate_sq_integrable (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (r : ℝ) (t : ℕ) (i : Fin n) :
    Integrable (fun x : Euclid n => (x i) ^ 2) (transitionMarginal m S (r • 1) Q t) :=
  (transitionMarginal_coordinate_memLp m hS hQ r t i).integrable_sq

/-- Actual second moment, with integrability established independently above. -/
theorem transitionMarginal_coordinate_secondMoment (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (r : ℝ) (t : ℕ) (i : Fin n) :
    (∫ x, (x i) ^ 2 ∂transitionMarginal m S (r • 1) Q t) =
      (r ^ 2) ^ t * (S i i + (m i) ^ 2) +
        (∑ k ∈ Finset.range t, (r ^ 2) ^ k) * Q i i := by
  have h := variance_eq_sub (transitionMarginal_coordinate_memLp m hS hQ r t i)
  rw [transitionMarginal_variance m hS hQ r t i,
    transitionMarginal_coordinate_mean m hS hQ r t i] at h
  have hp : (r ^ t) ^ 2 = (r ^ 2) ^ t := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [Pi.pow_apply] at h
  rw [mul_pow, hp] at h
  linarith

theorem scalar_geometric_bound {r : ℝ} (hr : r ^ 2 < 1) (t : ℕ) :
    (∑ k ∈ Finset.range t, (r ^ 2) ^ k) ≤ 1 / (1 - r ^ 2) := by
  apply (le_div_iff₀ (sub_pos.mpr hr)).2
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg (sq_nonneg r) t]

theorem scalar_geometric_eq {r : ℝ} (hr : r ^ 2 < 1) (t : ℕ) :
    (∑ k ∈ Finset.range t, (r ^ 2) ^ k) = (1 - (r ^ 2) ^ t) / (1 - r ^ 2) :=
  (eq_div_iff (sub_pos.mpr hr).ne').2 (geom_sum_mul_neg _ _)

/-- Uniform coordinate-variance bound for the actual recursively defined law. -/
theorem transitionMarginal_variance_le (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    {r : ℝ} (hr : r ^ 2 < 1) (t : ℕ) (i : Fin n) :
    Var[fun x => x i; transitionMarginal m S (r • 1) Q t] ≤
      S i i + Q i i / (1 - r ^ 2) := by
  rw [transitionMarginal_variance m hS hQ]
  calc
    _ ≤ 1 * S i i + (1 / (1 - r ^ 2)) * Q i i :=
      add_le_add (mul_le_mul_of_nonneg_right
        (pow_le_one₀ (sq_nonneg r) hr.le) hS.diag_nonneg)
        (mul_le_mul_of_nonneg_right (scalar_geometric_bound hr t) hQ.diag_nonneg)
    _ = _ := by ring

/-- Explicit finite second-moment bound, uniform in the time index. -/
theorem transitionMarginal_coordinate_secondMoment_le (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    {r : ℝ} (hr : r ^ 2 < 1) (t : ℕ) (i : Fin n) :
    (∫ x, (x i) ^ 2 ∂transitionMarginal m S (r • 1) Q t) ≤
      S i i + (m i) ^ 2 + Q i i / (1 - r ^ 2) := by
  rw [transitionMarginal_coordinate_secondMoment m hS hQ]
  calc
    _ ≤ 1 * (S i i + (m i) ^ 2) + (1 / (1 - r ^ 2)) * Q i i :=
      add_le_add (mul_le_mul_of_nonneg_right
        (pow_le_one₀ (sq_nonneg r) hr.le) (add_nonneg hS.diag_nonneg (sq_nonneg _)))
        (mul_le_mul_of_nonneg_right (scalar_geometric_bound hr t) hQ.diag_nonneg)
    _ = _ := by ring

theorem transitionMarginal_norm_sq_integrable (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (r : ℝ) (t : ℕ) :
    Integrable (fun x : Euclid n => ‖x‖ ^ 2) (transitionMarginal m S (r • 1) Q t) :=
  (transitionMarginal_memLp m hS hQ r t).norm.integrable_sq

/-- Exact Euclidean second moment of the iterated transition law. -/
theorem transitionMarginal_secondMoment (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (r : ℝ) (t : ℕ) :
    (∫ x, ‖x‖ ^ 2 ∂transitionMarginal m S (r • 1) Q t) =
      (r ^ 2) ^ t * (S.trace + ‖m‖ ^ 2) +
        (∑ k ∈ Finset.range t, (r ^ 2) ^ k) * Q.trace := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ =>
    transitionMarginal_coordinate_sq_integrable m hS hQ r t i)]
  simp_rw [transitionMarginal_coordinate_secondMoment m hS hQ]
  simp [Matrix.trace, Finset.sum_add_distrib, Finset.mul_sum, mul_add]

/-- A finite constant depending only on the initial moments and noise covariance
bounds the actual Euclidean second moment at every time. -/
theorem transitionMarginal_secondMoment_le (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    {r : ℝ} (hr : r ^ 2 < 1) (t : ℕ) :
    (∫ x, ‖x‖ ^ 2 ∂transitionMarginal m S (r • 1) Q t) ≤
      S.trace + ‖m‖ ^ 2 + Q.trace / (1 - r ^ 2) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ =>
    transitionMarginal_coordinate_sq_integrable m hS hQ r t i)]
  calc
    _ ≤ ∑ i : Fin n, (S i i + (m i) ^ 2 + Q i i / (1 - r ^ 2)) :=
      Finset.sum_le_sum fun i _ => transitionMarginal_coordinate_secondMoment_le m hS hQ hr t i
    _ = _ := by simp [Matrix.trace, Finset.sum_add_distrib, Finset.sum_div]

theorem decay_contraction_iff (lam : ℝ) : (1 - lam) ^ 2 < 1 ↔ 0 < lam ∧ lam < 2 := by
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg lam, sq_nonneg (lam - 2)]
  · rintro ⟨h0, h2⟩
    nlinarith [mul_pos h0 (sub_pos.mpr h2)]

/-- The finite-time law with the paper's drift written literally as `I - lam I`. -/
theorem decayMarginal_eq_gaussian (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (lam : ℝ) (t : ℕ) :
    transitionMarginal m S (1 - lam • 1) Q t =
      multivariateGaussian ((1 - lam) ^ t • m) (scalarCovariance (1 - lam) S Q t) := by
  have hF : (1 : Matrix (Fin n) (Fin n) ℝ) - lam • 1 = (1 - lam) • 1 := by
    simp [sub_smul]
  rw [hF]
  exact transitionMarginal_eq_gaussian m hS hQ (1 - lam) t

/-- The means converge to zero for either sign of the contractive scalar drift. -/
theorem transitionMarginal_mean_tendsto (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    {r : ℝ} (hr : r ^ 2 < 1) :
    Filter.Tendsto (fun t => ∫ x, x ∂transitionMarginal m S (r • 1) Q t)
      Filter.atTop (nhds 0) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one ((sq_lt_one_iff_abs_lt_one r).1 hr)
  simpa only [transitionMarginal_mean m hS hQ, zero_smul] using hp.smul_const m

/-- Section 3 refinement: scalar decay bounds marginal second moments when
`0 < lam < 2`. No positive-definiteness assumption is needed. -/
theorem decayMarginal_coordinate_secondMoment_le (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    {lam : ℝ} (h0 : 0 < lam) (h2 : lam < 2) (t : ℕ) (i : Fin n) :
    (∫ x, (x i) ^ 2 ∂transitionMarginal m S (1 - lam • 1) Q t) ≤
      S i i + (m i) ^ 2 + Q i i / (1 - (1 - lam) ^ 2) := by
  have hF : (1 : Matrix (Fin n) (Fin n) ℝ) - lam • 1 = (1 - lam) • 1 := by
    simp [sub_smul]
  rw [hF]
  exact transitionMarginal_coordinate_secondMoment_le m hS hQ
    ((decay_contraction_iff lam).2 ⟨h0, h2⟩) t i

/-- The full Euclidean second-moment bound for the paper's `I - lam I` drift. -/
theorem decayMarginal_secondMoment_le (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    {lam : ℝ} (h0 : 0 < lam) (h2 : lam < 2) (t : ℕ) :
    (∫ x, ‖x‖ ^ 2 ∂transitionMarginal m S (1 - lam • 1) Q t) ≤
      S.trace + ‖m‖ ^ 2 + Q.trace / (1 - (1 - lam) ^ 2) := by
  have hF : (1 : Matrix (Fin n) (Fin n) ℝ) - lam • 1 = (1 - lam) • 1 := by
    simp [sub_smul]
  rw [hF]
  exact transitionMarginal_secondMoment_le m hS hQ
    ((decay_contraction_iff lam).2 ⟨h0, h2⟩) t

/-- Every covariance entry converges to the stationary covariance entry. -/
theorem transitionMarginal_covariance_tendsto (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    {r : ℝ} (hr : r ^ 2 < 1) (i j : Fin n) :
    Filter.Tendsto
      (fun t => cov[fun x => x i, fun x => x j; transitionMarginal m S (r • 1) Q t])
      Filter.atTop (nhds (Q i j / (1 - r ^ 2))) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr
  have h := (hp.mul_const (S i j)).add
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub hp).div_const (1 - r ^ 2)).mul_const (Q i j))
  simpa only [transitionMarginal_covariance m hS hQ, scalar_geometric_eq hr,
    zero_mul, sub_zero, zero_add, div_mul_eq_mul_div, one_mul] using h

/-- The Gaussian with zero mean and covariance `Q / (1-r²)` is invariant under
the actual Markov kernel, including when `Q` is singular or zero. -/
theorem transition_stationary_gaussian {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) {r : ℝ} (hr : r ^ 2 < 1) :
    transition (r • 1) Q ∘ₘ multivariateGaussian 0 ((1 / (1 - r ^ 2)) • Q) =
      multivariateGaussian 0 ((1 / (1 - r ^ 2)) • Q) := by
  change prediction 0 ((1 / (1 - r ^ 2)) • Q) (r • 1) Q = _
  rw [prediction_eq_gaussian _ (hQ.smul (by positivity)) _ hQ,
    map_zero, scalar_drift_covariance, smul_smul]
  congr 1
  have hc : r ^ 2 * (1 / (1 - r ^ 2)) + 1 = 1 / (1 - r ^ 2) := by
    field_simp [(sub_pos.mpr hr).ne']
    ring
  calc
    _ = (r ^ 2 * (1 / (1 - r ^ 2)) + 1) • Q := by rw [add_smul, one_smul]
    _ = _ := by rw [hc]

/-- Initializing at the invariant Gaussian keeps every marginal equal to it. -/
theorem transitionMarginal_stationary {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) {r : ℝ} (hr : r ^ 2 < 1) (t : ℕ) :
    transitionMarginal 0 ((1 / (1 - r ^ 2)) • Q) (r • 1) Q t =
      multivariateGaussian 0 ((1 / (1 - r ^ 2)) • Q) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [transitionMarginal, ih, transition_stationary_gaussian hQ hr]

/-! ## Degenerate cases and failure at the contraction boundary -/

/-- Without drift contraction, positive noise accumulates linearly in variance. -/
theorem transitionMarginal_unitDrift_variance (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (t : ℕ) (i : Fin n) :
    Var[fun x => x i; transitionMarginal m S 1 Q t] = S i i + (t : ℝ) * Q i i := by
  simpa using transitionMarginal_variance m hS hQ 1 t i

/-- A concrete probability model with no uniform variance bound: zero initial
covariance, unit noise, and `lam = 0`. -/
theorem unitDrift_variance_unbounded (B : ℝ) :
    ∃ t : ℕ, B < Var[fun x => x (0 : Fin 1);
      transitionMarginal (0 : Euclid 1) 0 1 1 t] := by
  obtain ⟨t, ht⟩ := exists_nat_gt B
  refine ⟨t, ?_⟩
  simpa [transitionMarginal_unitDrift_variance _ Matrix.PosSemidef.zero
    Matrix.PosSemidef.one] using ht

/-- The other boundary, `lam = 2`, also accumulates unit noise linearly. -/
theorem negativeUnitDrift_variance (t : ℕ) :
    Var[fun x => x (0 : Fin 1); transitionMarginal (0 : Euclid 1) 0
      ((-1 : ℝ) • 1) 1 t] = (t : ℝ) := by
  simpa using transitionMarginal_variance (0 : Euclid 1) Matrix.PosSemidef.zero
    Matrix.PosSemidef.one (-1) t 0

/-- Zero noise and zero initial covariance are admissible and have zero variance. -/
theorem noiseless_deterministic_variance (m : Euclid n) (r : ℝ) (t : ℕ) (i : Fin n) :
    Var[fun x => x i; transitionMarginal m 0 (r • 1) 0 t] = 0 := by
  simpa using transitionMarginal_variance m Matrix.PosSemidef.zero
    Matrix.PosSemidef.zero r t i

/-- At `lam = 1`, one transition gives exactly the centered noise law. -/
theorem zeroDrift_marginal (m : Euclid n)
    {S Q : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (t : ℕ) : transitionMarginal m S 0 Q (t + 1) = multivariateGaussian 0 Q := by
  simpa [scalarCovariance, geom_sum_succ] using transitionMarginal_eq_gaussian m hS hQ 0 (t + 1)

/-- A concrete bound with nonzero singular initial and noise covariances and
sign-alternating, contractive drift (`lam = 3/2`). -/
theorem singularCovariances_secondMoment_bound (t : ℕ) :
    (∫ x, ‖x‖ ^ 2 ∂transitionMarginal (toEuclid ![2, 3])
      (Matrix.diagonal ![0, 2]) (1 - (3 / 2 : ℝ) • 1)
      (Matrix.diagonal ![1, 0]) t) ≤ 49 / 3 := by
  have hS : (Matrix.diagonal ![0, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num
  have hQ : (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num
  have h := decayMarginal_secondMoment_le (toEuclid ![2, 3]) hS hQ
    (lam := 3 / 2) (by norm_num) (by norm_num) t
  norm_num [Matrix.trace, EuclideanSpace.real_norm_sq_eq, toEuclid,
    Fin.sum_univ_two] at h ⊢
  exact h

example : (Matrix.diagonal ![0, 2] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
  norm_num [Matrix.det_fin_two]

example : (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
  norm_num [Matrix.det_fin_two]

example : ¬ ((1 - (0 : ℝ)) ^ 2 < 1) := by norm_num

example : ¬ ((1 - (2 : ℝ)) ^ 2 < 1) := by norm_num

example : ¬ ((1 - (3 : ℝ)) ^ 2 < 1) := by norm_num

example : ¬ (Matrix.diagonal ![-1, 0] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  intro h
  have := h.diag_nonneg (i := 0)
  norm_num at this

end AdamW.Bayesian
