import AdamW.BayesianAdamSteadyState

/-!
# Conditional bounds for the reduced covariance equations

Aitchison, arXiv:1807.07540v1, pp. 7–8, Eqs. 19–21 uses a reduced,
average-Fisher covariance equation. `ReducedEquation` is that mathematical
model, with the weight-noise term retained. It is not an exact posterior
fixed-point theorem or an error estimate for the reduction in Eq. 19.

The zero-weight-noise specialization, positive coupling, positive momentum
rate, positive supplied average Fisher parameter and variance domains are
explicit hypotheses. The cross gain is derived, including its sign. A bound
on the momentum variance gives a quantitative cross-gain enclosure and a
fixed-point update bound. The direct weight-variance times score term remains.

`LeadingOrderEquations` drops the momentum-variance term only in the pp
equation. It does not assert that a covariance with pp entry zero solves all
the reduced equations. The latter substitution is inconsistent on the stated
domain. No theorem identifies the average Fisher parameter with Algorithm 2's
finite-time second moment, bias correction or denominator.
-/

noncomputable section

open Matrix
open scoped MatrixOrder

namespace AdamW.BayesianReducedCovariance

open AdamW.BayesianAdamSteadyState

private theorem nonneg_le_of_square_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x * x ≤ y * y) : x ≤ y := by
  have hs := Real.sqrt_le_sqrt hxy
  simpa only [Real.sqrt_mul_self hx, Real.sqrt_mul_self hy] using hs

/-- Symmetric weight/momentum covariance entries, in that coordinate order. -/
def covariance (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, c]

/-- Eq. 16 with the weight-decay entry specialized to zero. This operation
does not change the separate transition noise `noise etaW rho`. -/
def reducedDrift (eta rho : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, -eta; 0, rho]

/-- The reduced steady covariance model `Q = A S + S Aᵀ + S H S`.
`h` is a supplied average Fisher parameter. Its constancy and the replacement
of the approximate Eq. 19 by this equality are model hypotheses. -/
def ReducedEquation (eta rho h etaW a b c : ℝ) : Prop :=
  noise etaW rho =
    reducedDrift eta rho * covariance a b c +
      covariance a b c * (reducedDrift eta rho).transpose +
      covariance a b c * precision h * covariance a b c

/-- Necessary scalar variance conditions, kept separate from the reduced equation. -/
structure VarianceDomain (a b c : ℝ) : Prop where
  weight_nonneg : 0 ≤ a
  momentum_nonneg : 0 ≤ c
  determinant_nonneg : b ^ 2 ≤ a * c

theorem varianceDomain_of_posSemidef {a b c : ℝ}
    (hS : (covariance a b c).PosSemidef) : VarianceDomain a b c := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ covariance a b c 0 0
    exact hS.diag_nonneg
  · change 0 ≤ covariance a b c 1 1
    exact hS.diag_nonneg
  · have hd := hS.det_nonneg
    simp only [covariance, Matrix.det_fin_two_of] at hd
    nlinarith

/-- All scalar components, including the noise omitted from Eq. 20.
The wp and pw equations coincide by symmetry. -/
theorem reducedEquation_iff (eta rho h etaW a b c : ℝ) :
    ReducedEquation eta rho h etaW a b c ↔
      etaW ^ 2 = -2 * eta * b + h * a ^ 2 ∧
      0 = rho * b - eta * c + h * a * b ∧
      rho ^ 2 = 2 * rho * c + h * b ^ 2 := by
  constructor
  · intro heq
    have hw := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) heq
    have hwp := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) heq
    have hp := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) heq
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply] at hw hwp hp
    simp [noise, reducedDrift, covariance, precision] at hw hwp hp
    exact ⟨by nlinarith [hw], by nlinarith [hwp], by nlinarith [hp]⟩
  · rintro ⟨hw, hwp, hp⟩
    unfold ReducedEquation
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.transpose_apply] <;>
      simp [noise, reducedDrift, covariance, precision] <;> nlinarith [hw, hwp, hp]

/-- Removing weight noise is an extra specialization, not a consequence of
removing the decay entry of the drift. -/
theorem noise_eq_zero_weight_iff (etaW rho : ℝ) :
    noise etaW rho = noise 0 rho ↔ etaW = 0 := by
  constructor
  · intro heq
    have hw := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) heq
    simp [noise] at hw
    nlinarith [sq_nonneg etaW]
  · rintro rfl
    rfl

/-- The ww equation selects the nonnegative cross branch when weight noise is zero. -/
theorem cross_nonneg_of_weight_equation {eta h a b : ℝ}
    (heta : 0 < eta) (hh : 0 ≤ h)
    (hw : 0 = -2 * eta * b + h * a ^ 2) : 0 ≤ b := by
  by_contra hb
  have hneg : eta * b < 0 := mul_neg_of_pos_of_neg heta (lt_of_not_ge hb)
  have hvar : 0 ≤ h * a ^ 2 := mul_nonneg hh (sq_nonneg a)
  nlinarith

/-- All three entries are strictly positive on the nonnegative weight-variance
domain. In particular, zero direct score coefficient is not a covariance theorem. -/
theorem positive_entries {eta rho h a b c : ℝ}
    (heta : 0 < eta) (hr : 0 < rho) (hh : 0 < h) (ha : 0 ≤ a)
    (heq : ReducedEquation eta rho h 0 a b c) : 0 < a ∧ 0 < b ∧ 0 < c := by
  obtain ⟨hw, hwp, hp⟩ := (reducedEquation_iff eta rho h 0 a b c).mp heq
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hw
  have hb0 := cross_nonneg_of_weight_equation heta hh.le hw
  have hbne : b ≠ 0 := by
    intro hb
    have hprod : eta * c = 0 := by simpa [hb] using hwp.symm
    have hc : c = 0 := (mul_eq_zero.mp hprod).resolve_left heta.ne'
    have hp0 : rho ^ 2 = 0 := by simpa [hb, hc] using hp
    nlinarith [sq_pos_of_ne_zero hr.ne']
  have hb : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbne)
  have ha' : 0 < a := by
    by_contra hna
    have ha0 : a = 0 := le_antisymm (le_of_not_gt hna) ha
    have hmul : 0 < eta * b := mul_pos heta hb
    simp only [ha0, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hw
    nlinarith
  have hsum : 0 < rho + h * a :=
    add_pos_of_pos_of_nonneg hr (mul_nonneg hh.le ha)
  have hprod : 0 < b * (rho + h * a) := mul_pos hb hsum
  have hc : 0 < c := by
    by_contra hnc
    have hnon : eta * c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos heta.le (le_of_not_gt hnc)
    nlinarith [hwp]
  exact ⟨ha', hb, hc⟩

/-- The nonnegative weight variance is the positive square-root branch of ww. -/
theorem weight_variance_eq_sqrt {eta rho h a b c : ℝ}
    (hh : 0 < h) (ha : 0 ≤ a) (heq : ReducedEquation eta rho h 0 a b c) :
    a = Real.sqrt (2 * eta * b / h) := by
  have hw := ((reducedEquation_iff eta rho h 0 a b c).mp heq).1
  have hs : a ^ 2 = 2 * eta * b / h := by
    apply (eq_div_iff hh.ne').mpr
    nlinarith [hw]
  rw [← hs, Real.sqrt_sq ha]

/-- Bound from the scalar ww and pp equations. No cross-gain formula is a premise.
The wp equation is not needed for this conditional enclosure. -/
theorem cross_gain_enclosure_of_components {eta rho h a b c epsilon : ℝ}
    (heta : 0 < eta) (hr : 0 < rho) (hh : 0 < h)
    (hw : 0 = -2 * eta * b + h * a ^ 2)
    (hp : rho ^ 2 = 2 * rho * c + h * b ^ 2)
    (hc : 0 ≤ c) (he0 : 0 ≤ epsilon) (he1 : epsilon ≤ 1)
    (hsmall : c ≤ epsilon * rho / 2) :
    rho * Real.sqrt (1 - epsilon) / Real.sqrt h ≤ b ∧
      b ≤ rho / Real.sqrt h := by
  have hb := cross_nonneg_of_weight_equation heta hh.le hw
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have ht : 0 ≤ 1 - epsilon := sub_nonneg.mpr he1
  have hu : 0 ≤ Real.sqrt h * b := mul_nonneg hs.le hb
  have hl : 0 ≤ rho * Real.sqrt (1 - epsilon) :=
    mul_nonneg hr.le (Real.sqrt_nonneg _)
  have hu_sq : (Real.sqrt h * b) ^ 2 = h * b ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hh.le]
  have hl_sq : (rho * Real.sqrt (1 - epsilon)) ^ 2 = rho ^ 2 * (1 - epsilon) := by
    rw [mul_pow, Real.sq_sqrt ht]
  have hcp : 0 ≤ 2 * rho * c := mul_nonneg (by positivity) hc
  have hscaled := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2 * rho)
  have hupper_sq : (Real.sqrt h * b) * (Real.sqrt h * b) ≤ rho * rho := by
    nlinarith [hu_sq, hp]
  have hlower_sq : (rho * Real.sqrt (1 - epsilon)) *
      (rho * Real.sqrt (1 - epsilon)) ≤ (Real.sqrt h * b) * (Real.sqrt h * b) := by
    nlinarith [hu_sq, hl_sq, hp, hscaled]
  have hupper := nonneg_le_of_square_le hu hr.le hupper_sq
  have hlower := nonneg_le_of_square_le hl hu hlower_sq
  constructor
  · apply (div_le_iff₀ hs).mpr
    simpa only [mul_comm] using hlower
  · apply (le_div_iff₀ hs).mpr
    simpa only [mul_comm] using hupper

/-- Eq. 21 as a sharp interval under an explicit small-momentum-variance premise. -/
theorem cross_gain_enclosure {eta rho h a b c epsilon : ℝ}
    (heta : 0 < eta) (hr : 0 < rho) (hh : 0 < h)
    (heq : ReducedEquation eta rho h 0 a b c) (hc : 0 ≤ c)
    (he0 : 0 ≤ epsilon) (he1 : epsilon ≤ 1) (hsmall : c ≤ epsilon * rho / 2) :
    rho * Real.sqrt (1 - epsilon) / Real.sqrt h ≤ b ∧
      b ≤ rho / Real.sqrt h := by
  obtain ⟨hw, _, hp⟩ := (reducedEquation_iff eta rho h 0 a b c).mp heq
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hw
  exact cross_gain_enclosure_of_components heta hr hh hw hp hc he0 he1 hsmall

/-- A convenient relative-error form of the sharp enclosure. -/
theorem cross_gain_error {eta rho h a b c epsilon : ℝ}
    (heta : 0 < eta) (hr : 0 < rho) (hh : 0 < h)
    (heq : ReducedEquation eta rho h 0 a b c) (hc : 0 ≤ c)
    (he0 : 0 ≤ epsilon) (he1 : epsilon ≤ 1) (hsmall : c ≤ epsilon * rho / 2) :
    0 ≤ rho / Real.sqrt h - b ∧
      rho / Real.sqrt h - b ≤ epsilon * (rho / Real.sqrt h) := by
  obtain ⟨hl, hu⟩ := cross_gain_enclosure heta hr hh heq hc he0 he1 hsmall
  have ht : 0 ≤ 1 - epsilon := sub_nonneg.mpr he1
  have hroot : 1 - epsilon ≤ Real.sqrt (1 - epsilon) := by
    apply nonneg_le_of_square_le ht (Real.sqrt_nonneg _)
    nlinarith [Real.sq_sqrt ht, mul_nonneg he0 ht]
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hl' : (1 - epsilon) * (rho / Real.sqrt h) ≤ b := calc
    (1 - epsilon) * (rho / Real.sqrt h) = rho * (1 - epsilon) / Real.sqrt h := by ring
    _ ≤ rho * Real.sqrt (1 - epsilon) / Real.sqrt h :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hr.le) hs.le
    _ ≤ b := hl
  exact ⟨sub_nonneg.mpr hu, by nlinarith [hl']⟩

/-- Coefficient consequence, retaining the direct `a * score` contribution.
The coefficient being bounded is `eta * b / rho + a`. -/
theorem fixed_coefficient_error {eta rho h a b c epsilon : ℝ}
    (heta : 0 < eta) (hr : 0 < rho) (hh : 0 < h)
    (heq : ReducedEquation eta rho h 0 a b c) (hc : 0 ≤ c)
    (he0 : 0 ≤ epsilon) (he1 : epsilon ≤ 1) (hsmall : c ≤ epsilon * rho / 2) :
    0 ≤ (eta / Real.sqrt h + a) - (eta * b / rho + a) ∧
      (eta / Real.sqrt h + a) - (eta * b / rho + a) ≤
        epsilon * (eta / Real.sqrt h) := by
  obtain ⟨h0, h1⟩ := cross_gain_error heta hr hh heq hc he0 he1 hsmall
  have hs : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have he : (eta / Real.sqrt h + a) - (eta * b / rho + a) =
      (eta / rho) * (rho / Real.sqrt h - b) := by
    field_simp [hr.ne', hs] <;> ring
  rw [he]
  refine ⟨mul_nonneg (div_nonneg heta.le hr.le) h0, ?_⟩
  calc
    (eta / rho) * (rho / Real.sqrt h - b) ≤
        (eta / rho) * (epsilon * (rho / Real.sqrt h)) :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg heta.le hr.le)
    _ = epsilon * (eta / Real.sqrt h) := by
      field_simp [hr.ne', hs] <;> ring

/-- The existing modified-step theorem supplies the update at any momentum
fixed point. The decay parameter is separate from covariance entry `a`.
Nonzero decay here is only an affine-step extension of Eq. 18. -/
theorem modified_weight_at_momentum_fixed (decay eta : ℝ) {rho : ℝ}
    (hr : 0 < rho) (a b score w p : ℝ)
    (hfix : (modifiedStep decay eta rho a b score (w, p)).2 = p) :
    (modifiedStep decay eta rho a b score (w, p)).1 =
      (1 - decay) * w + (eta * b / rho + a) * score := by
  have hp := (modifiedStep_momentum_fixed_iff decay eta hr.ne' a b score w p).mp hfix
  rw [hp, modifiedStep_weight_at_fixed]

/-- Update error for any signed score. Its reference update still includes
the direct weight-variance times score term. This is not an AdamW trajectory theorem. -/
theorem modified_weight_error {eta rho h a b c epsilon : ℝ}
    (heta : 0 < eta) (hr : 0 < rho) (hh : 0 < h)
    (heq : ReducedEquation eta rho h 0 a b c) (hc : 0 ≤ c)
    (he0 : 0 ≤ epsilon) (he1 : epsilon ≤ 1) (hsmall : c ≤ epsilon * rho / 2)
    (decay score w p : ℝ)
    (hfix : (modifiedStep decay eta rho a b score (w, p)).2 = p) :
    |(modifiedStep decay eta rho a b score (w, p)).1 -
        ((1 - decay) * w + (eta / Real.sqrt h + a) * score)| ≤
      epsilon * (eta / Real.sqrt h) * |score| := by
  obtain ⟨h0, h1⟩ := fixed_coefficient_error heta hr hh heq hc he0 he1 hsmall
  rw [modified_weight_at_momentum_fixed decay eta hr a b score w p hfix]
  have hd : (1 - decay) * w + (eta * b / rho + a) * score -
      ((1 - decay) * w + (eta / Real.sqrt h + a) * score) =
      -((eta / Real.sqrt h + a) - (eta * b / rho + a)) * score := by ring
  rw [hd, abs_mul, abs_neg, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg score)

/-- Eliminating the cross and momentum equations preserves the weight-noise
term. This identity uses all three reduced equations. -/
theorem combined_coefficient_square {eta rho h etaW a b c : ℝ}
    (heq : ReducedEquation eta rho h etaW a b c) :
    h * (eta * b + rho * a) ^ 2 = rho ^ 2 * (eta ^ 2 + etaW ^ 2) := by
  obtain ⟨hw, hwp, hp⟩ := (reducedEquation_iff eta rho h etaW a b c).mp heq
  linear_combination -(eta ^ 2) * hp - (2 * eta * rho) * hwp - (rho ^ 2) * hw

/-- For the full zero-weight-noise reduced system the combined coefficient is
exact. This conclusion retains `a` and derives the positive branch; it neither
assumes the cross gain nor sets `a = 0`. No small-variance hypothesis is needed. -/
theorem combined_coefficient_eq {eta rho h a b c : ℝ}
    (heta : 0 < eta) (hr : 0 < rho) (hh : 0 < h) (ha : 0 ≤ a)
    (heq : ReducedEquation eta rho h 0 a b c) :
    eta * b / rho + a = eta / Real.sqrt h := by
  have hb := (positive_entries heta hr hh ha heq).2.1
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hx : 0 ≤ eta * b + rho * a :=
    add_nonneg (mul_nonneg heta.le hb.le) (mul_nonneg hr.le ha)
  have hu : 0 ≤ Real.sqrt h * (eta * b + rho * a) := mul_nonneg hs.le hx
  have hv : 0 ≤ eta * rho := mul_nonneg heta.le hr.le
  have hid := combined_coefficient_square heq
  have hsquare : (Real.sqrt h * (eta * b + rho * a)) ^ 2 = (eta * rho) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hh.le]
    nlinarith [hid]
  have hm : (Real.sqrt h * (eta * b + rho * a)) *
      (Real.sqrt h * (eta * b + rho * a)) = (eta * rho) * (eta * rho) := by
    nlinarith [hsquare]
  have hlin : Real.sqrt h * (eta * b + rho * a) = eta * rho :=
    le_antisymm (nonneg_le_of_square_le hu hv hm.le)
      (nonneg_le_of_square_le hv hu hm.symm.le)
  calc
    eta * b / rho + a = (eta * b + rho * a) / rho := by
      field_simp [hr.ne'] <;> ring
    _ = eta / Real.sqrt h := by
      apply (div_eq_div_iff hr.ne' hs.ne').mpr
      nlinarith [hlin]

/-- Exact fixed-point weight algebra inside the zero-noise reduced model.
For Eq. 18 set `decay = 0`. This is not a finite-time adaptive optimizer result. -/
theorem modified_weight_eq_full_reduced {eta rho h a b c : ℝ}
    (heta : 0 < eta) (hr : 0 < rho) (hh : 0 < h) (ha : 0 ≤ a)
    (heq : ReducedEquation eta rho h 0 a b c) (decay score w p : ℝ)
    (hfix : (modifiedStep decay eta rho a b score (w, p)).2 = p) :
    (modifiedStep decay eta rho a b score (w, p)).1 =
      (1 - decay) * w + eta / Real.sqrt h * score := by
  rw [modified_weight_at_momentum_fixed decay eta hr a b score w p hfix,
    combined_coefficient_eq heta hr hh ha heq]

/-- Leading-order ww and pp algebra only. No assertion sets `c = 0` in wp. -/
def LeadingOrderEquations (eta rho h a b : ℝ) : Prop :=
  0 = -2 * eta * b + h * a ^ 2 ∧ rho ^ 2 = h * b ^ 2

/-- The leading cross gain follows from the truncated equations and the ww
sign condition; it is not supplied as a correspondence premise. -/
theorem leading_cross_gain {eta rho h a b : ℝ}
    (heta : 0 < eta) (hr : 0 < rho) (hh : 0 < h)
    (heq : LeadingOrderEquations eta rho h a b) : b = rho / Real.sqrt h := by
  have hp : rho ^ 2 = 2 * rho * 0 + h * b ^ 2 := by simpa using heq.2
  have hb := cross_gain_enclosure_of_components (c := 0) (epsilon := 0)
    heta hr hh heq.1 hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb' : rho / Real.sqrt h ≤ b ∧ b ≤ rho / Real.sqrt h := by simpa using hb
  exact le_antisymm hb'.2 hb'.1

/-- Setting pp variance to zero in all equations is inconsistent even without
the determinant condition, provided the weight variance is nonnegative. -/
theorem zero_momentum_variance_impossible {eta rho h a b : ℝ}
    (heta : 0 < eta) (hr : 0 < rho) (hh : 0 < h) (ha : 0 ≤ a) :
    ¬ ReducedEquation eta rho h 0 a b 0 := by
  intro heq
  exact (lt_irrefl (0 : ℝ)) (positive_entries heta hr hh ha heq).2.2

/-- Likewise, a zero ww entry is not a solution on the stated domain. -/
theorem zero_weight_variance_impossible {eta rho h b c : ℝ}
    (heta : 0 < eta) (hr : 0 < rho) (hh : 0 < h) :
    ¬ ReducedEquation eta rho h 0 0 b c := by
  intro heq
  exact (lt_irrefl (0 : ℝ)) (positive_entries heta hr hh (le_refl 0) heq).1

/-- The negative square-root branch cannot satisfy ww with zero weight noise. -/
theorem negative_branch_impossible {eta rho h : ℝ}
    (heta : 0 < eta) (hr : 0 < rho) (hh : 0 < h) (a c : ℝ) :
    ¬ ReducedEquation eta rho h 0 a (-(rho / Real.sqrt h)) c := by
  intro heq
  have hw := ((reducedEquation_iff eta rho h 0 a (-(rho / Real.sqrt h)) c).mp heq).1
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hw
  have hb := cross_nonneg_of_weight_equation heta hh.le hw
  have hp : 0 < rho / Real.sqrt h := div_pos hr (Real.sqrt_pos.mpr hh)
  linarith

end AdamW.BayesianReducedCovariance
