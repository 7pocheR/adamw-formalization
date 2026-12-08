import AdamW.ScheduleProperties

/-!
Exact-real dataset-size consequences of the existing normalized-decay formula.
The same batch size, epoch budget, and normalized coefficient are used on both
datasets. The multiplier is a positive real ratio of training-point counts;
these results do not model batch-count rounding or measured performance.
The formula is in the pinned paper TeX at line 875. Line 989 describes an epoch
as 24 times longer; interpreting that as a training-point-count ratio is a separate
modeling assumption at common settings, not a verified historical dataset fact.
Line 991's "roughly 5 times" motivates the exact square-root factor below, not
an empirical performance conclusion.
-/

noncomputable section

namespace AdamW.NormalizationDatasetScale

/-- At a common positive batch size and epoch budget, multiplying the positive
training count by `m` has the same arithmetic effect as multiplying the epoch
budget by `m`. The existing epoch-scaling theorem supplies the result. -/
theorem dataset_scale (lam b B T m : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hT : 0 < T) (hm : 0 < m) :
    normalizedDecay lam b (B * m) T =
      normalizedDecay lam b B T / Real.sqrt m := by
  calc
    normalizedDecay lam b (B * m) T = normalizedDecay lam b B (T * m) := by
      unfold normalizedDecay
      rw [show (B * m) * T = B * (T * m) by ring]
    _ = normalizedDecay lam b B T / Real.sqrt m :=
      ScheduleProperties.normalizedDecay_scale lam b B T m hb hB hT hm

/-- The source raw coefficient divided by the newly prescribed raw coefficient
is exactly `sqrt m` when the common normalized coefficient is nonzero. This
identity does not assume the coefficient is positive. -/
theorem source_over_scaled (lam b B T m : ℝ)
    (hlam : lam ≠ 0) (hb : 0 < b) (hB : 0 < B)
    (hT : 0 < T) (hm : 0 < m) :
    normalizedDecay lam b B T / normalizedDecay lam b (B * m) T =
      Real.sqrt m := by
  have hsource : normalizedDecay lam b B T ≠ 0 :=
    ScheduleProperties.normalizedDecay_ne_zero lam b B T hlam hb hB hT
  have hroot : Real.sqrt m ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hm)
  rw [dataset_scale lam b B T m hb hB hT hm]
  field_simp [hsource, hroot]

/-- Positivity is needed to say that retaining the source raw coefficient
gives a larger coefficient on a dataset enlarged by a factor greater than one. -/
theorem scaled_lt_source (lam b B T m : ℝ)
    (hlam : 0 < lam) (hb : 0 < b) (hB : 0 < B)
    (hT : 0 < T) (hm : 1 < m) :
    normalizedDecay lam b (B * m) T < normalizedDecay lam b B T := by
  have hmpos : 0 < m := lt_trans (by norm_num) hm
  have hroot : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
  have hroot_one : 1 < Real.sqrt m := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hm
    simpa using h
  have hsource : 0 < normalizedDecay lam b B T :=
    ScheduleProperties.normalizedDecay_pos lam b B T hlam hb hB hT
  have hmult : normalizedDecay lam b B T <
      normalizedDecay lam b B T * Real.sqrt m := by
    simpa using (mul_lt_mul_of_pos_left hroot_one hsource)
  rw [dataset_scale lam b B T m hb hB hT hmpos]
  exact (div_lt_iff₀ hroot).mpr hmult

/-- Consequence of an assumed 24-fold training-point-count ratio at common
settings. This does not derive that ratio from the paper's epoch-length wording. -/
theorem dataset_scale_24 (lam b B T : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hT : 0 < T) :
    normalizedDecay lam b (B * 24) T =
      normalizedDecay lam b B T / Real.sqrt 24 :=
  dataset_scale lam b B T 24 hb hB hT (by norm_num)

/-- The exact source-to-new raw-coefficient ratio for a 24-fold dataset-size
change, provided the normalized coefficient is nonzero. -/
theorem source_over_scaled_24 (lam b B T : ℝ)
    (hlam : lam ≠ 0) (hb : 0 < b) (hB : 0 < B) (hT : 0 < T) :
    normalizedDecay lam b B T / normalizedDecay lam b (B * 24) T =
      Real.sqrt 24 :=
  source_over_scaled lam b B T 24 hlam hb hB hT (by norm_num)

/-- A rational enclosure of the exact factor. It supports the description
"roughly five" without identifying the factor with five. -/
theorem sqrt_24_bounds :
    (4898 / 1000 : ℝ) < Real.sqrt 24 ∧
      Real.sqrt 24 < (4899 / 1000 : ℝ) := by
  have hsq : (Real.sqrt (24 : ℝ)) ^ 2 = 24 :=
    Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt (24 : ℝ) := Real.sqrt_nonneg _
  constructor <;> nlinarith

end AdamW.NormalizationDatasetScale
