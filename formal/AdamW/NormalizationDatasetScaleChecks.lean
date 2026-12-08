import AdamW.NormalizationDatasetScale

/-! Focused exact-real checks; no observation or execution is inferred. -/

namespace AdamW.NormalizationDatasetScaleChecks

open AdamW.NormalizationDatasetScale

/-- For a positive normalized coefficient and common positive settings, the
source raw coefficient exceeds the newly prescribed one under the adopted
24-fold training-count ratio. -/
theorem source_larger_24 (lam b B T : ℝ)
    (hlam : 0 < lam) (hb : 0 < b) (hB : 0 < B) (hT : 0 < T) :
    normalizedDecay lam b (B * 24) T < normalizedDecay lam b B T :=
  scaled_lt_source lam b B T 24 hlam hb hB hT (by norm_num)

/-- A zero normalized coefficient gives zero raw decay on both datasets. -/
theorem zero_on_both_24 (b B T : ℝ)
    (_hb : 0 < b) (_hB : 0 < B) (_hT : 0 < T) :
    normalizedDecay 0 b B T = 0 ∧
      normalizedDecay 0 b (B * 24) T = 0 := by
  simp [normalizedDecay]

/-- The exact ratio formula needs its nonzero-coefficient hypothesis: at zero,
Lean's zero-over-zero expression is zero, whereas `sqrt 24` is positive. -/
theorem zero_ratio_is_not_sqrt_24 (b B T : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hT : 0 < T) :
    normalizedDecay 0 b B T / normalizedDecay 0 b (B * 24) T ≠
      Real.sqrt 24 := by
  have hzero := zero_on_both_24 b B T hb hB hT
  rw [hzero.1, hzero.2]
  simpa using (ne_of_lt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 24)))

/-- The paper's approximation is not an exact equality. -/
theorem sqrt_24_ne_five : Real.sqrt (24 : ℝ) ≠ 5 := by
  exact ne_of_lt (lt_trans sqrt_24_bounds.2 (by norm_num))

end AdamW.NormalizationDatasetScaleChecks
