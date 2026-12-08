import AdamW.ReportedCifarAnytime

/-!
# CIFAR-10 same-budget gap reduction with shared ordinate calibration

This module adds geometric premises to the existing `At1500` record, without
changing its interval-only meaning or its `gapReduction` definition. The three
row boxes come from `figure4-cifar-anytime-20261025.json`. Coordinates are those
of the decoded image: row increases downward. Thus a positive ordinate scale
has the form `intercept - scale * row`.

Centre identification, common abscissa, calibration and association with the
displayed errors are premises. No historical execution or source authentication
is established. The resulting fraction has no qualitative interpretation.
-/

namespace AdamW.ReportedCifarGeometry

open ReportedCifarAnytime

/-- Additional geometry for the very same displayed errors and budget in `a`.
The existing `Series` indices retain their existing `source` associations.
All five centres share the abscissa and calibration; only the three rows used
by `gapReduction` need the additional recorded centre bounds.

`error_eq` binds the calibration to `a.error`, rather than assuming a ratio.
`common_abscissa` and `budget_eq` retain the common-budget interpretation;
overlap of separately calibrated budget intervals is not substituted for it.
No numerical axis intercept or scale is asserted by this structure. -/
structure Geometry (a : At1500) where
  centre : Series → ℚ × ℚ
  column : ℚ
  column_bounds : 672 ≤ column ∧ column ≤ 677
  common_abscissa : ∀ s, (centre s).1 = column
  budgetIntercept : ℚ
  budgetScale : ℚ
  budgetScale_pos : 0 < budgetScale
  budget_eq : a.budget = budgetIntercept + budgetScale * column
  intercept : ℚ
  scale : ℚ
  scale_pos : 0 < scale
  error_eq : ∀ s, a.error s = intercept - scale * (centre s).2
  adam_rows : 423 ≤ (centre .adam).2 ∧ (centre .adam).2 ≤ 428
  adamwr_rows : 477 ≤ (centre .adamwr).2 ∧ (centre .adamwr).2 ≤ 484
  sgdwr_rows : 507 ≤ (centre .sgdwr).2 ∧ (centre .sgdwr).2 ≤ 514

variable {a : At1500}

/-- Each centre is associated with the single calibrated budget in `a`. -/
theorem same_budget (g : Geometry a) (s : Series) :
    g.budgetIntercept + g.budgetScale * (g.centre s).1 = a.budget := by
  rw [g.common_abscissa s]
  exact g.budget_eq.symm

theorem row_denominator_pos (g : Geometry a) :
    0 < (g.centre .sgdwr).2 - (g.centre .adam).2 := by
  linarith [g.adam_rows.2, g.sgdwr_rows.1]

theorem numerator_eq (g : Geometry a) :
    a.error .adam - a.error .adamwr =
      g.scale * ((g.centre .adamwr).2 - (g.centre .adam).2) := by
  rw [g.error_eq .adam, g.error_eq .adamwr]
  ring

theorem denominator_eq (g : Geometry a) :
    a.error .adam - a.error .sgdwr =
      g.scale * ((g.centre .sgdwr).2 - (g.centre .adam).2) := by
  rw [g.error_eq .adam, g.error_eq .sgdwr]
  ring

/-- Positivity follows from row separation and the positive shared scale. -/
theorem denominator_pos (g : Geometry a) :
    0 < a.error .adam - a.error .sgdwr := by
  rw [denominator_eq g]
  exact mul_pos g.scale_pos (row_denominator_pos g)

/-- The shared intercept disappears on subtraction; the shared scale cancels.
This is a consequence of the error equalities, not a geometric reading premise. -/
theorem calibration_cancels (g : Geometry a) :
    gapReduction a =
      ((g.centre .adamwr).2 - (g.centre .adam).2) /
        ((g.centre .sgdwr).2 - (g.centre .adam).2) := by
  unfold gapReduction
  rw [numerator_eq g, denominator_eq g]
  field_simp [ne_of_gt g.scale_pos, ne_of_gt (row_denominator_pos g)] <;> ring

/-- The two linear inequalities that determine the sharp row-ratio bounds. -/
theorem endpoint_linear_bounds (g : Geometry a) :
    0 ≤ 86 * (g.centre .adamwr).2 - 37 * (g.centre .adam).2 -
        49 * (g.centre .sgdwr).2 ∧
      84 * (g.centre .adamwr).2 - 23 * (g.centre .adam).2 -
        61 * (g.centre .sgdwr).2 ≤ 0 := by
  constructor
  · linarith [g.adam_rows.2, g.adamwr_rows.1, g.sgdwr_rows.2]
  · linarith [g.adam_rows.1, g.adamwr_rows.2, g.sgdwr_rows.1]

/-- Same existing gap fraction, with the additional recorded row information.
Its denominator and both interval bounds are derived. -/
theorem gapReduction_bounds (g : Geometry a) :
    0 < a.error .adam - a.error .sgdwr ∧
      49 / 86 ≤ gapReduction a ∧ gapReduction a ≤ 61 / 84 := by
  refine ⟨denominator_pos g, ?_, ?_⟩
  · rw [calibration_cancels g]
    apply (le_div_iff₀ (row_denominator_pos g)).mpr
    linarith [(endpoint_linear_bounds g).1]
  · rw [calibration_cancels g]
    apply (div_le_iff₀ (row_denominator_pos g)).mpr
    linarith [(endpoint_linear_bounds g).2]

/-- Only a numerical comparison with one half, not qualitative comparability. -/
theorem gapReduction_more_than_half (g : Geometry a) :
    1 / 2 < gapReduction a := by
  have h := (gapReduction_bounds g).2.1
  linarith

/-- The common-budget association is retained alongside the numerical result. -/
theorem same_budget_gapReduction (g : Geometry a) :
    (∀ s, g.budgetIntercept + g.budgetScale * (g.centre s).1 = a.budget) ∧
      0 < a.error .adam - a.error .sgdwr ∧
      49 / 86 ≤ gapReduction a ∧ gapReduction a ≤ 61 / 84 :=
  ⟨same_budget g, gapReduction_bounds g⟩

end AdamW.ReportedCifarGeometry
