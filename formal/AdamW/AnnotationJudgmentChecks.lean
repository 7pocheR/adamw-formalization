import AdamW.AnnotationJudgment

/-!
Arithmetic boundary checks for the judgment criteria. These are assignments of
rational interval values, not reconstructed runs or new reported observations.
-/

namespace AdamW.AnnotationJudgment.Checks

theorem adam_interval_is_positive {benefit : ℚ} (h : 1 / 16 ≤ benefit) :
    0 < benefit := by
  linarith

/-- A threshold below the upper endpoint cannot exclude effectiveness from the
Adam benefit interval alone under the strict numerical definition. -/
theorem below_half_allows_strict_benefit {threshold : ℚ} (h : threshold < 1 / 2) :
    ∃ benefit : ℚ, 1 / 16 ≤ benefit ∧ benefit ≤ 1 / 2 ∧ threshold < benefit := by
  exact ⟨1 / 2, by norm_num, le_rfl, h⟩

theorem relative_interval_upper_endpoint :
    ((1 / 2 : ℚ) / (29 / 16)) = 8 / 29 := by
  norm_num

end AdamW.AnnotationJudgment.Checks

#print axioms AdamW.AnnotationJudgment.not_judgment_of_upper_bound
#print axioms AdamW.AnnotationJudgment.judgment_of_lower_bound
#print axioms AdamW.AnnotationJudgment.judgment_of_nonstrict_lower_bound
#print axioms AdamW.AnnotationJudgment.judgment_of_tolerance
#print axioms AdamW.AnnotationJudgment.judgment_of_two_sided_tolerance
#print axioms AdamW.AnnotationJudgment.adam_l2_benefit_bounds
#print axioms AdamW.AnnotationJudgment.adam_l2_benefit_bounds_of_quantities
#print axioms AdamW.AnnotationJudgment.adam_not_effective_of_threshold
#print axioms AdamW.AnnotationJudgment.sgd_adam_l2_benefit_bounds_of_quantities
#print axioms AdamW.AnnotationJudgment.adam_sgd_l2_benefit_ratio_upper
#print axioms AdamW.AnnotationJudgment.adam_not_effective_of_relative_threshold
#print axioms AdamW.AnnotationJudgment.Checks.adam_interval_is_positive
#print axioms AdamW.AnnotationJudgment.Checks.below_half_allows_strict_benefit
#print axioms AdamW.AnnotationJudgment.Checks.relative_interval_upper_endpoint
