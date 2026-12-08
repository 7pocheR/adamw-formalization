import AdamW.Evidence

/-!
# Descriptive statistics of supplied run values

These functions describe supplied finite lists. They do not establish execution
provenance, independent sampling, confidence coverage, or population properties.
-/

namespace AdamW.Execution

/-- Arithmetic mean of per-seed values; none for an empty list. A descriptive
statistic of the listed values. -/
def seedMean (values : List ℚ) : Option ℚ :=
  if values = [] then none else some (values.sum / values.length)

/-- Smallest and largest per-seed value; none for an empty list. A descriptive
statistic: it carries no coverage or confidence property. -/
def seedRange : List ℚ → Option (ℚ × ℚ)
  | [] => none
  | v :: vs => some (vs.foldl min v, vs.foldl max v)

/-- The mean does not depend on the order in which the seeds are listed. -/
theorem seedMean_perm {values values' : List ℚ} (h : values.Perm values') :
    seedMean values = seedMean values' := by
  unfold seedMean
  by_cases he : values = []
  · subst he
    rw [← List.Perm.nil_eq h]
  · have he' : values' ≠ [] := fun h' => he (List.Perm.eq_nil (h' ▸ h))
    simp [he, he', h.length_eq, h.sum_eq]

end AdamW.Execution
