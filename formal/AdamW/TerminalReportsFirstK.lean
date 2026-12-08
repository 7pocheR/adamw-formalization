import AdamW.TerminalReports

/-! # Uniqueness of the first-k set

For a supplied surface and metric, the cells among the first `k` of a
score-monotone ordering are the same for every such ordering exactly when the
possible and the guaranteed first-k sets (`topPossible`, `topGuaranteed`) are
equal. -/

namespace AdamW.TerminalReports

open ExperimentComparisons ExperimentDesign EmpiricalConfigurationRanks EmpiricalConfigurationOrder

variable {n classes rates decays : ℕ} {s : EvaluationSet n classes}
  {grid : ParameterGrid rates decays}

/-- The first `k` cells are the same under every score-monotone ordering if and
only if the possible and the guaranteed first-k sets are equal. -/
theorem firstK_same_iff (surface : Surface s grid) (metric : ClassificationMetric) (k : ℕ) :
    (∀ (first second : Ordering (surfaceScores surface metric)) (cell : Cell rates decays),
        position first cell ≤ k ↔ position second cell ≤ k) ↔
      topPossible surface metric k = topGuaranteed surface metric k := by
  constructor
  · intro same
    ext cell
    rw [mem_topPossible_iff, mem_topGuaranteed_iff]
    constructor
    · rintro ⟨first, hfirst⟩ second
      exact (same first second cell).1 hfirst
    · intro hall
      obtain ⟨order⟩ := ordering_nonempty (surfaceScores surface metric)
      exact ⟨order, hall order⟩
  · intro equal first second cell
    have forward : ∀ a b : Ordering (surfaceScores surface metric),
        position a cell ≤ k → position b cell ≤ k := by
      intro a b ha
      have hpossible : cell ∈ topPossible surface metric k :=
        (mem_topPossible_iff surface metric k cell).2 ⟨a, ha⟩
      rw [equal] at hpossible
      exact (mem_topGuaranteed_iff surface metric k cell).1 hpossible b
    exact ⟨forward first second, forward second first⟩

end AdamW.TerminalReports
