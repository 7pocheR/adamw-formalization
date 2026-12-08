import AdamW.ReportedPaired

/-!
Synthetic checks of the conditional projection boundary. These readings are
constructed from the existing `MatchedLoss.Examples` fixture. They are not
readings from a paper, and the index maps assert no historical association.
-/

namespace AdamW.ReportedPaired.ProjectionChecks

open AdamW.Execution

private def fractionMetadata : QuantityMetadata where
  lossSemantics := none
  lossMetric := none
  lossUnit := none
  errorMetric := .top1
  errorUnit := .fraction
  aggregation := none
  selection := none

private def percentMetadata : QuantityMetadata :=
  { fractionMetadata with errorUnit := .percent }

private def point (q : ℚ) : Reading :=
  .figure q q le_rfl "Synthetic exact value, not a paper reading"

/-- The one reported index is mapped to the existing baseline fixture's first
observation. The loss description remains unspecified. -/
def fractionBaseline : Series where
  metadata := fractionMetadata
  readings := [{ loss := point 1, error := point (3 / 4), source := none }]

def fractionCandidate : Series where
  metadata := fractionMetadata
  readings := [{ loss := point (5 / 4), error := point (1 / 2), source := none }]

/-- These synthetic decimal readings exercise the unit scale; they do not
assert that a source figure printed either number. -/
def percentBaseline : Series where
  metadata := percentMetadata
  readings := [{ loss := point 1, error := .printed 75 0 .nearest, source := none }]

def percentCandidate : Series where
  metadata := percentMetadata
  readings := [{ loss := point (5 / 4), error := .printed 50 0 .nearest, source := none }]

private def fractionB0 : Index fractionBaseline := ⟨0, by decide⟩
private def fractionC0 : Index fractionCandidate := ⟨0, by decide⟩
private def percentB0 : Index percentBaseline := ⟨0, by decide⟩
private def percentC0 : Index percentCandidate := ⟨0, by decide⟩

private def fractionPair : PairIndex fractionBaseline fractionCandidate :=
  (fractionB0, fractionC0)
private def percentPair : PairIndex percentBaseline percentCandidate :=
  (percentB0, percentC0)

def fractionBaselineProjection :
    SideProjection fractionBaseline MatchedLoss.Examples.baseline .top1 .fraction where
  sourceIndex := fun _ => (0, 0, 0)
  metricMatches := rfl
  unitMatches := rfl
  readingsAdmit := by
    intro i
    fin_cases i
    decide +kernel

def fractionCandidateProjection :
    SideProjection fractionCandidate MatchedLoss.Examples.candidate .top1 .fraction where
  sourceIndex := fun _ => (0, 0, 0)
  metricMatches := rfl
  unitMatches := rfl
  readingsAdmit := by
    intro i
    fin_cases i
    decide +kernel

def percentBaselineProjection :
    SideProjection percentBaseline MatchedLoss.Examples.baseline .top1 .percent where
  sourceIndex := fun _ => (0, 0, 0)
  metricMatches := rfl
  unitMatches := rfl
  readingsAdmit := by
    intro i
    fin_cases i
    decide +kernel

def percentCandidateProjection :
    SideProjection percentCandidate MatchedLoss.Examples.candidate .top1 .percent where
  sourceIndex := fun _ => (0, 0, 0)
  metricMatches := rfl
  unitMatches := rfl
  readingsAdmit := by
    intro i
    fin_cases i
    decide +kernel

private theorem selected_source_pair :
    ((0, 0, 0), (0, 0, 0)) ∈
      MatchedLoss.matchedPairs MatchedLoss.Examples.baseline
        MatchedLoss.Examples.candidate (1 / 4) := by
  rw [MatchedLoss.Examples.all_four_ties_retained]
  simp

/-- The same selected source pair is eligible and actually matched in either
shared unit. This is a conditional fixture, not empirical identification. -/
theorem fraction_projected_pair_matched :
    fractionPair ∈ (queryOfProjections fractionBaselineProjection
      fractionCandidateProjection).actual fractionBaselineProjection.exact
      fractionCandidateProjection.exact (1 / 4) := by
  have hEligible := (MatchedLoss.mem_matchedPairs_iff
    MatchedLoss.Examples.baseline MatchedLoss.Examples.candidate
    (1 / 4) ((0, 0, 0), (0, 0, 0))).mp selected_source_pair
  exact (projected_actual_iff_matchedPairs fractionBaselineProjection
    fractionCandidateProjection (1 / 4) fractionPair
    hEligible.1 hEligible.2.1).2 selected_source_pair

theorem percent_projected_pair_matched :
    percentPair ∈ (queryOfProjections percentBaselineProjection
      percentCandidateProjection).actual percentBaselineProjection.exact
      percentCandidateProjection.exact (1 / 4) := by
  have hEligible := (MatchedLoss.mem_matchedPairs_iff
    MatchedLoss.Examples.baseline MatchedLoss.Examples.candidate
    (1 / 4) ((0, 0, 0), (0, 0, 0))).mp selected_source_pair
  exact (projected_actual_iff_matchedPairs percentBaselineProjection
    percentCandidateProjection (1 / 4) percentPair
    hEligible.1 hEligible.2.1).2 selected_source_pair

/-- The two exact projected differences use the same pair report; the percent
difference is one hundred times the fraction difference. -/
theorem fraction_projected_error_difference :
    fractionCandidateProjection.exact.error fractionC0 -
      fractionBaselineProjection.exact.error fractionB0 = -(1 / 4 : ℚ) := by
  calc
    _ = ReportedUnit.fraction.scale *
        (MatchedLoss.pairReport MatchedLoss.Examples.baseline
          MatchedLoss.Examples.candidate .top1
          (fractionBaselineProjection.sourceIndex fractionB0,
            fractionCandidateProjection.sourceIndex fractionC0)).testDifference :=
      projected_error_difference_eq_pairReport fractionBaselineProjection
        fractionCandidateProjection fractionPair
    _ = -(1 / 4 : ℚ) := by
      change (1 : ℚ) *
        (MatchedLoss.pairReport MatchedLoss.Examples.baseline
          MatchedLoss.Examples.candidate .top1
          ((0, 0, 0), (0, 0, 0))).testDifference = -(1 / 4 : ℚ)
      rw [MatchedLoss.Examples.both_test_gap_signs.1]
      norm_num

theorem percent_projected_error_difference :
    percentCandidateProjection.exact.error percentC0 -
      percentBaselineProjection.exact.error percentB0 = -(25 : ℚ) := by
  calc
    _ = ReportedUnit.percent.scale *
        (MatchedLoss.pairReport MatchedLoss.Examples.baseline
          MatchedLoss.Examples.candidate .top1
          (percentBaselineProjection.sourceIndex percentB0,
            percentCandidateProjection.sourceIndex percentC0)).testDifference :=
      projected_error_difference_eq_pairReport percentBaselineProjection
        percentCandidateProjection percentPair
    _ = -(25 : ℚ) := by
      change (100 : ℚ) *
        (MatchedLoss.pairReport MatchedLoss.Examples.baseline
          MatchedLoss.Examples.candidate .top1
          ((0, 0, 0), (0, 0, 0))).testDifference = -(25 : ℚ)
      rw [MatchedLoss.Examples.both_test_gap_signs.1]
      norm_num

/-- The unscaled fraction is not admitted by the synthetic percent reading;
the correctly scaled projection is admitted. -/
private theorem baseline_fraction_error_value :
    (comparisonSideValues MatchedLoss.Examples.baseline .top1 .fraction
      (0, 0, 0)).2 = 3 / 4 := by
  calc
    _ = ReportedUnit.fraction.scale *
        (MatchedLoss.pairReport MatchedLoss.Examples.baseline
          MatchedLoss.Examples.candidate .top1
          ((0, 0, 0), (0, 0, 0))).baselineTest.rate :=
      (comparisonSideValues_preserve_pair MatchedLoss.Examples.baseline
        MatchedLoss.Examples.candidate .top1 .fraction
        ((0, 0, 0), (0, 0, 0))).2.1
    _ = 3 / 4 := by
      rw [MatchedLoss.Examples.independent_minima_not_paired.2.2.1]
      norm_num [ReportedUnit.scale]

theorem percent_reading_rejects_unscaled_fraction :
    ¬ (percentBaseline.reading percentB0).error.Admits
      (comparisonSideValues MatchedLoss.Examples.baseline .top1 .fraction
        (0, 0, 0)).2 := by
  rw [baseline_fraction_error_value]
  norm_num [percentBaseline, percentB0, Series.reading, Reading.Admits,
    Reading.lower, Reading.upper, PrintedRounding.halfWidth]

theorem percent_reading_admits_scaled_value :
    (percentBaseline.reading percentB0).error.Admits
      (comparisonSideValues MatchedLoss.Examples.baseline .top1 .percent
        (0, 0, 0)).2 :=
  (percentBaselineProjection.readingsAdmit percentB0).2

/-- The identical stored observation is still available when its configuration
is excluded; `actual` alone does not impose `MatchedLoss` eligibility. -/
def ineligibleBaselineProjection :
    SideProjection fractionBaseline MatchedLoss.Examples.emptyConfigurations
      .top1 .fraction where
  sourceIndex := fun _ => (0, 0, 0)
  metricMatches := rfl
  unitMatches := rfl
  readingsAdmit := by
    intro i
    fin_cases i
    decide +kernel

theorem ineligible_source_actual_but_not_matched :
    fractionPair ∈ (queryOfProjections ineligibleBaselineProjection
      fractionCandidateProjection).actual ineligibleBaselineProjection.exact
      fractionCandidateProjection.exact (1 / 4) ∧
    ineligibleBaselineProjection.sourceIndex fractionB0 ∉
      MatchedLoss.eligibleIndices MatchedLoss.Examples.emptyConfigurations ∧
    (ineligibleBaselineProjection.sourceIndex fractionB0,
      fractionCandidateProjection.sourceIndex fractionC0) ∉
        MatchedLoss.matchedPairs MatchedLoss.Examples.emptyConfigurations
          MatchedLoss.Examples.candidate (1 / 4) := by
  have hEligible : MatchedLoss.eligibleIndices
      MatchedLoss.Examples.emptyConfigurations = ∅ :=
    MatchedLoss.eligibleIndices_empty_configurations _ rfl
  refine ⟨?_, ?_, ?_⟩
  · have h := fraction_projected_pair_matched
    change fractionPair ∈ actualMatched fractionBaseline fractionCandidate
      fractionBaselineProjection.exact fractionCandidateProjection.exact
      (1 / 4) at h
    change fractionPair ∈ actualMatched fractionBaseline fractionCandidate
      ineligibleBaselineProjection.exact fractionCandidateProjection.exact
      (1 / 4)
    rw [mem_actualMatched_iff] at h ⊢
    exact h
  · simp [hEligible]
  · intro hp
    have hb := ((MatchedLoss.mem_matchedPairs_iff
      MatchedLoss.Examples.emptyConfigurations MatchedLoss.Examples.candidate
      (1 / 4) (ineligibleBaselineProjection.sourceIndex fractionB0,
        fractionCandidateProjection.sourceIndex fractionC0)).mp hp).1
    rw [hEligible] at hb
    simp at hb

/-- At zero tolerance, the existing sides have disjoint loss values. A
universal favorable-error statement is true only vacuously. -/
theorem zero_tolerance_favorable_vacuous :
    MatchedLoss.matchedPairs MatchedLoss.Examples.baseline
      MatchedLoss.Examples.candidate 0 = ∅ ∧
    (∀ p ∈ MatchedLoss.matchedPairs MatchedLoss.Examples.baseline
      MatchedLoss.Examples.candidate 0,
      (MatchedLoss.pairReport MatchedLoss.Examples.baseline
        MatchedLoss.Examples.candidate .top1 p).testDifference < 0) := by
  have hEmpty := MatchedLoss.Examples.tolerance_changes_only_query.1
  refine ⟨hEmpty, ?_⟩
  intro p hp
  simp [hEmpty] at hp

/-- An empty eligibility set gives the same vacuity even at a large tolerance. -/
theorem empty_eligibility_favorable_vacuous :
    MatchedLoss.matchedPairs MatchedLoss.Examples.emptyConfigurations
      MatchedLoss.Examples.candidate 10 = ∅ ∧
    (∀ p ∈ MatchedLoss.matchedPairs MatchedLoss.Examples.emptyConfigurations
      MatchedLoss.Examples.candidate 10,
      (MatchedLoss.pairReport MatchedLoss.Examples.emptyConfigurations
        MatchedLoss.Examples.candidate .top1 p).testDifference < 0) := by
  have hEmpty := MatchedLoss.Examples.empty_eligibility_has_no_pairs.1
  refine ⟨hEmpty, ?_⟩
  intro p hp
  simp [hEmpty] at hp

/-- A favorable comparison requires a witnessed member; it is not inferred
from a universal statement over an empty set. -/
theorem nonempty_favorable_comparison :
    ∃ p ∈ MatchedLoss.matchedPairs MatchedLoss.Examples.baseline
      MatchedLoss.Examples.candidate (1 / 4),
      (MatchedLoss.pairReport MatchedLoss.Examples.baseline
        MatchedLoss.Examples.candidate .top1 p).testDifference < 0 := by
  refine ⟨((0, 0, 0), (0, 0, 0)), ?_, ?_⟩
  · exact selected_source_pair
  · rw [MatchedLoss.Examples.both_test_gap_signs.1]
    norm_num

end AdamW.ReportedPaired.ProjectionChecks
