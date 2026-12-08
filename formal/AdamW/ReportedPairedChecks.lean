import AdamW.ReportedPaired

/-! Small synthetic checks of indexed pairing and interval arithmetic. These
numbers are not transcriptions of either paper panel. -/

namespace AdamW.ReportedPairedChecks

open AdamW.ReportedPaired AdamW.Execution

private def metadata : QuantityMetadata where
  lossSemantics := none
  lossMetric := none
  lossUnit := none
  errorMetric := .top1
  errorUnit := .percent
  aggregation := none
  selection := none

private def point (q : ℚ) : Reading := .figure q q (le_refl q) "synthetic"
private def interval (lo hi : ℚ) (h : lo ≤ hi) : Reading :=
  .figure lo hi h "synthetic"

private def row (loss error : Reading) : PairReading :=
  ⟨loss, error, none⟩

private def duplicates : Series :=
  ⟨metadata, [row (point 1) (point 5), row (point 1) (point 5)]⟩
private def singleton : Series := ⟨metadata, [row (point 1) (point 4)]⟩
private def duplicateQuery : ComparisonQuery := ⟨duplicates, singleton, rfl, rfl⟩
private def duplicate0 : PairIndex duplicates singleton :=
  (⟨0, by decide⟩, ⟨0, by decide⟩)
private def duplicate1 : PairIndex duplicates singleton :=
  (⟨1, by decide⟩, ⟨0, by decide⟩)

/-- Equal numerical pairs retain two distinct reading indices. -/
theorem duplicate_indices_retained :
    duplicate0 ∈ duplicateQuery.possible 0 ∧
    duplicate1 ∈ duplicateQuery.possible 0 ∧ duplicate0 ≠ duplicate1 := by
  change duplicate0 ∈ possiblyMatched duplicates singleton 0 ∧
    duplicate1 ∈ possiblyMatched duplicates singleton 0 ∧ duplicate0 ≠ duplicate1
  simp only [mem_possiblyMatched_iff]
  norm_num [pairMinLoss, minAbsDifference, duplicates, singleton, duplicate0,
    duplicate1, row, point, Series.reading, Reading.lower, Reading.upper]

private def baseline : Series :=
  ⟨metadata, [row (point 0) (point 0), row (point 10) (point 10)]⟩
private def aligned : Series :=
  ⟨metadata, [row (point 0) (point 0), row (point 10) (point 10)]⟩
private def permutedLoss : Series :=
  ⟨metadata, [row (point 10) (point 0), row (point 0) (point 10)]⟩
private def alignedQuery : ComparisonQuery := ⟨baseline, aligned, rfl, rfl⟩
private def permutedQuery : ComparisonQuery := ⟨baseline, permutedLoss, rfl, rfl⟩
private def firstAligned : PairIndex baseline aligned :=
  (⟨0, by decide⟩, ⟨0, by decide⟩)
private def firstPermuted : PairIndex baseline permutedLoss :=
  (⟨0, by decide⟩, ⟨0, by decide⟩)

/-- Permuting which loss accompanies an error changes same-index matching,
even though both sides still contain the same separate loss and error values. -/
theorem loss_pairing_mutation :
    firstAligned ∈ alignedQuery.robust 0 ∧
    firstPermuted ∉ permutedQuery.possible 0 ∧
    (permutedLoss.reading ⟨1, by decide⟩).loss =
      (aligned.reading ⟨0, by decide⟩).loss := by
  constructor
  · change firstAligned ∈ robustlyMatched baseline aligned 0
    rw [mem_robustlyMatched_iff]
    norm_num [pairMaxLoss, maxAbsDifference, baseline, aligned, firstAligned,
      row, point, Series.reading, Reading.lower, Reading.upper]
  constructor
  · change firstPermuted ∉ possiblyMatched baseline permutedLoss 0
    rw [mem_possiblyMatched_iff]
    norm_num [pairMinLoss, minAbsDifference, baseline, permutedLoss,
      firstPermuted, row, point, Series.reading, Reading.lower, Reading.upper]
  · rfl

private def overlapBaseline : Series :=
  ⟨metadata, [row (interval 0 2 (by norm_num)) (point 0)]⟩
private def overlapCandidate : Series :=
  ⟨metadata, [row (interval 1 3 (by norm_num)) (point 0)]⟩
private def overlapQuery : ComparisonQuery :=
  ⟨overlapBaseline, overlapCandidate, rfl, rfl⟩
private def overlapPair : PairIndex overlapBaseline overlapCandidate :=
  (⟨0, by decide⟩, ⟨0, by decide⟩)

/-- The intervals admit equality, but do not force equality. -/
theorem overlap_possible_not_robust :
    overlapPair ∈ overlapQuery.possible 0 ∧
    overlapPair ∉ overlapQuery.robust 0 := by
  constructor
  · change overlapPair ∈ possiblyMatched overlapBaseline overlapCandidate 0
    rw [mem_possiblyMatched_iff]
    norm_num [pairMinLoss, minAbsDifference, overlapBaseline, overlapCandidate,
      overlapPair, row, interval, point, Series.reading, Reading.lower, Reading.upper]
  · change overlapPair ∉ robustlyMatched overlapBaseline overlapCandidate 0
    rw [mem_robustlyMatched_iff]
    norm_num [pairMaxLoss, maxAbsDifference, overlapBaseline, overlapCandidate,
      overlapPair, row, interval, point, Series.reading, Reading.lower, Reading.upper]

private def highError : Series :=
  ⟨metadata, [row (point 0) (interval 5 6 (by norm_num))]⟩
private def lowError : Series :=
  ⟨metadata, [row (point 0) (interval 1 2 (by norm_num))]⟩
private def ambiguousErrorBaseline : Series :=
  ⟨metadata, [row (point 0) (interval 1 3 (by norm_num))]⟩
private def ambiguousErrorCandidate : Series :=
  ⟨metadata, [row (point 0) (interval 2 4 (by norm_num))]⟩
private def separatedPair : PairIndex highError lowError :=
  (⟨0, by decide⟩, ⟨0, by decide⟩)
private def ambiguousPair : PairIndex ambiguousErrorBaseline ambiguousErrorCandidate :=
  (⟨0, by decide⟩, ⟨0, by decide⟩)

/-- Separation fixes the error-difference sign; overlap leaves both signs
admitted. These are bounds, not a significance assessment. -/
theorem error_intervals_separated_and_ambiguous :
    pairErrorUpper highError lowError separatedPair = -3 ∧
    pairErrorLower ambiguousErrorBaseline ambiguousErrorCandidate ambiguousPair = -1 ∧
    pairErrorUpper ambiguousErrorBaseline ambiguousErrorCandidate ambiguousPair = 3 := by
  norm_num [pairErrorUpper, pairErrorLower, errorDifferenceUpper,
    errorDifferenceLower, highError, lowError, ambiguousErrorBaseline,
    ambiguousErrorCandidate, separatedPair, ambiguousPair, row, point, interval,
    Series.reading, Reading.lower, Reading.upper]

private def zeroLoss : Series := ⟨metadata, [row (point 0) (point 0)]⟩
private def twoLoss : Series := ⟨metadata, [row (point 2) (point 0)]⟩
private def toleranceQuery : ComparisonQuery := ⟨zeroLoss, twoLoss, rfl, rfl⟩
private def tolerancePair : PairIndex zeroLoss twoLoss :=
  (⟨0, by decide⟩, ⟨0, by decide⟩)

theorem tolerance_changes_match_status :
    tolerancePair ∉ toleranceQuery.possible 1 ∧
    tolerancePair ∈ toleranceQuery.robust 2 ∧
    toleranceQuery.possible (-1) = ∅ := by
  constructor
  · change tolerancePair ∉ possiblyMatched zeroLoss twoLoss 1
    rw [mem_possiblyMatched_iff]
    norm_num [pairMinLoss, minAbsDifference, zeroLoss, twoLoss, tolerancePair,
      row, point, Series.reading, Reading.lower, Reading.upper]
  constructor
  · change tolerancePair ∈ robustlyMatched zeroLoss twoLoss 2
    rw [mem_robustlyMatched_iff]
    norm_num [pairMaxLoss, maxAbsDifference, zeroLoss, twoLoss, tolerancePair,
      row, point, Series.reading, Reading.lower, Reading.upper]
  · change possiblyMatched zeroLoss twoLoss (-1) = ∅
    exact possiblyMatched_negative zeroLoss twoLoss (-1) (by norm_num)

private def wideBaseline : Series :=
  ⟨metadata, [row (interval 0 2 (by norm_num)) (point 0)]⟩
private def endpoints : Series :=
  ⟨metadata, [row (point 0) (point 0), row (point 2) (point 0)]⟩
private def endpointQuery : ComparisonQuery := ⟨wideBaseline, endpoints, rfl, rfl⟩
private def endpoint0 : PairIndex wideBaseline endpoints :=
  (⟨0, by decide⟩, ⟨0, by decide⟩)
private def endpoint2 : PairIndex wideBaseline endpoints :=
  (⟨0, by decide⟩, ⟨1, by decide⟩)

/-- Each pair has a local equality witness, but no single baseline value can
equal both exact candidate losses at tolerance zero. -/
theorem local_matches_not_joint :
    endpoint0 ∈ endpointQuery.possible 0 ∧
    endpoint2 ∈ endpointQuery.possible 0 ∧
    ¬ ∃ x : ℚ, (wideBaseline.reading ⟨0, by decide⟩).loss.Admits x ∧
      |(0 : ℚ) - x| ≤ 0 ∧ |(2 : ℚ) - x| ≤ 0 := by
  constructor
  · change endpoint0 ∈ possiblyMatched wideBaseline endpoints 0
    rw [mem_possiblyMatched_iff]
    norm_num [pairMinLoss, minAbsDifference, wideBaseline, endpoints, endpoint0,
      row, point, interval, Series.reading, Reading.lower, Reading.upper]
  constructor
  · change endpoint2 ∈ possiblyMatched wideBaseline endpoints 0
    rw [mem_possiblyMatched_iff]
    norm_num [pairMinLoss, minAbsDifference, wideBaseline, endpoints, endpoint2,
      row, point, interval, Series.reading, Reading.lower, Reading.upper]
  · rintro ⟨x, _, h0, h2⟩
    have e0 : (0 : ℚ) - x = 0 := (abs_nonpos_iff).mp h0
    have e2 : (2 : ℚ) - x = 0 := (abs_nonpos_iff).mp h2
    linarith

private def top5Metadata : QuantityMetadata := { metadata with errorMetric := .top5 }
private def fractionMetadata : QuantityMetadata := { metadata with errorUnit := .fraction }
private def top5Series : Series := ⟨top5Metadata, [row (point 1) (point 5)]⟩
private def fractionSeries : Series := ⟨fractionMetadata, [row (point 1) (point (1 / 2))]⟩

/-- A top-1 series and a top-5 series cannot satisfy the query's metric proof. -/
theorem top1_top5_mismatch_rejected :
    ¬ ∃ q : ComparisonQuery, q.baseline = singleton ∧ q.candidate = top5Series := by
  rintro ⟨q, hb, hc⟩
  have h := q.sameErrorMetric
  rw [hb, hc] at h
  have mismatch : singleton.metadata.errorMetric ≠ top5Series.metadata.errorMetric := by decide
  exact mismatch h

/-- A percent series and a fraction series cannot satisfy the query's unit proof. -/
theorem percent_fraction_mismatch_rejected :
    ¬ ∃ q : ComparisonQuery, q.baseline = singleton ∧ q.candidate = fractionSeries := by
  rintro ⟨q, hb, hc⟩
  have h := q.sameErrorUnit
  rw [hb, hc] at h
  have mismatch : singleton.metadata.errorUnit ≠ fractionSeries.metadata.errorUnit := by decide
  exact mismatch h

/-- Equal typed metrics and units permit queries in either reported unit. -/
theorem same_metric_unit_controls :
    (∃ q : ComparisonQuery, q.baseline = duplicates ∧ q.candidate = singleton) ∧
    (∃ q : ComparisonQuery, q.baseline = top5Series ∧ q.candidate = top5Series) ∧
    (∃ q : ComparisonQuery, q.baseline = fractionSeries ∧ q.candidate = fractionSeries) := by
  exact ⟨⟨duplicateQuery, rfl, rfl⟩,
    ⟨⟨top5Series, top5Series, rfl, rfl⟩, rfl, rfl⟩,
    ⟨⟨fractionSeries, fractionSeries, rfl, rfl⟩, rfl, rfl⟩⟩

end AdamW.ReportedPairedChecks
