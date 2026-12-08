import AdamW.TerminalReportsOriginal
import AdamW.EmpiricalPairedComparisonChecks

/-!
The original-input reports applied to the existing complete synthetic paired
fixture, whose import is accepted from original tensors, counters and
aggregation words. The fixture is a test input, not a paper measurement.
-/

namespace AdamW.TerminalReports.OriginalChecks

open ExperimentComparisons ExperimentDesign MatchedLoss EmpiricalPairedSelection
open TerminalReports.Original

/-- The accepted selection of the existing fixture. -/
abbrev fixture : Selected EmpiricalPairedSelection.Checks.expected
    (EmpiricalPairedSelection.Checks.design .finalEligible) EmpiricalLossExperiment.Checks.grid
    EmpiricalPairedSelection.Checks.trainSizes :=
  EmpiricalPairedSelection.Checks.compactSelected false .finalEligible

/-- The public query on two accepted fixture inputs equals the rounded sublevel
set at every nonnegative tolerance. -/
theorem fixture_query_is_sublevel_set (tolerance : ℚ) (nonnegative : 0 ≤ tolerance) :
    EmpiricalPairedComparison.compareInputs
        (EmpiricalPairedComparison.Checks.originalInput false .finalEligible)
        (EmpiricalPairedComparison.Checks.originalInput false .finalEligible)
        .top1 .top5 tolerance =
      some (atMost (eligiblePairs (fixture.side .top1) (fixture.side .top5))
        (roundedThreshold fixture fixture) tolerance) :=
  compareInputs_eq_atMost (EmpiricalPairedComparison.Checks.originalInput false .finalEligible)
    (EmpiricalPairedComparison.Checks.originalInput false .finalEligible) .top1 .top5
    tolerance nonnegative fixture fixture
    (EmpiricalPairedComparison.Checks.originalInput_selected false .finalEligible)
    (EmpiricalPairedComparison.Checks.originalInput_selected false .finalEligible)

/-- The existing count of rounded matches at tolerance zero is the size of the
sublevel set at zero. -/
theorem fixture_sublevel_set_zero :
    (atMost (eligiblePairs (fixture.side .top1) (fixture.side .top5))
      (roundedThreshold fixture fixture) 0).card = 4 := by
  have count := EmpiricalPairedComparison.Checks.complete_original_comparison
  have query := congrArg (Option.map Finset.card) (fixture_query_is_sublevel_set 0 le_rfl)
  exact Option.some.inj (query.symm.trans count)

/-- Rounded and exact thresholds of every fixture pair differ by at most the
computed difference of the two signed discrepancies. -/
theorem fixture_threshold_bounds
    (pair : ObservationIndex 1 2 2 × ObservationIndex 1 2 2) :
    roundedThreshold fixture fixture pair ≤
        matchingThreshold (fixture.side .top1) (fixture.side .top5) pair +
          |(fixture.pairs pair.2).training.metric.discrepancy -
            (fixture.pairs pair.1).training.metric.discrepancy| ∧
      matchingThreshold (fixture.side .top1) (fixture.side .top5) pair ≤
        roundedThreshold fixture fixture pair +
          |(fixture.pairs pair.2).training.metric.discrepancy -
            (fixture.pairs pair.1).training.metric.discrepancy| :=
  ⟨roundedThreshold_le_exact (EmpiricalPairedComparison.Checks.originalInput false .finalEligible)
      (EmpiricalPairedComparison.Checks.originalInput false .finalEligible) fixture fixture
      (EmpiricalPairedComparison.Checks.originalInput_selected false .finalEligible)
      (EmpiricalPairedComparison.Checks.originalInput_selected false .finalEligible)
      .top1 .top5 pair,
    exact_le_roundedThreshold (EmpiricalPairedComparison.Checks.originalInput false .finalEligible)
      (EmpiricalPairedComparison.Checks.originalInput false .finalEligible) fixture fixture
      (EmpiricalPairedComparison.Checks.originalInput_selected false .finalEligible)
      (EmpiricalPairedComparison.Checks.originalInput_selected false .finalEligible)
      .top1 .top5 pair⟩

/-- A missing record rejects the rounded best value of the whole input. -/
theorem fixture_missing_rejected :
    roundedBest EmpiricalPairedComparison.Checks.missingInput .top1 = none :=
  roundedBest_rejects_missing _ _ (0, 0, 0) (by decide +kernel)

end AdamW.TerminalReports.OriginalChecks
