import ModernClassifierPairedComparison

/-!
Bounded structural inputs for the real extraction and comparison functions.
These pass records supply synthetic channel payloads and are not witnesses of
training or evaluation. In particular their empty raw batch-record lists are
not asserted to have produced the supplied successful trajectory outcomes.
Actual-call composition is checked separately below, conditional on the
designated byte-entry equations, without running either training function.
-/

namespace ModernClassifierPairedComparisonChecks

open ModernClassifierPairedComparison
open ModernClassifierScheduledExperiment
open ModernClassifierRandomness (SeedCounter)
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer ModernClassifierOptimizerSetup
open ModernClassifierCifarInput (RawInput)
open ModernClassifierCifarExperiment (Result)
open AdamW.ReportedPaired

private def generators : Generators := ⟨⟨11, 0⟩, 19, ⟨23, 0⟩⟩

private def good (pass : Nat) (loss error : Rat) : PassRecord 1 where
  pass := pass
  firstUpdate := pass
  positions := [0]
  records := []
  before := generators
  after := generators
  test := .ok error
  trajectory := .ok ([⟨1, loss⟩], loss)

private def run (records : List (PassRecord 1)) (stopped : Option Stop := none) :
    RunResult Unit 1 := ⟨records, (), stopped⟩

private def baseline : List Values := [(0, 1 / 2), (2, 0)]
private def candidate : List Values := [(0, 1 / 4), (2, 3 / 4)]
private def swapped : List Values := [(0, 3 / 4), (2, 1 / 4)]

private def baselineRun := run [good 0 0 (1 / 2), good 1 2 0]
private def candidateRun := run [good 0 0 (1 / 4), good 1 2 (3 / 4)]
private def swappedRun := run [good 0 0 (3 / 4), good 1 2 (1 / 4)]

theorem unequal_pairs_extracted :
    (extract baselineRun).outcome = .ok baseline ∧
      (extract candidateRun).outcome = .ok candidate ∧
      (extract swappedRun).outcome = .ok swapped := ⟨rfl, rfl, rfl⟩

private def pair00 : Fin 2 × Fin 2 := (0, 0)

/-- Swapping only the paired error payloads changes the error difference at
the same matched loss. This is arithmetic on synthetic inputs, not evidence
for a method comparison. -/
theorem pairing_swap_changes_comparison :
    pair00 ∈ (comparison baseline candidate).actual (exactValues baseline)
        (exactValues candidate) 0 ∧
      pair00 ∈ (comparison baseline swapped).actual (exactValues baseline)
        (exactValues swapped) 0 ∧
      pairErrorLower (series baseline) (series candidate) pair00 = -(1 / 4 : Rat) ∧
      pairErrorLower (series baseline) (series swapped) pair00 = (1 / 4 : Rat) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (comparison_actual_iff baseline candidate 0 pair00).2
    decide +kernel
  · apply (comparison_actual_iff baseline swapped 0 pair00).2
    decide +kernel
  · rw [(comparison_error baseline candidate pair00).1] <;> decide +kernel
  · rw [(comparison_error baseline swapped pair00).1] <;> decide +kernel

theorem pairing_swap_changes_result :
    pairErrorLower (series baseline) (series candidate) pair00 ≠
      pairErrorLower (series baseline) (series swapped) pair00 := by
  rw [pairing_swap_changes_comparison.2.2.1, pairing_swap_changes_comparison.2.2.2] <;>
    decide +kernel

theorem nonempty_matched_comparison :
    ((comparison baseline candidate).actual (exactValues baseline) (exactValues candidate)
      0).Nonempty := ⟨pair00, pairing_swap_changes_comparison.1⟩

theorem singleton_matching_all_tolerances (tolerance : Rat) :
    (comparison baseline candidate).robust tolerance =
        (comparison baseline candidate).actual (exactValues baseline) (exactValues candidate)
          tolerance ∧
      (comparison baseline candidate).actual (exactValues baseline) (exactValues candidate)
          tolerance = (comparison baseline candidate).possible tolerance :=
  comparison_matches baseline candidate tolerance

private def repeated : List Values := [(0, 1 / 2), (0, 1 / 2)]
private def repeatedRun := run [good 7 0 (1 / 2), good 7 0 (1 / 2)]

theorem repeated_records_retained : (extract repeatedRun).outcome = .ok repeated := rfl

theorem equal_records_distinct_positions :
    (sourceIndex repeatedRun repeated repeated_records_retained (0 : Fin 2)).val = 0 ∧
      (sourceIndex repeatedRun repeated repeated_records_retained (1 : Fin 2)).val = 1 ∧
      recordAt repeatedRun repeated repeated_records_retained (0 : Fin 2) =
        recordAt repeatedRun repeated repeated_records_retained (1 : Fin 2) ∧
      (series repeated).readings.length = 2 := ⟨rfl, rfl, rfl, rfl⟩

theorem repeated_pairs_not_deduplicated :
    ((comparison repeated repeated).actual (exactValues repeated) (exactValues repeated) 0).card =
      4 := by
  decide +kernel

theorem empty_curve_extracted : (extract (run [])).outcome = .ok [] := rfl

theorem empty_curve_no_matches (tolerance : Rat) :
    (comparison [] baseline).actual (exactValues []) (exactValues baseline) tolerance = ∅ :=
  comparison_empty_left baseline tolerance

theorem negative_tolerance_not_clamped :
    (comparison repeated repeated).actual (exactValues repeated) (exactValues repeated) (-1) = ∅ :=
  actualMatched_negative (series repeated) (series repeated)
    (exactValues repeated) (exactValues repeated) (-1) (by decide)

private def stop : Stop :=
  ⟨2, .preparation ⟨11, 6⟩ (.batching "synthetic preparation failure")⟩

private def stoppedRun := run [good 0 0 (1 / 2), good 1 2 0] (some stop)

/-- Identical extracted pairs do not erase the stop or turn two completed
passes into a three-pass horizon. -/
theorem stopped_prefix_not_full_horizon :
    (extract stoppedRun).outcome = .ok baseline ∧
      (extract baselineRun).outcome = .ok baseline ∧
      (extract stoppedRun).source = stoppedRun ∧
      (extract stoppedRun).source.stopped = some stop ∧
      (extract baselineRun).source.stopped = none ∧
      (extract stoppedRun).source.completed.length = 2 ∧
      (extract stoppedRun).source.completed.length ≠ 3 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

private def testFailure : ModernClassifierMeasurement.MeasurementFailure 1 :=
  .rows (.collation 4 "synthetic test collation failure")

private def lossFailure : ModernClassifierTrajectoryLoss.Failure :=
  .record 9 .nonfiniteLoss

private def testOnly : PassRecord 1 := { good 42 (3 / 2) (1 / 4) with test := .error testFailure }
private def lossOnly : PassRecord 1 :=
  { good 43 (3 / 2) (1 / 4) with trajectory := .error lossFailure }
private def both : PassRecord 1 :=
  { good 44 (3 / 2) (1 / 4) with test := .error testFailure, trajectory := .error lossFailure }

private def pre : List (PassRecord 1) := [good 7 0 (1 / 2), good 8 2 0]

/-- The successful loss is retained even though the test channel failed. The
later loss failure is not mistaken for the first rejected position. -/
theorem test_only_failure :
    ∃ failure : ExtractionFailure 1,
      (extract (run (pre ++ [testOnly, lossOnly]))).outcome = .error failure ∧
      failure.position = 2 ∧ failure.record = testOnly ∧ failure.record.pass = 42 ∧
      failure.«prefix» = baseline ∧ failure.record.test = .error testFailure ∧
      failure.record.trajectory = .ok ([⟨1, 3 / 2⟩], (3 / 2 : Rat)) :=
  ⟨⟨2, testOnly, baseline⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem loss_only_failure :
    ∃ failure : ExtractionFailure 1,
      (extract (run (pre ++ [lossOnly, testOnly]))).outcome = .error failure ∧
      failure.position = 2 ∧ failure.record = lossOnly ∧ failure.record.pass = 43 ∧
      failure.«prefix» = baseline ∧ failure.record.test = .ok (1 / 4 : Rat) ∧
      failure.record.trajectory = .error lossFailure :=
  ⟨⟨2, lossOnly, baseline⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem simultaneous_failure :
    ∃ failure : ExtractionFailure 1,
      (extract (run (pre ++ [both, testOnly, lossOnly]) (some stop))).outcome = .error failure ∧
      failure.position = 2 ∧ failure.record = both ∧ failure.record.pass = 44 ∧
      failure.«prefix» = baseline ∧ failure.record.test = .error testFailure ∧
      failure.record.trajectory = .error lossFailure :=
  ⟨⟨2, both, baseline⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem failure_keeps_source_and_stop :
    (extract (run (pre ++ [both, testOnly, lossOnly]) (some stop))).source =
        run (pre ++ [both, testOnly, lossOnly]) (some stop) ∧
      (extract (run (pre ++ [both, testOnly, lossOnly]) (some stop))).source.stopped = some stop :=
  ⟨rfl, rfl⟩

theorem outer_failure_not_an_empty_curve :
    extractOutcome (State := Unit) (.error (.configuration (.domain 0 3 0 0))) =
      .error (.configuration (.domain 0 3 0 0)) := rfl

/-! Actual-call composition, separate from the synthetic records above. -/

theorem adam_actual_pair (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (protocol : Protocol) (raw : RawInput)
    (augmentation : SeedCounter) (shuffle : Nat) (shake : SeedCounter)
    (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamFamily Binary32))) (values : List Values)
    (returned : ModernClassifierCifarExperiment.adam cfg setting lam protocol raw
      ⟨augmentation, shuffle, shake⟩ world = .ok (.ok result) finalWorld)
    (extracted : (extractEntry result).outcome = .ok values) (i : Index (series values)) :
    ∃ batches,
      (recordAt result.run values extracted i).trajectory = .ok (batches, (valueAt values i).1) ∧
      (recordAt result.run values extracted i).test = .ok (valueAt values i).2 ∧
      ModernClassifierTrajectoryLoss.LossMeaning (recordAt result.run values extracted i).records
        batches (valueAt values i).1 ∧ AdamW.MatchedLoss.totalExamples batches = 50000 :=
  adam_value_meaning cfg setting lam protocol raw augmentation shuffle shake world finalWorld
    result values returned extracted i

theorem adamW_actual_pair (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (protocol : Protocol) (raw : RawInput)
    (augmentation : SeedCounter) (shuffle : Nat) (shake : SeedCounter)
    (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamWFamily Binary32))) (values : List Values)
    (returned : ModernClassifierCifarExperiment.adamW cfg setting protocol raw
      ⟨augmentation, shuffle, shake⟩ world = .ok (.ok result) finalWorld)
    (extracted : (extractEntry result).outcome = .ok values) (i : Index (series values)) :
    ∃ batches,
      (recordAt result.run values extracted i).trajectory = .ok (batches, (valueAt values i).1) ∧
      (recordAt result.run values extracted i).test = .ok (valueAt values i).2 ∧
      ModernClassifierTrajectoryLoss.LossMeaning (recordAt result.run values extracted i).records
        batches (valueAt values i).1 ∧ AdamW.MatchedLoss.totalExamples batches = 50000 :=
  adamW_value_meaning cfg setting protocol raw augmentation shuffle shake world finalWorld
    result values returned extracted i

end ModernClassifierPairedComparisonChecks
