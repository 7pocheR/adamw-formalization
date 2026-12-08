import AdamW.EmpiricalFirstCrossing
import AdamW.EmpiricalPairedComparisonChecks
import AdamW.InvocationSelection

namespace AdamW.EmpiricalFirstCrossing.Checks

open ExperimentComparisons ExperimentDesign MatchedLoss EmpiricalPairedSelection
open EmpiricalPairedSelection.Checks
open EmpiricalPairedComparison.Checks (originalInput originalInput_selected missingInput)

def table (byEpoch : Bool) (rule : EndpointRule)
    (configurationMetric reportMetric : ClassificationMetric) (target : Rat) :
    Table (originalInput byEpoch rule) configurationMetric reportMetric target :=
  ⟨compactSelected byEpoch rule⟩

theorem original_query (byEpoch : Bool) (rule : EndpointRule)
    (configurationMetric reportMetric : ClassificationMetric) (target : Rat) :
    query (originalInput byEpoch rule) configurationMetric reportMetric target =
      some (table byEpoch rule configurationMetric reportMetric target) := by
  rw [query, originalInput_selected]
  rfl

/-- Both tied configurations are preserved. The rounded curve first attains
12.5 percent at its later checkpoint, though its exact reference attains earlier. -/
theorem rounded_and_exact_crossings_differ :
    (query (originalInput true (.earliestBest .top1)) .top1 .top1 (25 / 2)).map
      (fun t => ((t.lookup (0, 0)).map (fun hit => hit.index.val),
        firstIndex ((originalInput true (.earliestBest .top1)).design.plan.eligible.filter fun i =>
          (measurement t.selected (0, 0) .top1 i).exact ≤ 25 / 2),
        t.configurations.card)) = some (some 1, some 0, 2) := by
  rw [original_query]
  simp only [Option.map_some]
  decide +kernel

theorem tied_curve_keeps_first_checkpoint :
    (query (originalInput false .finalEligible) .top1 .top1 (25 / 2)).bind
      (fun t => (t.lookup (0, 1)).map fun hit => (hit.index.val, hit.budget)) =
      some (0, 21) := by
  rw [original_query]
  simp only [Option.bind_some]
  decide +kernel

theorem all_tied_configurations_reported :
    (query (originalInput true (.earliestBest .top1)) .top1 .top1 (25 / 2)).map
      (fun t => ((t.lookup (0, 0)).map (fun hit => hit.index.val),
        (t.lookup (0, 1)).map (fun hit => hit.index.val), t.configurations.card)) =
      some (some 1, some 1, 2) := by
  rw [original_query]
  simp only [Option.map_some]
  decide +kernel

theorem no_attainment_is_explicit :
    (query (originalInput true (.earliestBest .top1)) .top1 .top1 0).map
      (fun t => ((t.lookup (0, 0)).isNone, (t.lookup (0, 1)).isNone)) =
      some (true, true) := by
  rw [original_query]
  simp only [Option.map_some]
  decide +kernel

theorem unselected_attaining_configuration_is_not_reported :
    (query (originalInput false .finalEligible) .top1 .top1 100).map
      (fun t => ((t.lookup (0, 0)).isNone, (t.lookup (0, 1)).map (fun hit => hit.index.val))) =
      some (true, some 0) := by
  rw [original_query]
  simp only [Option.map_some]
  decide +kernel

theorem missing_ineligible_entry_rejects_query :
    query missingInput .top1 .top1 100 = none :=
  query_rejects_missing _ _ _ _ (0, 0, 0) (by decide +kernel)

theorem original_epoch_ratio :
    (compareInputs (originalInput true (.earliestBest .top1))
      (originalInput false .finalEligible) .top1 .top1 .top1 (25 / 2) (0, 0) (0, 1)).map
      Speedup.factor = some (22 / 21) := by
  simp only [compareInputs, original_query, Option.bind_some]
  decide +kernel

theorem no_ratio_without_attainment :
    compareInputs (originalInput true (.earliestBest .top1))
      (originalInput false .finalEligible) .top1 .top1 .top1 0 (0, 0) (0, 1) = none := by
  simp only [compareInputs, original_query, Option.bind_some]
  decide +kernel

def zeroDesign : Design .epochs 1 where
  plan := InvocationSelection.plan 0 0
  horizon := 0
  horizon_nonneg := by decide
  checkpoint_le_horizon := by intro i; fin_cases i; decide
  rule := .earliestBest .top1
  conditions := ExperimentDesign.Examples.conditions

def zeroRaw : EmpiricalLossExperiment.RawObservation 2 2 :=
  let old := EmpiricalLossExperiment.Checks.raw (0, 0, 0)
  { old with
    training := fun b =>
      let entry := old.training b
      { entry with payload := entry.payload.map fun batch =>
        { batch with epoch := 0, epochWord := MetricArithmetic.nat64 0 } }
    test := { old.test with epoch := 0 } }

def zeroInput : EmpiricalPairedComparison.Input EmpiricalLossExperiment.Checks.expected 1 1 1 2 2 where
  startEpoch := 0
  design := zeroDesign
  grid := ExperimentDesign.Examples.grid 1 1
  sizes := fun _ => EmpiricalLoss.Checks.sizes
  method := .adamw
  convention := .normalizedDecay
  entries := fun _ => ⟨.complete, some zeroRaw⟩

/-- Zero is a valid declared epoch in this generic importer. Successful data
import does not license division by that attained zero budget. -/
theorem zero_budget_original_input_accepted :
    (query zeroInput .top1 .top1 100).isSome = true := by decide +kernel

theorem zero_candidate_budget_rejects_ratio :
    compareInputs zeroInput zeroInput .top1 .top1 .top1 100 (0, 0) (0, 0) = none := by
  decide +kernel

end AdamW.EmpiricalFirstCrossing.Checks
