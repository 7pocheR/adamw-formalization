import AdamW.EmpiricalLossExperiment
import AdamW.EmpiricalLossChecks
import AdamW.EmpiricalSelectionChecks

namespace AdamW.EmpiricalLossExperiment.Checks

open ExperimentComparisons ExperimentDesign MatchedLoss

def expected := EmpiricalBatches.Checks.expected
def grid := ExperimentDesign.Examples.grid 1 2

def design : Design .epochs 2 where
  plan := EmpiricalSelection.Checks.plan
  horizon := 22
  horizon_nonneg := by decide
  checkpoint_le_horizon := by decide
  rule := .finalEligible
  conditions := ExperimentDesign.Examples.conditions

def sizes : ObservationIndex 1 2 2 → Fin 2 → Nat :=
  fun _ => EmpiricalLoss.Checks.sizes

def raw (i : ObservationIndex 1 2 2) : RawObservation 2 2 where
  rateIndex := i.1.val
  decayIndex := i.2.1.val
  training b :=
    let entry := EmpiricalLoss.Checks.entries b
    { entry with payload := entry.payload.map fun batch =>
      { batch with epoch := 21 + i.2.2.val, epochWord := MetricArithmetic.nat64 (21 + i.2.2.val) } }
  lossWords := EmpiricalLoss.Checks.trace
  lossFinal := EmpiricalLoss.Checks.finalWord
  test := EmpiricalSelection.Checks.capture (decide (i.2.1 = 1)) (21 + i.2.2.val)

def entries (i : ObservationIndex 1 2 2) : ResultEntry (RawObservation 2 2) :=
  ⟨.complete, some (raw i)⟩

def imported := importExperiment expected 21 design grid sizes .adamw .normalizedDecay entries

theorem complete_original_product : imported.isSome = true := by decide +kernel

theorem exact_losses_and_test_rates :
    (imported.map fun experiment =>
      (experiment.loss (0, 0, 0), experiment.loss (0, 1, 1),
        (checkedCounts expected (experiment.observations (0, 0, 0)).predictions).rate .top5,
        (checkedCounts expected (experiment.observations (0, 1, 1)).predictions).rate .top5)) =
      some (4 / 3, 4 / 3, 1 / 3, 0) := by decide +kernel

/-- The same imported observations drive selected configurations and retain
their eligible earlier epochs for the exact-reference loss query. -/
theorem selection_and_matching_use_imported_curves :
    (imported.map fun experiment =>
      let byTop1 := selectedSide experiment (by decide) .top1
      let byTop5 := selectedSide experiment (by decide) .top5
      (byTop1.configurations.card, byTop5.configurations.card,
        (eligibleIndices byTop5).card, (matchedPairs byTop1 byTop5 0).card)) =
      some (2, 1, 2, 8) := by decide +kernel

def missingEarlier (i : ObservationIndex 1 2 2) : ResultEntry (RawObservation 2 2) :=
  if i = (0, 0, 0) then ⟨.complete, none⟩ else entries i

theorem ineligible_missing_observation_rejected :
    (importExperiment expected 21 { design with plan := { design.plan with eligible := {1} } }
      grid sizes .adamw .normalizedDecay missingEarlier).isNone = true := by decide +kernel

theorem wrong_epoch_budget_rejected :
    (importExperiment expected 20 design grid sizes .adamw .normalizedDecay entries).isNone = true := by
  decide +kernel

theorem wrong_configuration_rejected :
    (importExperiment expected 21 design grid sizes .adamw .normalizedDecay (fun i =>
      ⟨.complete, some { raw i with decayIndex := 0 }⟩)).isNone = true := by decide +kernel

end AdamW.EmpiricalLossExperiment.Checks
