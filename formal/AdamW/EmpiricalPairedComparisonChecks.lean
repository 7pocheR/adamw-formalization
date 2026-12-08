import AdamW.EmpiricalPairedComparison
import AdamW.EmpiricalPairedSelectionChecks

namespace AdamW.EmpiricalPairedComparison.Checks

open ExperimentComparisons ExperimentDesign MatchedLoss EmpiricalPairedSelection
open EmpiricalPairedSelection.Checks

def originalInput (byEpoch : Bool) (rule : EndpointRule) : Input expected 1 2 2 2 2 where
  startEpoch := 21
  design := design rule
  grid := EmpiricalLossExperiment.Checks.grid
  sizes := trainSizes
  method := .adamw
  convention := .normalizedDecay
  entries := entries byEpoch

theorem originalInput_selected (byEpoch : Bool) (rule : EndpointRule) :
    (originalInput byEpoch rule).select = some (compactSelected byEpoch rule) :=
  imported_compact byEpoch rule

/-- Both arguments contain original tensors, counters and aggregation words.
The returned curve pairs come from the actual checked imports. -/
theorem complete_original_comparison :
    (compareInputs (originalInput false .finalEligible) (originalInput false .finalEligible)
      .top1 .top5 0).map Finset.card = some 4 := by
  simp only [compareInputs, if_pos (show (0 : Rat) ≤ 0 by decide), originalInput_selected]
  change (checkedRoundedMatchedPairs ((compactSelected false .finalEligible).side .top1)
    ((compactSelected false .finalEligible).side .top5)
    (compactSelected false .finalEligible).lossRead
    (compactSelected false .finalEligible).lossRead 0).map Finset.card = some 4
  decide +kernel

def missingInput : Input expected 1 2 2 2 2 :=
  { originalInput false .finalEligible with
    design := { design .finalEligible with plan := { (design .finalEligible).plan with
      eligible := {1} } }
    entries := fun i => if i = (0, 0, 0) then ⟨.complete, none⟩ else entries false i }

theorem missing_ineligible_original_rejects_whole_query :
    compareInputs missingInput (originalInput false .finalEligible) .top1 .top5 0 = none := by
  exact compareInputs_rejects_left _ _ _ _ _ (0, 0, 0) (by decide +kernel)

theorem missing_candidate_rejects_whole_query :
    compareInputs (originalInput false .finalEligible) missingInput .top1 .top5 0 = none := by
  exact compareInputs_rejects_right _ _ _ _ _ (0, 0, 0) (by decide +kernel)

theorem negative_tolerance_rejected :
    compareInputs (originalInput false .finalEligible) (originalInput false .finalEligible)
      .top1 .top5 (-1) = none := by
  simp [compareInputs]

end AdamW.EmpiricalPairedComparison.Checks
