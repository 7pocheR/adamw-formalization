import AdamW.MatchedLossSelection

/-! Synthetic configuration-selection fixture. The final selected checkpoint
does not truncate the original curve used for matched-loss comparisons. -/

namespace AdamW.MatchedLoss.SelectionChecks

open ExperimentComparisons ExperimentDesign ExperimentDesign.Examples
  ExperimentSelection.Examples

def sizes : ObservationIndex 1 2 4 → List Nat := fun _ => [1]

def data : LossExperiment hundredExamples finalDesign (grid 1 2) sizes where
  method := .adamw
  coefficientConvention := .normalizedDecay
  observations i := ⟨[⟨1, (i.2.2.val : Rat)⟩],
    (rankingExperiment.curves i.1 i.2.1).predictions i.2.2⟩
  sizes_preserved _ := rfl
  batches_valid i := by simp [validBatches]

def byTop1 := selectedSide data (by decide) .top1
def byTop5 := selectedSide data (by decide) .top5

theorem configuration_metric_is_preserved :
    byTop1.configurations = {(0, 0)} ∧ byTop5.configurations = {(0, 1)} := by
  decide +kernel

theorem earlier_checkpoints_are_retained :
    (eligibleIndices byTop1).card = 4 ∧ (0, 0, 0) ∈ eligibleIndices byTop1 ∧
    (0, 0, 3) ∈ eligibleIndices byTop1 ∧ (0, 1, 0) ∉ eligibleIndices byTop1 := by
  decide +kernel

/-- Matching keeps original checkpoint loss values, independently of which
test-error metric chose the configurations. -/
theorem same_loss_matching_keeps_all_epochs :
    (matchedPairs byTop1 byTop5 0).card = 4 ∧
    ((0, 0, 0), (0, 1, 0)) ∈ matchedPairs byTop1 byTop5 0 ∧
    ((0, 0, 0), (0, 1, 1)) ∉ matchedPairs byTop1 byTop5 0 := by
  decide +kernel

end AdamW.MatchedLoss.SelectionChecks
