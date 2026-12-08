import AdamW.LossComparisonArithmetic
import AdamW.EmpiricalLossExperimentChecks

namespace AdamW.LossComparisonArithmetic.Checks

open ExperimentComparisons MatchedLoss
open MetricArithmetic (nat64)
open BinaryFloat

def large32 : Word binary32 := ofFields binary32 .positive 180 0 (by decide) (by decide)

def originalRows (largeFirst : Bool) (i : Fin 3) : ResultEntry EmpiricalLoss.RawBatch :=
  let large := if largeFirst then i.val = 0 else i.val = 2
  ⟨.complete, some ⟨7, i.val, 1, nat64 7, nat64 (i.val + 1), nat64 1,
    if large then large32 else Examples.one32,
    if large then nat64 (2 ^ 53) else nat64 1⟩⟩

def inputs (largeFirst : Bool) : List LossArithmetic.Input :=
  if largeFirst then
    [LossArithmetic.Checks.largeAtOne, LossArithmetic.Checks.oneAtOne, LossArithmetic.Checks.oneAtOne]
  else
    [LossArithmetic.Checks.oneAtOne, LossArithmetic.Checks.oneAtOne, LossArithmetic.Checks.largeAtOne]

def reading (largeFirst : Bool) : Option LossArithmetic.Result :=
  (EmpiricalLoss.projectEpoch 7 (fun _ : Fin 3 => 1) (originalRows largeFirst)
    (LossArithmetic.Checks.capture LossArithmetic.initial (inputs largeFirst))
    (LossArithmetic.replayFinal (inputs largeFirst))).map (fun projected => projected.metric)

theorem both_original_aggregates_accepted :
    (reading true).isSome = true ∧ (reading false).isSome = true := by decide +kernel

theorem exact_means_agree :
    ((reading true).map (fun result => result.exact),
      (reading false).map (fun result => result.exact)) =
      (some (((2 ^ 53 : Rat) + 2) / 3), some (((2 ^ 53 : Rat) + 2) / 3)) := by decide +kernel

theorem rounded_zero_tolerance_disagrees :
    roundedWithin (reading true) (reading false) 0 = false := by decide +kernel

theorem rounded_tie_retained : roundedWithin (reading true) (reading true) 0 = true := by
  decide +kernel

theorem missing_reading_rejected : roundedWithin (reading true) none 100 = false := by
  decide +kernel

theorem original_selected_pairs :
    (EmpiricalLossExperiment.Checks.imported.map fun experiment =>
      let baseline := selectedSide experiment (by decide) .top1
      let candidate := selectedSide experiment (by decide) .top5
      let read := EmpiricalLossExperiment.metricAt EmpiricalLossExperiment.Checks.expected 21
        EmpiricalLossExperiment.Checks.sizes EmpiricalLossExperiment.Checks.entries
      (roundedMatchedPairs baseline candidate read read 0).card) = some 8 := by decide +kernel

theorem complete_query_preserves_all_pairs :
    (EmpiricalLossExperiment.Checks.imported.bind fun experiment =>
      let baseline := selectedSide experiment (by decide) .top1
      let candidate := selectedSide experiment (by decide) .top5
      let read := EmpiricalLossExperiment.metricAt EmpiricalLossExperiment.Checks.expected 21
        EmpiricalLossExperiment.Checks.sizes EmpiricalLossExperiment.Checks.entries
      (checkedRoundedMatchedPairs baseline candidate read read 0).map Finset.card) = some 8 := by
  decide +kernel

theorem missing_ineligible_reading_rejects_query :
    (EmpiricalLossExperiment.Checks.imported.bind fun experiment =>
      let side := { selectedSide experiment (by decide) .top5 with configurations := ∅ }
      let read := EmpiricalLossExperiment.metricAt EmpiricalLossExperiment.Checks.expected 21
        EmpiricalLossExperiment.Checks.sizes EmpiricalLossExperiment.Checks.entries
      checkedRoundedMatchedPairs side side
        (fun i => if i = (0, 0, 0) then none else read i) read 0) = none := by decide +kernel

end AdamW.LossComparisonArithmetic.Checks
