import AdamW.EmpiricalEndpointComparison
import AdamW.EmpiricalLossExperimentChecks

namespace AdamW.EmpiricalEndpointComparison.Checks

open ExperimentComparisons ExperimentDesign MatchedLoss EmpiricalPairedSelection
open EmpiricalLossExperiment.Checks (expected)

def original : EmpiricalPairedComparison.Input expected 1 2 2 2 2 where
  startEpoch := 21
  design := EmpiricalLossExperiment.Checks.design
  grid := EmpiricalLossExperiment.Checks.grid
  sizes := EmpiricalLossExperiment.Checks.sizes
  method := .adamw
  convention := .normalizedDecay
  entries := EmpiricalLossExperiment.Checks.entries

theorem complete_original_input : original.select.isSome = true := by decide +kernel

def selected : Selected expected original.design original.grid original.sizes :=
  original.select.get (by rw [complete_original_input])

theorem original_selected : original.select = some selected := (Option.some_get _).symm

def table (baselineMetric candidateMetric reportMetric : ClassificationMetric) :
    Table original original baselineMetric candidateMetric reportMetric := ⟨selected, selected⟩

theorem original_query (baselineMetric candidateMetric reportMetric : ClassificationMetric) :
    query original original baselineMetric candidateMetric reportMetric =
      some (table baselineMetric candidateMetric reportMetric) := by
  rw [query, original_selected]
  rfl

/-- Baseline TOP1 selection retains both ties. The reporting metric is TOP5:
one retained baseline has positive error and the other has zero error. -/
theorem all_ties_and_original_relative_reports :
    (query original original .top1 .top5 .top5).map (fun t =>
      (t.pairs.card,
        (t.report ((0, 0), (0, 1))).relative,
        (t.report ((0, 0), (0, 1))).exactDifference,
        (t.report ((0, 1), (0, 1))).relative)) =
      some (2, some (1 : Rat), -(100 / 3 : Rat), none) := by
  rw [original_query]
  decide +kernel

theorem same_final_budgets_accepted :
    (querySameBudget original original .top1 .top5 .top5).map
      (fun t => ((t.report ((0, 0), (0, 1))).baselineBudget,
        (t.report ((0, 0), (0, 1))).candidateBudget, t.pairs.card)) =
      some (22, 22, 2) := by
  simp only [querySameBudget, original_query]
  decide +kernel

theorem relative_threshold_uses_original_rounded_report :
    ((table .top1 .top5 .top5).report ((0, 0), (0, 1))).relative = some 1 := by
  decide +kernel

theorem fifteen_percent_is_checked_inequality :
    ((table .top1 .top5 .top5).report ((0, 0), (0, 1))).candidate.value ≤
      (1 - (15 / 100 : Rat)) *
        ((table .top1 .top5 .top5).report ((0, 0), (0, 1))).baseline.value := by
  exact (Report.relative_threshold_iff _ 1 (15 / 100)
    relative_threshold_uses_original_rounded_report).mp (by norm_num)

/-- This source input still contains both epochs; only eligibility changes. -/
def earlier : EmpiricalPairedComparison.Input expected 1 2 2 2 2 :=
  { original with design := { original.design with
      plan := { original.design.plan with eligible := {0} } } }

theorem unequal_selected_budgets_rejected :
    querySameBudget original earlier .top1 .top5 .top5 = none := by decide +kernel

def missing : EmpiricalPairedComparison.Input expected 1 2 2 2 2 :=
  { earlier with entries i := if i = (0, 0, 1) then ⟨.complete, none⟩ else original.entries i }

theorem missing_ineligible_record_rejects_query :
    query original missing .top1 .top5 .top5 = none :=
  query_rejects_right _ _ _ _ _ (0, 0, 1) (by decide +kernel)

end AdamW.EmpiricalEndpointComparison.Checks
