import AdamW.EmpiricalSelection
import AdamW.CheckpointScanChecks
import AdamW.EmpiricalScoredBatchesChecks

/-! Paired synthetic observations, with unchanged scalar captures retained at
their original epochs. No native or historical execution is asserted. -/

namespace AdamW.EmpiricalSelection.Checks

open EmpiricalTensor EmpiricalBatches.Checks EmpiricalScoredBatches.Checks
  MetricArithmetic ExperimentComparisons

def inputs (later : Bool) : ClassificationMetric → List BatchInput
  | .top1 => [⟨2, 1, by decide, by decide⟩, ⟨1, 0, by decide, by decide⟩]
  | .top5 => if later then
      [⟨2, 2, by decide, by decide⟩, ⟨1, 1, by decide, by decide⟩]
    else [⟨2, 2, by decide, by decide⟩, ⟨1, 0, by decide, by decide⟩]

def capture (later : Bool) (epoch : Nat) : Capture 2 where
  epoch := epoch
  sizes := sizes
  identifiers := identifiers
  indices := indices
  targets := targets
  ranks b := if later && decide (b = 1) then rankMatrix 1 [2, 3, 4, 5, 1] else ranks b
  scores := tiedScores
  words metric := CheckpointScan.Checks.modelWords initial (inputs later metric)
  final metric := replayFinal (inputs later metric)

def captures (i : Fin 2) : Capture 2 := capture (decide (i = 1)) (21 + i.val)

def plan : CheckpointPlan .epochs 2 where
  budget i := if i = 0 then 21 else 22
  budget_nonneg := by decide
  budget_monotone := by decide
  eligible := Finset.univ

def selected := select expected 21 plan captures

theorem both_pairs_accepted :
    (projectPair expected (captures 0)).isSome = true ∧
    (projectPair expected (captures 1)).isSome = true := by decide +kernel

/-- A better top-5 at an equal numerical top-1 does not replace the first pair. -/
theorem equal_top1_retains_original_top5 :
    selected.map (fun s => (s.index.val, s.epoch, s.pair.top5.exact, s.exactPolicyAgrees)) =
      some (0, 21, (100 / 3 : Rat), true) := by decide +kernel

theorem later_top5_is_zero :
    (projectPair expected (captures 1)).map (fun pair => pair.top5.exact) = some 0 := by
  decide +kernel

/-- A top-5 capture from the other epoch cannot be attached to the first rows. -/
def disassociated : Capture 2 :=
  { captures 0 with
    words metric := if metric = .top5 then (captures 1).words metric else (captures 0).words metric
    final metric := if metric = .top5 then (captures 1).final metric else (captures 0).final metric }

theorem disassociated_top5_rejected : (projectPair expected disassociated).isSome = false := by
  decide +kernel

theorem duplicate_epoch_rejected :
    (projectRun expected 21 (fun i : Fin 2 =>
      if i = 1 then { captures i with epoch := 21 } else captures i)).isSome = false := by
  decide +kernel

/-- Even an ineligible declared epoch must have complete valid original data. -/
theorem ineligible_missing_trace_rejected :
    (select (unit := .epochs) expected 21 { plan with eligible := {0} } (fun i : Fin 2 =>
      if i = 1 then { captures i with words := fun _ => [] } else captures i)).isSome = false := by
  decide +kernel

end AdamW.EmpiricalSelection.Checks
