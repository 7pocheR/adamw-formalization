import AdamW.Top1FinalMeasurement
import AdamW.ExecutionReportedChecks

/-! Synthetic interface checks only. None of these classifications is a paper
observation or a result of running AdamW. -/

namespace AdamW.Execution.Top1FinalMeasurementChecks

open ExperimentComparisons ExperimentDesign Top1FinalMeasurement
open ExperimentComparisons.Examples (evaluation predictions grid)
open ExperimentDesign.Examples (finalDesign bestDesign emptyDesign)
open ReportedChecks (meaning run experiment)

variable {n classes : ℕ}

/-- Swapping ranks two and three leaves the first-ranked class fixed. -/
def swapOtherRanks (p : RankedPredictions n classes) : RankedPredictions n classes where
  rank i j := p.rank i ((Equiv.swap (1 : Fin 5) 2) j)
  distinct i := by
    intro a b hab
    exact (Equiv.swap (1 : Fin 5) 2).injective ((p.distinct i) hab)

theorem swap_same_first (p : RankedPredictions n classes) (i : Fin n) :
    (swapOtherRanks p).rank i 0 = p.rank i 0 := by
  have h : (Equiv.swap (1 : Fin 5) 2) 0 = 0 := by decide
  simpa [swapOtherRanks, h]

/-- The supplied ranked tables differ, but their Top-1 counts and rates agree. -/
theorem synthetic_other_ranks_change :
    (swapOtherRanks (predictions 1 0)).rank 0 1 ≠ (predictions 1 0).rank 0 1 := by
  decide +kernel

theorem synthetic_same_top1 :
    errorCount evaluation (fun i => (predictions 1 0).rank i 0) =
      errorCount evaluation (fun i => (swapOtherRanks (predictions 1 0)).rank i 0) ∧
    rate evaluation (fun i => (predictions 1 0).rank i 0) =
      rate evaluation (fun i => (swapOtherRanks (predictions 1 0)).rank i 0) := by
  simp [swap_same_first]

theorem synthetic_count :
    errorCount evaluation (fun i => (predictions 1 0).rank i 0) = 1 := by
  decide +kernel

/-- The existing synthetic ranked quantity is preserved without adding ranks
to the new run interface. -/
theorem synthetic_projection :
    quantity (s := evaluation) (design := finalDesign) (grid := grid)
      meaning (projectRuns (s := evaluation) (design := finalDesign) (grid := grid)
        (by decide) [(⟨0, 0⟩, run)]) = some 25 := by
  calc
    _ = meaning.quantity [(⟨0, 0⟩, run)] :=
      projectRuns_quantity meaning [(⟨0, 0⟩, run)] (by decide) rfl rfl
    _ = some 25 := ReportedChecks.quantity_value

def syntheticRun : Run 4 6 2 3 where
  label := ⟨0, 0⟩
  method := .adamw
  coefficientConvention := .normalizedDecay
  predictions _ i := (predictions 1 0).rank i 0

theorem distinct_equal_prediction_tables :
    distinctExecutionIds [syntheticRun, { syntheticRun with label := ⟨1, 1⟩ }] := by
  simp [distinctExecutionIds, syntheticRun]

theorem two_equal_values_mean :
    seedMean [rate evaluation (syntheticRun.predictions (0, 0)),
      rate evaluation (({ syntheticRun with label := ⟨1, 1⟩ } : Run 4 6 2 3).predictions (0, 0))] =
      some (1 / 4) := by
  decide +kernel

theorem two_equal_tables_are_two_runs :
    quantity (s := evaluation) (design := finalDesign) (grid := grid)
      { meaning with seeds := .mean [0, 1] }
      [syntheticRun, { syntheticRun with label := ⟨1, 1⟩ }] = some 25 := by
  decide +kernel

/-- Three distinct executions with rates zero, zero and one retain all three
contributions in the new quantity. -/
theorem three_run_multiplicity :
    quantity (s := evaluation) (design := finalDesign) (grid := grid)
      { meaning with unit := .fraction, seeds := .mean [0, 1, 2] }
      (projectRuns (s := evaluation) (design := finalDesign) (grid := grid) (by decide)
        [(⟨10, 0⟩, experiment .adamw .normalizedDecay fun _ _ => 0),
         (⟨20, 1⟩, experiment .adamw .normalizedDecay fun _ _ => 0),
         (⟨30, 2⟩, experiment .adamw .normalizedDecay fun _ _ => 4)]) =
      some (1 / 3) := by
  calc
    _ = ({ meaning with unit := .fraction, seeds := .mean [0, 1, 2] } : MeasurementMeaning).quantity
      [(⟨10, 0⟩, experiment .adamw .normalizedDecay fun _ _ => 0),
       (⟨20, 1⟩, experiment .adamw .normalizedDecay fun _ _ => 0),
       (⟨30, 2⟩, experiment .adamw .normalizedDecay fun _ _ => 4)] :=
        projectRuns_quantity _ _ (by decide) rfl rfl
    _ = some (1 / 3) := ReportedChecks.repeated_outcome_multiplicity

/-- Opposite minimizing cells have individual minima zero, whereas the minimum
of their per-cell mean is one half. -/
theorem crossed_best_cells :
    quantity (s := evaluation) (design := finalDesign) (grid := grid) meaning
      (projectRuns (s := evaluation) (design := finalDesign) (grid := grid) (by decide)
        [(⟨10, 0⟩, experiment .adamw .normalizedDecay fun a _ => if a = 0 then 0 else 4)]) =
        some 0 ∧
    quantity (s := evaluation) (design := finalDesign) (grid := grid) meaning
      (projectRuns (s := evaluation) (design := finalDesign) (grid := grid) (by decide)
        [(⟨20, 1⟩, experiment .adamw .normalizedDecay fun a _ => if a = 0 then 4 else 0)]) =
        some 0 ∧
    quantity (s := evaluation) (design := finalDesign) (grid := grid)
      { meaning with unit := .fraction, seeds := .mean [0, 1] }
      (projectRuns (s := evaluation) (design := finalDesign) (grid := grid) (by decide)
        [(⟨10, 0⟩, experiment .adamw .normalizedDecay fun a _ => if a = 0 then 0 else 4),
         (⟨20, 1⟩, experiment .adamw .normalizedDecay fun a _ => if a = 0 then 4 else 0)]) =
        some (1 / 2) := by
  obtain ⟨ha, hb, hab⟩ := ReportedChecks.mean_before_minimum
  constructor
  · calc
      _ = meaning.quantity
        [(⟨10, 0⟩, experiment .adamw .normalizedDecay fun a _ => if a = 0 then 0 else 4)] :=
          projectRuns_quantity _ _ (by decide) rfl rfl
      _ = some 0 := ha
  constructor
  · calc
      _ = meaning.quantity
        [(⟨20, 1⟩, experiment .adamw .normalizedDecay fun a _ => if a = 0 then 4 else 0)] :=
          projectRuns_quantity _ _ (by decide) rfl rfl
      _ = some 0 := hb
  · calc
      _ = ({ meaning with unit := .fraction, seeds := .mean [0, 1] } : MeasurementMeaning).quantity
        [(⟨10, 0⟩, experiment .adamw .normalizedDecay fun a _ => if a = 0 then 0 else 4),
         (⟨20, 1⟩, experiment .adamw .normalizedDecay fun a _ => if a = 0 then 4 else 0)] :=
          projectRuns_quantity _ _ (by decide) rfl rfl
      _ = some (1 / 2) := hab

/-- The repeated execution identifier fails the dedicated identity check even
when two seed labels or prediction tables differ. -/
theorem duplicate_execution_rejected :
    quantity (s := evaluation) (design := finalDesign) (grid := grid)
      { meaning with seeds := .mean [0, 1] }
      [syntheticRun, { syntheticRun with label := ⟨0, 1⟩ }] = none := by
  apply quantity_none_of_repeated
  simp [distinctExecutionIds, syntheticRun]

theorem wrong_metric_rejected :
    quantity (s := evaluation) (design := finalDesign) (grid := grid)
      { meaning with metric := .top5 } [syntheticRun] = none := by
  apply quantity_none_of_not_accepts
  intro ha
  cases ha.1

theorem undeclared_rule_control_and_rejection :
    quantity (s := evaluation) (design := finalDesign) (grid := grid)
      { meaning with plan := { meaning.plan with rule := none } } [syntheticRun] = some 25 ∧
    quantity (s := evaluation) (design := bestDesign) (grid := grid)
      { meaning with plan := { meaning.plan with rule := none } } [syntheticRun] = none := by
  constructor
  · decide +kernel
  · apply quantity_none_of_not_accepts
    intro ha
    cases ha.2.1

theorem undeclared_eligibility_control_and_rejection :
    quantity (s := evaluation) (design := finalDesign) (grid := grid)
      { meaning with plan := { meaning.plan with eligible := none } } [syntheticRun] = some 25 ∧
    quantity (s := evaluation) (design := emptyDesign) (grid := grid)
      { meaning with plan := { meaning.plan with eligible := none } } [syntheticRun] = none := by
  constructor
  · decide +kernel
  · apply quantity_none_of_empty_eligible
    rfl

/-- This synthetic curve's eligible indices are zero and two. The last index,
three, is excluded from endpoint selection. -/
def varyingCheckpointDesign : Design .epochs 4 :=
  { finalDesign with plan := { finalDesign.plan with eligible := {0, 2} } }

/-- Synthetic error counts at indices zero, two and three are zero, two and
four respectively. Final-eligible selection differs from last-checkpoint and
minimum-error selection. -/
def varyingCheckpoints : Experiment evaluation varyingCheckpointDesign grid :=
  ⟨.adamw, .normalizedDecay, fun _ _ =>
    ⟨fun i => if i = 0 then predictions 0 0 else
      if i = 2 then predictions 2 0 else predictions 4 0⟩⟩

theorem varying_checkpoint_projection :
    varyingCheckpointDesign.plan.eligible = {0, 2} ∧
    finalCheckpoint (design := varyingCheckpointDesign) (by decide) = (2 : Fin 4) ∧
    (varyingCheckpoints.curves 0 0).rate .top1 0 = 0 ∧
    (varyingCheckpoints.curves 0 0).rate .top1 2 = 1 / 2 ∧
    (varyingCheckpoints.curves 0 0).rate .top1 3 = 1 ∧
    errorCount evaluation
      ((projectRun (s := evaluation) (design := varyingCheckpointDesign) (grid := grid)
        (by decide) (⟨0, 0⟩, varyingCheckpoints)).predictions (0, 0)) = 2 ∧
    rate evaluation
      ((projectRun (s := evaluation) (design := varyingCheckpointDesign) (grid := grid)
        (by decide) (⟨0, 0⟩, varyingCheckpoints)).predictions (0, 0)) = 1 / 2 ∧
    (varyingCheckpoints.curves 0 0).rate .top1 0 <
      rate evaluation
        ((projectRun (s := evaluation) (design := varyingCheckpointDesign) (grid := grid)
          (by decide) (⟨0, 0⟩, varyingCheckpoints)).predictions (0, 0)) ∧
    rate evaluation
      ((projectRun (s := evaluation) (design := varyingCheckpointDesign) (grid := grid)
        (by decide) (⟨0, 0⟩, varyingCheckpoints)).predictions (0, 0)) <
      (varyingCheckpoints.curves 0 0).rate .top1 3 := by
  decide +kernel

theorem empty_cells_rejected :
    quantity (s := evaluation) (design := finalDesign) (grid := grid)
      { meaning with domain := .rateEq (1 / 3) } [syntheticRun] = none := by
  apply quantity_none_of_empty_cells
  decide +kernel

#check AdamW.Execution.Top1FinalMeasurement.projectedQuantity_eq_ranked
#check AdamW.Execution.Top1FinalMeasurement.figure2_projected
#print axioms AdamW.Execution.Top1FinalMeasurement.projectedQuantity_eq_ranked
#print axioms AdamW.Execution.Top1FinalMeasurement.figure2_projected

end AdamW.Execution.Top1FinalMeasurementChecks
