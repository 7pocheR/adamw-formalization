import AdamW.EmpiricalPairedSelection
import AdamW.EmpiricalLossExperimentChecks

/-! Original synthetic records with unequal test batches of sizes seven and
one. Moving one error between those batches preserves exact error but changes
rounded percent arithmetic. No ranking or scalar is replaced after import. -/

namespace AdamW.EmpiricalPairedSelection.Checks

open EmpiricalTensor ExperimentComparisons ExperimentDesign MatchedLoss
open EmpiricalBatches.Checks (integerVector rankMatrix)
open EmpiricalScoredBatches.Checks (scoreMatrix)
open MetricArithmetic

def expected : EvaluationSet 8 6 where
  nonempty := by decide
  exampleId i := if i = 0 then "e0" else if i = 1 then "e1" else if i = 2 then "e2"
    else if i = 3 then "e3" else if i = 4 then "e4" else if i = 5 then "e5"
    else if i = 6 then "e6" else "e7"
  uniqueIds := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  target _ := 0

def sizes (b : Fin 2) : Nat := if b = 0 then 7 else 1
def indices (b : Fin 2) : Tensor :=
  integerVector .int64 (if b = 0 then [1, 2, 3, 4, 5, 6, 7] else [8])
def identifiers (b : Fin 2) : List String :=
  if b = 0 then ["e0", "e1", "e2", "e3", "e4", "e5", "e6"] else ["e7"]
def targets (b : Fin 2) : Tensor := integerVector .int32 (List.replicate (sizes b) 1)
def scores (b : Fin 2) : Tensor := scoreMatrix (sizes b) (List.replicate (sizes b * 6) 0)
def hit : List Nat := [1, 2, 3, 4, 5]
def miss : List Nat := [2, 3, 4, 5, 6]
def ranks (lateError : Bool) (b : Fin 2) : Tensor :=
  if b = 0 then rankMatrix 7 ((if lateError then hit else miss) ++ (List.replicate 6 hit).flatten)
  else rankMatrix 1 (if lateError then miss else hit)

def inputs (lateError : Bool) : List BatchInput :=
  if lateError then [⟨7, 7, by decide, by decide⟩, ⟨1, 0, by decide, by decide⟩]
  else [⟨7, 6, by decide, by decide⟩, ⟨1, 1, by decide, by decide⟩]

def capture (lateError : Bool) (epoch : Nat) : EmpiricalSelection.Capture 2 where
  epoch := epoch
  sizes := sizes
  identifiers := identifiers
  indices := indices
  targets := targets
  ranks := ranks lateError
  scores := scores
  words _ := CheckpointScan.Checks.modelWords initial (inputs lateError)
  final _ := replayFinal (inputs lateError)

def trainSizes : ObservationIndex 1 2 2 → Fin 2 → Nat :=
  fun _ => EmpiricalLoss.Checks.sizes

def raw (byEpoch : Bool) (i : ObservationIndex 1 2 2) : EmpiricalLossExperiment.RawObservation 2 2 where
  rateIndex := i.1.val
  decayIndex := i.2.1.val
  training b :=
    let entry := EmpiricalLoss.Checks.entries b
    { entry with payload := entry.payload.map fun batch =>
      { batch with epoch := 21 + i.2.2.val, epochWord := nat64 (21 + i.2.2.val) } }
  lossWords := EmpiricalLoss.Checks.trace
  lossFinal := EmpiricalLoss.Checks.finalWord
  test := capture (if byEpoch then decide (i.2.2 = 1) else decide (i.2.1 = 1)) (21 + i.2.2.val)

def entries (byEpoch : Bool) (i : ObservationIndex 1 2 2) :
    ResultEntry (EmpiricalLossExperiment.RawObservation 2 2) := ⟨.complete, some (raw byEpoch i)⟩

def design (rule : EndpointRule) : Design .epochs 2 :=
  { EmpiricalLossExperiment.Checks.design with rule := rule }

def imported (byEpoch : Bool) (rule : EndpointRule) :=
  importSelected expected 21 (design rule) EmpiricalLossExperiment.Checks.grid
    trainSizes .adamw .normalizedDecay (entries byEpoch)

/-- Small certified projections let subsequent tests reuse checked values
without unfolding the full original tensor pipeline at each comparison. -/
def numerical (lateError : Bool) : Rat :=
  (BinaryFloat.toRat (replayFinal (inputs lateError))).get (by
    cases lateError <;> decide +kernel)

def compactMetric (lateError : Bool) : MetricArithmetic.Result :=
  ⟨replayFinal (inputs lateError), numerical lateError, 25 / 2, numerical lateError - 25 / 2⟩

def earlyFinal : Scalar := BinaryFloat.ofFields BinaryFloat.binary64 .positive
  1026 (9 * 2 ^ 48 + 2) (by decide) (by decide)
def lateFinal : Scalar := BinaryFloat.ofFields BinaryFloat.binary64 .positive
  1026 (9 * 2 ^ 48) (by decide) (by decide)

theorem final_word_late : replayFinal (inputs true) = lateFinal := by decide +kernel
theorem final_word_early : replayFinal (inputs false) = earlyFinal := by decide +kernel

theorem numerical_values (lateError : Bool) :
    numerical lateError = if lateError then 25 / 2 else 25 / 2 + 1 / (2 ^ 48 : Rat) := by
  cases lateError
  · simp only [numerical, final_word_early]
    decide +kernel
  · simp only [numerical, final_word_late]
    decide +kernel

theorem numerical_difference : numerical true = 25 / 2 ∧ numerical true < numerical false := by
  rw [numerical_values, numerical_values]
  decide +kernel

theorem metric_compact (lateError : Bool) (epoch : Nat) (metric : ClassificationMetric) :
    (capture lateError epoch).metric expected metric = some (compactMetric lateError) := by
  change (capture lateError 0).metric expected metric = some (compactMetric lateError)
  cases lateError <;> cases metric <;> decide +kernel

def compactMetricDirect (lateError : Bool) : MetricArithmetic.Result :=
  let value : Rat := if lateError then 25 / 2 else 25 / 2 + 1 / (2 ^ 48 : Rat)
  ⟨replayFinal (inputs lateError), value, 25 / 2, value - 25 / 2⟩

theorem metric_direct (lateError : Bool) (epoch : Nat) (metric : ClassificationMetric) :
    (capture lateError epoch).metric expected metric = some (compactMetricDirect lateError) := by
  rw [metric_compact lateError epoch metric]
  simp only [compactMetric, compactMetricDirect, numerical_values]

def compactPredictions (lateError : Bool) : RankedPredictions 8 6 :=
  ((capture lateError 0).observation expected).get (by cases lateError <;> decide +kernel)

theorem predictions_compact (lateError : Bool) (epoch : Nat) :
    (capture lateError epoch).observation expected = some (compactPredictions lateError) := by
  change (capture lateError 0).observation expected = some (compactPredictions lateError)
  exact (Option.some_get _).symm

def compactTest (lateError : Bool) (epoch : Nat) : EmpiricalSelection.Pair 8 6 :=
  ⟨compactPredictions lateError, compactMetricDirect lateError, compactMetricDirect lateError⟩

theorem test_compact (lateError : Bool) (epoch : Nat) :
    EmpiricalSelection.projectPair expected (capture lateError epoch) =
      some (compactTest lateError epoch) := by
  unfold EmpiricalSelection.projectPair
  rw [predictions_compact lateError epoch, metric_direct lateError epoch .top1,
    metric_direct lateError epoch .top5]
  rfl

def compactTraining (byEpoch : Bool) (i : ObservationIndex 1 2 2) :
    EmpiricalLoss.Projected 2 :=
  (EmpiricalLoss.projectEpoch (21 + i.2.2.val) (trainSizes i) (raw false i).training
    (raw false i).lossWords (raw false i).lossFinal).get (by
      rcases i with ⟨a, d, k⟩
      fin_cases a <;> fin_cases d <;> fin_cases k <;> decide +kernel)

def compactPair (byEpoch : Bool) (i : ObservationIndex 1 2 2) :
    EmpiricalLossExperiment.Paired 8 6 2 :=
  ⟨compactTraining byEpoch i,
    compactTest (if byEpoch then decide (i.2.2 = 1) else decide (i.2.1 = 1))
      (21 + i.2.2.val)⟩

theorem entry_compact (byEpoch : Bool) (i : ObservationIndex 1 2 2) :
    EmpiricalLossExperiment.projectEntry expected i.1.val i.2.1.val
      (21 + i.2.2.val) (trainSizes i) (entries byEpoch i) =
      some (compactPair byEpoch i) := by
  have train : EmpiricalLoss.projectEpoch (21 + i.2.2.val) (trainSizes i)
      (raw byEpoch i).training (raw byEpoch i).lossWords (raw byEpoch i).lossFinal =
      some (compactTraining byEpoch i) := (Option.some_get _).symm
  have coordinates : (raw byEpoch i).rateIndex = i.1.val ∧
      (raw byEpoch i).decayIndex = i.2.1.val ∧
      (raw byEpoch i).test.epoch = 21 + i.2.2.val := ⟨rfl, rfl, rfl⟩
  have test : EmpiricalSelection.projectPair expected (raw byEpoch i).test =
      some (compactPair byEpoch i).test :=
    test_compact (if byEpoch then decide (i.2.2 = 1) else decide (i.2.1 = 1))
      (21 + i.2.2.val)
  simp only [EmpiricalLossExperiment.projectEntry, entries,
    ResultEntry.acceptedValue, if_pos rfl, if_pos True.intro, Option.bind_some,
    EmpiricalLossExperiment.projectObservation, if_pos coordinates, train, test]
  rfl

theorem pairs_compact (byEpoch : Bool) :
    projectPairs expected 21 trainSizes (entries byEpoch) = some (compactPair byEpoch) := by
  have checked : complete (pairEntries expected 21 trainSizes (entries byEpoch)) = true := by
    apply (complete_iff _).mpr
    intro i
    simp only [pairEntries, ResultEntry.acceptedValue, entries, if_pos rfl]
    change (EmpiricalLossExperiment.projectEntry expected i.1.val i.2.1.val
      (21 + i.2.2.val) (trainSizes i) (entries byEpoch i)).isSome = true
    rw [entry_compact]
    rfl
  rw [projectPairs, dif_pos checked]
  congr 1
  funext i
  have preserved := (extract_preserves
    (pairEntries expected 21 trainSizes (entries byEpoch)) checked i).2
  exact Option.some.inj (preserved.symm.trans (entry_compact byEpoch i))

def importedExperiment (byEpoch : Bool) (rule : EndpointRule) :=
  EmpiricalLossExperiment.importExperiment expected 21 (design rule)
    EmpiricalLossExperiment.Checks.grid trainSizes .adamw .normalizedDecay
    (entries byEpoch)

private theorem imported_budgets (rule : EndpointRule) :
    ∀ i : Fin 2, (design rule).plan.budget i = ((21 + i.val : Nat) : Rat) := by
  intro i
  show EmpiricalSelection.Checks.plan.budget i = ((21 + i.val : Nat) : Rat)
  fin_cases i <;> decide +kernel

private theorem projected_compact (byEpoch : Bool) :
    EmpiricalLossExperiment.projectedEntries expected 21 trainSizes (entries byEpoch) =
      fun i => ⟨.complete, some (compactPair byEpoch i).observation⟩ := by
  funext i
  unfold EmpiricalLossExperiment.projectedEntries
  rw [entry_compact]
  rfl

private theorem compact_accepted (byEpoch : Bool) :
    acceptsEntries (fun i => List.ofFn (trainSizes i))
      (fun i : ObservationIndex 1 2 2 => (⟨.complete, some (compactPair byEpoch i).observation⟩ :
        ResultEntry (CheckpointObservation 8 6))) = true := by
  cases byEpoch <;> decide +kernel

private theorem projected_accepted (byEpoch : Bool) :
    acceptsEntries (fun i => List.ofFn (trainSizes i))
      (EmpiricalLossExperiment.projectedEntries expected 21 trainSizes (entries byEpoch)) = true := by
  rw [projected_compact byEpoch]
  exact compact_accepted byEpoch

private theorem imported_eq (byEpoch : Bool) (rule : EndpointRule) :
    importedExperiment byEpoch rule = some (LossExperiment.ofEntries .adamw .normalizedDecay
      (EmpiricalLossExperiment.projectedEntries expected 21 trainSizes (entries byEpoch))
      (projected_accepted byEpoch)) := by
  unfold importedExperiment EmpiricalLossExperiment.importExperiment
  rw [if_pos (imported_budgets rule)]
  exact (LossExperiment.importEntries_eq_some_iff _ _ _ _).mpr ⟨projected_accepted byEpoch, rfl⟩

theorem complete_final_false : (importedExperiment false .finalEligible).isSome = true := by
  rw [imported_eq]
  rfl
theorem complete_final_true : (importedExperiment true .finalEligible).isSome = true := by
  rw [imported_eq]
  rfl
theorem complete_best1_false : (importedExperiment false (.earliestBest .top1)).isSome = true := by
  rw [imported_eq]
  rfl
theorem complete_best1_true : (importedExperiment true (.earliestBest .top1)).isSome = true := by
  rw [imported_eq]
  rfl
theorem complete_best5_false : (importedExperiment false (.earliestBest .top5)).isSome = true := by
  rw [imported_eq]
  rfl
theorem complete_best5_true : (importedExperiment true (.earliestBest .top5)).isSome = true := by
  rw [imported_eq]
  rfl

theorem complete_experiment (byEpoch : Bool) (rule : EndpointRule) :
    (importedExperiment byEpoch rule).isSome = true := by
  cases byEpoch
  · cases rule with
    | finalEligible => exact complete_final_false
    | earliestBest metric =>
        cases metric
        · exact complete_best1_false
        · exact complete_best5_false
  · cases rule with
    | finalEligible => exact complete_final_true
    | earliestBest metric =>
        cases metric
        · exact complete_best1_true
        · exact complete_best5_true

def compactSelected (byEpoch : Bool) (rule : EndpointRule) :
    Selected expected (design rule) EmpiricalLossExperiment.Checks.grid trainSizes :=
  ⟨(importedExperiment byEpoch rule).get (complete_experiment byEpoch rule),
    compactPair byEpoch, by
      change (Finset.univ : Finset (Fin 2)).Nonempty
      decide⟩

theorem imported_compact (byEpoch : Bool) (rule : EndpointRule) :
    imported byEpoch rule = some (compactSelected byEpoch rule) := by
  have experiment : EmpiricalLossExperiment.importExperiment expected 21 (design rule)
      EmpiricalLossExperiment.Checks.grid trainSizes .adamw .normalizedDecay
      (entries byEpoch) = some (compactSelected byEpoch rule).experiment :=
    (Option.some_get _).symm
  simp only [imported, importSelected, experiment, pairs_compact]
  rfl

private theorem ofEntries_congr {des : Design .epochs 2}
    {e e' : ObservationIndex 1 2 2 → ResultEntry (CheckpointObservation 8 6)} (same : e = e')
    (h : acceptsEntries (fun i => List.ofFn (trainSizes i)) e = true)
    (h' : acceptsEntries (fun i => List.ofFn (trainSizes i)) e' = true) :
    LossExperiment.ofEntries (s := expected) (design := des) (grid := EmpiricalLossExperiment.Checks.grid)
      .adamw .normalizedDecay e h = LossExperiment.ofEntries .adamw .normalizedDecay e' h' := by
  subst same
  rfl

private theorem experiment_compact (byEpoch : Bool) (rule : EndpointRule) :
    (compactSelected byEpoch rule).experiment =
      LossExperiment.ofEntries .adamw .normalizedDecay
        (fun i => ⟨.complete, some (compactPair byEpoch i).observation⟩) (compact_accepted byEpoch) :=
  (Option.some.inj ((Option.some_get (complete_experiment byEpoch rule)).trans
    (imported_eq byEpoch rule))).trans (ofEntries_congr (projected_compact byEpoch) _ _)

theorem compact_configurations :
    (compactSelected false .finalEligible).configurations .top1 = {(0, 1)} := by
  decide +kernel

theorem compact_exact_configuration_card :
    (selectedSide (compactSelected false .finalEligible).experiment
      (compactSelected false .finalEligible).eligible .top1).configurations.card = 2 := by
  rw [experiment_compact]
  decide +kernel

theorem compact_final_report_values :
    (((compactSelected false .finalEligible).report .top1 (0, 0)).exact,
      ((compactSelected false .finalEligible).report .top1 (0, 1)).exact,
      decide (((compactSelected false .finalEligible).report .top1 (0, 1)).value <
        ((compactSelected false .finalEligible).report .top1 (0, 0)).value),
      ((compactSelected false .finalEligible).endpoint (0, 0)).val) =
      (25 / 2, 25 / 2, true, 1) := by
  decide +kernel

/-- Exact rates tie over configurations; rounded source values select the
configuration whose single error occurred in the singleton batch. -/
theorem rounded_configuration_differs_from_exact :
    ((imported false .finalEligible).map fun selected =>
      ((selected.configurations .top1).card,
        decide ((0, 1) ∈ selected.configurations .top1),
        (selectedSide selected.experiment selected.eligible .top1).configurations.card,
        (selected.report .top1 (0, 0)).exact,
        (selected.report .top1 (0, 1)).exact,
        decide ((selected.report .top1 (0, 1)).value < (selected.report .top1 (0, 0)).value),
        (selected.endpoint (0, 0)).val)) = some (1, true, 2, 25 / 2, 25 / 2, true, 1) := by
  rw [imported_compact]
  simp only [Option.map_some]
  apply congrArg some
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext compact_exact_configuration_card
    compact_final_report_values))
  · rw [compact_configurations]
    rfl
  · rw [compact_configurations]
    decide +kernel

/-- Strict best-top1 selection uses the later rounded improvement, while the
exact-count policy retains the first tied epoch. -/
theorem rounded_checkpoint_differs_from_exact :
    ((imported true (.earliestBest .top1)).map fun selected =>
      ((selected.endpoint (0, 0)).val,
        (selected.experiment.toExperiment.checkpoint selected.eligible 0 0).val,
        (selected.report .top5 (0, 0)).value,
        (selected.configurations .top1).card)) = some (1, 0, 25 / 2, 2) := by
  rw [imported_compact]
  simp only [Option.map_some]
  rw [experiment_compact]
  decide +kernel

theorem rounded_selected_curves_remain_available :
    ((imported false .finalEligible).bind fun selected =>
      (checkedRoundedMatchedPairs (selected.side .top1) (selected.side .top5)
        selected.lossRead selected.lossRead 0).map Finset.card) = some 4 := by
  rw [imported_compact]
  simp only [Option.bind_some]
  decide +kernel

theorem original_failed_outer_entry_rejected :
    (importSelected expected 21 (design .finalEligible) EmpiricalLossExperiment.Checks.grid
      trainSizes .adamw .normalizedDecay (fun i =>
        if i = (0, 0, 0) then ⟨.failed, some (raw false i)⟩ else entries false i)).isNone = true := by
  decide +kernel

end AdamW.EmpiricalPairedSelection.Checks
