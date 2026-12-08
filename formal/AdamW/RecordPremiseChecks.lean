import AdamW.RecordPremise
import AdamW.EmpiricalFirstCrossingChecks

/-!
Discriminating checks for the record-to-experiment premise. Every designated
description, measurement function and record table below is synthetic. None of
them is an AdamW measurement or a historical observation.
-/

namespace AdamW.RecordPremise.Checks

open ExperimentComparisons ExperimentDesign ExperimentEndpoints ExperimentSelection MatchedLoss
open ExperimentComparisons.Examples (evaluation predictions)
open ExperimentDesign.Examples (grid finalDesign)

/-! ## Prediction records -/

/-- Synthetic designated baseline description: Adam with an L2 coefficient on a
one-by-two grid with four checkpoints and the final-eligible endpoint rule. -/
def baselineDesignation : PredictionDesignation evaluation finalDesign (grid 1 2) :=
  ⟨.adam, .l2⟩

/-- Synthetic designated baseline predictions. -/
def baselineMeasure (i : Fin 1 × Fin 2 × Fin 4) : RankedPredictions 4 6 :=
  predictions (if i.2.1 = 0 then 3 else 2) 0

/-- Synthetic designated candidate description: AdamW with normalized decay on a
two-by-three grid. -/
def candidateDesignation : PredictionDesignation evaluation finalDesign (grid 2 3) :=
  ⟨.adamw, .normalizedDecay⟩

/-- Synthetic designated candidate predictions. -/
def candidateMeasure (i : Fin 2 × Fin 3 × Fin 4) : RankedPredictions 4 6 :=
  predictions (if i.1 = 0 then (if i.2.1 = 0 then 4 else if i.2.1 = 1 then 1 else 2)
    else (if i.2.1 = 2 then 1 else 3)) 0

/-- Supplied synthetic baseline records, written as a separate table. -/
def baselineRecords : PredictionRecords evaluation finalDesign (grid 1 2) where
  method := .adam
  convention := .l2
  entries i := ⟨.complete, some (predictions (if i.2.1 = 0 then 3 else 2) 0)⟩

/-- Supplied synthetic candidate records, written as a separate table. -/
def candidateRecords : PredictionRecords evaluation finalDesign (grid 2 3) where
  method := .adamw
  convention := .normalizedDecay
  entries i := ⟨.complete, some (predictions (if i.1 = 0 then
    (if i.2.1 = 0 then 4 else if i.2.1 = 1 then 1 else 2) else (if i.2.1 = 2 then 1 else 3)) 0)⟩

theorem baseline_premise : baselineRecords.Measures baselineDesignation baselineMeasure :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem candidate_premise : candidateRecords.Measures candidateDesignation candidateMeasure :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem baseline_complete : complete baselineRecords.entries = true :=
  PredictionRecords.complete_of_measures baseline_premise

theorem candidate_complete : complete candidateRecords.entries = true :=
  PredictionRecords.complete_of_measures candidate_premise

/-- The comparison computed on the supplied records by the existing importer and
best-value comparison. -/
theorem records_comparison :
    (bestComparison .top1 (baselineRecords.experiment baseline_complete)
        (candidateRecords.experiment candidate_complete)).map (·.difference) = some (-(1 / 4)) ∧
      (bestComparison .top1 (baselineRecords.experiment baseline_complete)
        (candidateRecords.experiment candidate_complete)).map (·.relative) =
        some (some (1 / 2)) ∧
      (bestComparison .top1 (baselineRecords.experiment baseline_complete)
        (candidateRecords.experiment candidate_complete)).map (fun result =>
          (result.baseline.witnesses, result.candidate.witnesses)) =
        some ({(0, 1)}, {(0, 1), (1, 2)}) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Nonvacuous transport: the comparison verified on the records is the
comparison of the synthetic designated experiment, with observed improvement of
the designated predictions at every pair of tied minimizing cells. -/
theorem transported_comparison :
    ∃ result, bestComparison .top1 (baselineDesignation.experiment baselineMeasure)
        (candidateDesignation.experiment candidateMeasure) = some result ∧
      result.difference = -(1 / 4) ∧ result.relative = some (1 / 2) ∧
      result.baseline.witnesses = {(0, 1)} ∧ result.candidate.witnesses = {(0, 1), (1, 2)} ∧
      ∀ ib ∈ result.baseline.witnesses, ∀ ic ∈ result.candidate.witnesses,
        ObservedImprovement .top1 evaluation
          (baselineMeasure (ib.1, ib.2, (result.baseline.endpoints ib).checkpoint))
          (candidateMeasure (ic.1, ic.2, (result.candidate.endpoints ic).checkpoint)) := by
  obtain ⟨result, computed⟩ : ∃ result, bestComparison .top1
      (baselineRecords.experiment baseline_complete)
      (candidateRecords.experiment candidate_complete) = some result :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  obtain ⟨mappedDifference, mappedRelative, mappedWitnesses⟩ := records_comparison
  rw [computed] at mappedDifference mappedRelative mappedWitnesses
  have difference : result.difference = -(1 / 4) := Option.some.inj mappedDifference
  have relative : result.relative = some (1 / 2) := Option.some.inj mappedRelative
  have witnesses : (result.baseline.witnesses, result.candidate.witnesses) =
      (({(0, 1)} : Finset (Fin 1 × Fin 2)), ({(0, 1), (1, 2)} : Finset (Fin 2 × Fin 3))) :=
    Option.some.inj mappedWitnesses
  have witnessesB : result.baseline.witnesses = {(0, 1)} := congrArg Prod.fst witnesses
  have witnessesC : result.candidate.witnesses = {(0, 1), (1, 2)} := congrArg Prod.snd witnesses
  have negative : result.difference < 0 := by
    rw [difference]
    norm_num
  obtain ⟨designated, observed⟩ := bestComparison_observed baseline_premise candidate_premise
    baseline_complete candidate_complete .top1 computed negative
  exact ⟨result, designated, difference, relative, witnessesB, witnessesC, observed⟩

/-- A second synthetic measurement function for the same designated baseline
description: no errors at any configuration and checkpoint. -/
def otherBaselineMeasure (_ : Fin 1 × Fin 2 × Fin 4) : RankedPredictions 4 6 :=
  predictions 0 0

/-- Without the premise the records do not determine the designated comparison:
the records give a negative difference, the designated experiment with the
second measurement function gives a positive one, and the premise fails for it. -/
theorem records_without_premise :
    (bestComparison .top1 (baselineRecords.experiment baseline_complete)
        (candidateRecords.experiment candidate_complete)).map (·.difference) =
        some (-(1 / 4)) ∧
      (bestComparison .top1 (baselineDesignation.experiment otherBaselineMeasure)
        (candidateDesignation.experiment candidateMeasure)).map (·.difference) = some (1 / 4) ∧
      ¬ baselineRecords.Measures baselineDesignation otherBaselineMeasure := by
  have recorded : (bestComparison .top1 (baselineRecords.experiment baseline_complete)
      (candidateRecords.experiment candidate_complete)).map (·.difference) =
      some (-(1 / 4)) := by
    decide +kernel
  have designated : (bestComparison .top1 (baselineDesignation.experiment otherBaselineMeasure)
      (candidateDesignation.experiment candidateMeasure)).map (·.difference) = some (1 / 4) := by
    decide +kernel
  refine ⟨recorded, designated, fun premise => ?_⟩
  have same := bestComparison_transport premise candidate_premise baseline_complete
    candidate_complete .top1
  rw [same, designated] at recorded
  have equal := Option.some.inj recorded
  norm_num at equal

/-- The premise alone implies no comparison: for the same designated
descriptions, records satisfying the premise for two measurement functions give
opposite signs of the designated best-value difference and different designated
minimizer sets. -/
theorem premise_fixes_no_comparison :
    baselineRecords.Measures baselineDesignation baselineMeasure ∧
      (baselineDesignation.records otherBaselineMeasure).Measures baselineDesignation
        otherBaselineMeasure ∧
      candidateRecords.Measures candidateDesignation candidateMeasure ∧
      (bestComparison .top1 (baselineDesignation.experiment baselineMeasure)
        (candidateDesignation.experiment candidateMeasure)).map (·.difference) =
        some (-(1 / 4)) ∧
      (bestComparison .top1 (baselineDesignation.experiment otherBaselineMeasure)
        (candidateDesignation.experiment candidateMeasure)).map (·.difference) = some (1 / 4) ∧
      ((baselineDesignation.experiment baselineMeasure).surface (by decide)).gridMinimizers .top1 =
        {(0, 1)} ∧
      ((baselineDesignation.experiment otherBaselineMeasure).surface (by decide)).gridMinimizers
        .top1 = {(0, 0), (0, 1)} := by
  refine ⟨baseline_premise, baselineDesignation.records_measures _, candidate_premise, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Records differing from the designated baseline in the checkpoint-zero entry
of configuration (0, 0). The final-eligible endpoint does not read that entry. -/
def oneCellRecords : PredictionRecords evaluation finalDesign (grid 1 2) :=
  { baselineRecords with entries := fun i =>
      if i = (0, 0, 0) then ⟨.complete, some (predictions 0 0)⟩ else baselineRecords.entries i }

theorem oneCell_complete : complete oneCellRecords.entries = true := by
  decide +kernel

theorem predictions_differ : predictions 0 0 ≠ predictions 3 0 := fun same =>
  absurd (congrArg (top1ErrorCount evaluation) same) (by decide +kernel)

/-- One differing cell excludes the premise even though the computed comparison
is unchanged: the premise concerns supplied values, not comparisons. -/
theorem one_cell_excludes_premise :
    ¬ oneCellRecords.Measures baselineDesignation baselineMeasure ∧
      (bestComparison .top1 (oneCellRecords.experiment oneCell_complete)
        (candidateRecords.experiment candidate_complete)).map (fun result =>
          (result.difference, result.baseline.witnesses)) =
      (bestComparison .top1 (baselineRecords.experiment baseline_complete)
        (candidateRecords.experiment candidate_complete)).map (fun result =>
          (result.difference, result.baseline.witnesses)) := by
  refine ⟨fun premise => not_supplies_of_payload (0, 0, 0) rfl predictions_differ
    premise.supplies, ?_⟩
  decide +kernel

/-- One missing payload. -/
def missingCellRecords : PredictionRecords evaluation finalDesign (grid 1 2) :=
  { baselineRecords with entries := fun i =>
      if i = (0, 0, 0) then ⟨.complete, none⟩ else baselineRecords.entries i }

/-- One failed status carrying the designated payload. -/
def failedCellRecords : PredictionRecords evaluation finalDesign (grid 1 2) :=
  { baselineRecords with entries := fun i =>
      if i = (0, 0, 0) then ⟨.failed, some (predictions 3 0)⟩ else baselineRecords.entries i }

/-- The designated values with a different declared method. -/
def otherMethodRecords : PredictionRecords evaluation finalDesign (grid 1 2) :=
  { baselineRecords with method := .adamw }

/-- A missing or failed entry at one cell excludes the premise for every
measurement function and is rejected by the importer; a different declared
method excludes the premise although the values agree. -/
theorem one_cell_status_or_field_excludes_premise :
    (∀ measure, ¬ missingCellRecords.Measures baselineDesignation measure) ∧
      complete missingCellRecords.entries = false ∧
      (∀ measure, ¬ failedCellRecords.Measures baselineDesignation measure) ∧
      complete failedCellRecords.entries = false ∧
      ¬ otherMethodRecords.Measures baselineDesignation baselineMeasure ∧
      complete otherMethodRecords.entries = true := by
  refine ⟨fun _ premise => not_supplies_of_missing (0, 0, 0) rfl premise.supplies, ?_,
    fun _ premise => not_supplies_of_status (0, 0, 0) (by decide) premise.supplies, ?_,
    fun premise => absurd premise.method (by decide), baseline_complete⟩
  · decide +kernel
  · decide +kernel

/-! ## Exact-count records -/

/-- Synthetic designated exact counts on three declared cells of four examples;
the second and third cells tie in top-1 errors. -/
def countsMeasure (i : Fin 3) : ClassificationCounts :=
  if i = 0 then ⟨4, 2, 1, by decide, by decide, by decide⟩
  else if i = 1 then ⟨4, 1, 0, by decide, by decide, by decide⟩
  else ⟨4, 1, 1, by decide, by decide, by decide⟩

/-- Supplied synthetic count records, written as a separate table. -/
def countsRecords (i : Fin 3) : ResultEntry ClassificationCounts :=
  ⟨.complete, some (if i = 0 then ⟨4, 2, 1, by decide, by decide, by decide⟩
    else if i = 1 then ⟨4, 1, 0, by decide, by decide, by decide⟩
    else ⟨4, 1, 1, by decide, by decide, by decide⟩)⟩

theorem counts_premise : SuppliesMeasurements countsRecords countsMeasure :=
  fun _ => ⟨rfl, rfl⟩

theorem counts_complete : complete countsRecords = true :=
  complete_of_supplies counts_premise

/-- The tied top-1 minimizer set and the minimum computed from the count records. -/
theorem records_counts :
    minimizers Finset.univ (fun i => (extract countsRecords counts_complete i).rate .top1) =
        {1, 2} ∧
      minimumValue Finset.univ (fun i => (extract countsRecords counts_complete i).rate .top1) =
        some (1 / 4) := by
  constructor <;> decide +kernel

/-- The tied top-1 minimizer set and the minimum computed from the count records
are the designated ones. -/
theorem transported_counts :
    minimizers Finset.univ (fun i => (countsMeasure i).rate .top1) = {1, 2} ∧
      minimumValue Finset.univ (fun i => (countsMeasure i).rate .top1) = some (1 / 4) := by
  obtain ⟨_, minimizersEq, minimumEq, _⟩ :=
    counts_transport counts_premise counts_complete .top1 Finset.univ
  exact ⟨minimizersEq.symm.trans records_counts.1, minimumEq.symm.trans records_counts.2⟩

/-! ## Loss records -/

open MatchedLoss.Examples (baselineDesign candidateDesign baselineEntries candidateEntries sizes)

/-- Synthetic designated baseline description for paired loss observations. -/
def lossBaselineDesignation : LossDesignation evaluation baselineDesign (grid 1 1) sizes :=
  ⟨.adam, .l2⟩

/-- Synthetic designated baseline batch losses and predictions. -/
def lossBaselineMeasure (i : ObservationIndex 1 1 2) : CheckpointObservation 4 6 :=
  ⟨if i.2.2 = 0 then [⟨2, 1 / 2⟩, ⟨1, 2⟩] else [⟨2, 2⟩, ⟨1, 2⟩],
    if i.2.2 = 0 then predictions 3 0 else predictions 1 1⟩

/-- Synthetic designated candidate description for paired loss observations. -/
def lossCandidateDesignation : LossDesignation evaluation candidateDesign (grid 2 1) sizes :=
  ⟨.adamw, .normalizedDecay⟩

/-- Synthetic designated candidate batch losses and predictions. -/
def lossCandidateMeasure (i : ObservationIndex 2 1 2) : CheckpointObservation 4 6 :=
  ⟨[⟨2, 5 / 4⟩, ⟨1, 5 / 4⟩], if i.1 = 0 then predictions 2 0 else predictions 4 0⟩

/-- The existing synthetic loss tables of the matched-loss examples, as records. -/
def lossBaselineRecords : LossRecords evaluation baselineDesign (grid 1 1) sizes :=
  ⟨.adam, .l2, baselineEntries⟩

def lossCandidateRecords : LossRecords evaluation candidateDesign (grid 2 1) sizes :=
  ⟨.adamw, .normalizedDecay, candidateEntries⟩

theorem loss_baseline_premise :
    lossBaselineRecords.Measures lossBaselineDesignation lossBaselineMeasure :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem loss_candidate_premise :
    lossCandidateRecords.Measures lossCandidateDesignation lossCandidateMeasure :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem loss_imported :
    lossBaselineRecords.imported.isSome = true ∧ lossCandidateRecords.imported.isSome = true := by
  constructor <;> decide +kernel

/-- The loss experiments returned by the existing importer for the records. -/
def lossBaselineImported := lossBaselineRecords.imported.get loss_imported.1

def lossCandidateImported := lossCandidateRecords.imported.get loss_imported.2

/-- The matched-loss query computed on the imported records. -/
theorem records_matched_loss :
    matchedPairs (selectedSide lossBaselineImported (by decide) .top1)
        (selectedSide lossCandidateImported (by decide) .top1) (1 / 4) =
        {((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 1))} ∧
      (pairReport (selectedSide lossBaselineImported (by decide) .top1)
        (selectedSide lossCandidateImported (by decide) .top1) .top1
        ((0, 0, 0), (0, 0, 0))).testDifference = -(1 / 4) := by
  constructor <;> decide +kernel

/-- Transported matched-loss query: the designated loss experiments, their
matching pairs, and observed improvement of the designated predictions at the
first matching pair. -/
theorem transported_matched_loss :
    ∃ (conformingB : Conforming sizes lossBaselineMeasure)
      (conformingC : Conforming sizes lossCandidateMeasure),
      lossBaselineRecords.imported =
          some (lossBaselineDesignation.experiment lossBaselineMeasure conformingB) ∧
        lossCandidateRecords.imported =
          some (lossCandidateDesignation.experiment lossCandidateMeasure conformingC) ∧
        matchedPairs
            (selectedSide (lossBaselineDesignation.experiment lossBaselineMeasure conformingB)
              (by decide) .top1)
            (selectedSide (lossCandidateDesignation.experiment lossCandidateMeasure conformingC)
              (by decide) .top1) (1 / 4) =
          {((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 1))} ∧
        ObservedImprovement .top1 evaluation (lossBaselineMeasure (0, 0, 0)).predictions
          (lossCandidateMeasure (0, 0, 0)).predictions := by
  have importedB : lossBaselineRecords.imported = some lossBaselineImported :=
    (Option.some_get _).symm
  have importedC : lossCandidateRecords.imported = some lossCandidateImported :=
    (Option.some_get _).symm
  obtain ⟨conformingB, conformingC, sameB, sameC, matched, _, _, _⟩ :=
    matchedPairs_transport loss_baseline_premise loss_candidate_premise importedB importedC
      (by decide) (by decide) .top1 .top1 .top1 (1 / 4) (by norm_num)
  obtain ⟨observed, _, _⟩ := pairReport_transport loss_baseline_premise loss_candidate_premise
    importedB importedC (by decide) (by decide) .top1 .top1 .top1 ((0, 0, 0), (0, 0, 0))
  refine ⟨conformingB, conformingC, sameB ▸ importedB, sameC ▸ importedC,
    matched.symm.trans records_matched_loss.1, observed.mp ?_⟩
  rw [records_matched_loss.2]
  norm_num

/-! ## Original records -/

open EmpiricalPairedComparison.Checks (originalInput)

/-- Synthetic designated description matching the synthetic original fixture. -/
def originalDesignation (rule : EndpointRule) :
    OriginalDesignation EmpiricalPairedSelection.Checks.expected 1 2 2 2 2 :=
  ⟨21, EmpiricalPairedSelection.Checks.design rule, EmpiricalLossExperiment.Checks.grid,
    EmpiricalPairedSelection.Checks.trainSizes, .adamw, .normalizedDecay⟩

theorem original_premise (byEpoch : Bool) (rule : EndpointRule) :
    OriginalMeasures (originalInput byEpoch rule) (originalDesignation rule)
      (EmpiricalPairedSelection.Checks.raw byEpoch) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Nonvacuous transport for original records: the first-crossing epoch ratio
verified on the synthetic records is the designated ratio. -/
theorem transported_original_ratio :
    (EmpiricalFirstCrossing.compareInputs
        ((originalDesignation (.earliestBest .top1)).input
          (EmpiricalPairedSelection.Checks.raw true))
        ((originalDesignation .finalEligible).input (EmpiricalPairedSelection.Checks.raw false))
        .top1 .top1 .top1 (25 / 2) (0, 0) (0, 1)).map EmpiricalFirstCrossing.Speedup.factor =
      some (22 / 21) := by
  rw [← firstCrossing_transport (original_premise true (.earliestBest .top1))
    (original_premise false .finalEligible)]
  exact EmpiricalFirstCrossing.Checks.original_epoch_ratio

/-- The designated ratio is the quotient of the designated absolute epochs, and
both attaining metrics read the designated original words at or below the
target. -/
theorem transported_original_ratio_designated :
    ∃ result, EmpiricalFirstCrossing.compareInputs
        ((originalDesignation (.earliestBest .top1)).input
          (EmpiricalPairedSelection.Checks.raw true))
        ((originalDesignation .finalEligible).input (EmpiricalPairedSelection.Checks.raw false))
        .top1 .top1 .top1 (25 / 2) (0, 0) (0, 1) = some result ∧
      result.factor = 22 / 21 ∧
      result.factor = ((21 + result.baseline.index.val : ℕ) : ℚ) /
        ((21 + result.candidate.index.val : ℕ) : ℚ) ∧
      result.baseline.metric.value ≤ 25 / 2 ∧ result.candidate.metric.value ≤ 25 / 2 ∧
      result.baseline.metric.originalWord =
        (EmpiricalPairedSelection.Checks.raw true (0, 0, result.baseline.index)).test.final .top1 ∧
      result.candidate.metric.originalWord =
        (EmpiricalPairedSelection.Checks.raw false (0, 1, result.candidate.index)).test.final
          .top1 := by
  obtain ⟨result, computed⟩ : ∃ result, EmpiricalFirstCrossing.compareInputs
      (originalInput true (.earliestBest .top1)) (originalInput false .finalEligible)
      .top1 .top1 .top1 (25 / 2) (0, 0) (0, 1) = some result := by
    have ratio := EmpiricalFirstCrossing.Checks.original_epoch_ratio
    cases found : EmpiricalFirstCrossing.compareInputs (originalInput true (.earliestBest .top1))
        (originalInput false .finalEligible) .top1 .top1 .top1 (25 / 2) (0, 0) (0, 1) with
    | none =>
      rw [found] at ratio
      cases ratio
    | some result => exact ⟨result, rfl⟩
  have factor : result.factor = 22 / 21 := by
    have ratio := EmpiricalFirstCrossing.Checks.original_epoch_ratio
    rw [computed] at ratio
    exact Option.some.inj ratio
  obtain ⟨designated, quotient, _, attainedB, attainedC, wordB, _, wordC, _⟩ :=
    firstCrossing_designated (original_premise true (.earliestBest .top1))
      (original_premise false .finalEligible) computed
  exact ⟨result, designated, factor, quotient, attainedB, attainedC, wordB, wordC⟩

/-- The premise alone fixes no first-crossing outcome: with one designated
description, the two synthetic measurement functions give different selected
configuration sets and different first crossings. -/
theorem original_premise_fixes_no_crossing :
    (EmpiricalFirstCrossing.query ((originalDesignation (.earliestBest .top1)).input
        (EmpiricalPairedSelection.Checks.raw true)) .top1 .top1 (25 / 2)).map (fun table =>
          ((table.lookup (0, 0)).map (fun hit => hit.index.val), table.configurations.card)) =
        some (some 1, 2) ∧
      (EmpiricalFirstCrossing.query ((originalDesignation (.earliestBest .top1)).input
        (EmpiricalPairedSelection.Checks.raw false)) .top1 .top1 (25 / 2)).map (fun table =>
          ((table.lookup (0, 0)).map (fun hit => hit.index.val), table.configurations.card)) =
        some (none, 1) := by
  constructor
  · rw [← original_transport (fun input => (EmpiricalFirstCrossing.query input .top1 .top1
        (25 / 2)).map (fun table =>
          ((table.lookup (0, 0)).map (fun hit => hit.index.val), table.configurations.card)))
      (original_premise true (.earliestBest .top1))]
    rw [EmpiricalFirstCrossing.Checks.original_query]
    simp only [Option.map_some]
    decide +kernel
  · rw [← original_transport (fun input => (EmpiricalFirstCrossing.query input .top1 .top1
        (25 / 2)).map (fun table =>
          ((table.lookup (0, 0)).map (fun hit => hit.index.val), table.configurations.card)))
      (original_premise false (.earliestBest .top1))]
    rw [EmpiricalFirstCrossing.Checks.original_query]
    simp only [Option.map_some]
    decide +kernel

/-- One missing original capture. -/
def originalMissingCell :
    EmpiricalPairedComparison.Input EmpiricalPairedSelection.Checks.expected 1 2 2 2 2 :=
  { originalInput false .finalEligible with entries := fun i =>
      if i = (0, 0, 0) then ⟨.complete, none⟩ else EmpiricalPairedSelection.Checks.entries false i }

/-- One failed original capture carrying the designated payload. -/
def originalFailedCell :
    EmpiricalPairedComparison.Input EmpiricalPairedSelection.Checks.expected 1 2 2 2 2 :=
  { originalInput false .finalEligible with entries := fun i =>
      if i = (0, 0, 0) then ⟨.failed, some (EmpiricalPairedSelection.Checks.raw false (0, 0, 0))⟩
      else EmpiricalPairedSelection.Checks.entries false i }

/-- The designated captures with a different declared first epoch. -/
def originalOtherStart :
    EmpiricalPairedComparison.Input EmpiricalPairedSelection.Checks.expected 1 2 2 2 2 :=
  { originalInput false .finalEligible with startEpoch := 20 }

/-- One missing or failed original capture excludes the premise for every
measurement function, and the missing capture is rejected by the query; a
different declared first epoch excludes the premise and is rejected by the
importer. -/
theorem original_one_cell_excludes_premise :
    (∀ measure, ¬ OriginalMeasures originalMissingCell (originalDesignation .finalEligible)
      measure) ∧
      EmpiricalFirstCrossing.query originalMissingCell .top1 .top1 100 = none ∧
      (∀ measure, ¬ OriginalMeasures originalFailedCell (originalDesignation .finalEligible)
        measure) ∧
      ¬ OriginalMeasures originalOtherStart (originalDesignation .finalEligible)
        (EmpiricalPairedSelection.Checks.raw false) ∧
      originalOtherStart.select = none := by
  refine ⟨fun _ premise => not_supplies_of_missing (0, 0, 0) (by decide +kernel) premise.supplies,
    EmpiricalFirstCrossing.query_rejects_missing _ _ _ _ (0, 0, 0) (by decide +kernel),
    fun _ premise => not_supplies_of_status (0, 0, 0) (by decide +kernel) premise.supplies,
    fun premise => absurd premise.startEpoch (by decide), ?_⟩
  decide +kernel

/-! ## Decomposition, the exact-count premise and changed rounded words -/

/-- An instance discharges the completeness check and the declared fields by
computation; its remaining hypothesis is the payload identification, which holds
here by construction of the synthetic records. -/
theorem baseline_premise_by_computation :
    baselineRecords.Measures baselineDesignation baselineMeasure :=
  ⟨rfl, rfl, (suppliesMeasurements_iff_payloads_complete _ _).mpr
    ⟨fun _ => rfl, by decide +kernel⟩⟩

/-- The synthetic exact-count records satisfy the named exact-count premise. -/
theorem counts_named_premise : CountsMeasures countsRecords countsMeasure :=
  (countsMeasures_iff _ _).mpr counts_premise

/-- The records differing in one cell satisfy the premise for the predictions
read off them, but not for the designated baseline predictions: the content of
a premise instance is the identification of the measurement function. -/
theorem oneCell_measures_read_off :
    oneCellRecords.Measures baselineDesignation (extract oneCellRecords.entries oneCell_complete) ∧
      ¬ oneCellRecords.Measures baselineDesignation baselineMeasure :=
  ⟨PredictionRecords.measures_of_complete oneCellRecords oneCell_complete,
    one_cell_excludes_premise.1⟩

/-- The synthetic designated capture at configuration (0, 0) and checkpoint 0
with its final rounded top-1 metric word replaced by another binary64 word; its
tensors, training words and top-5 word are unchanged. -/
def changedWordCapture : EmpiricalLossExperiment.RawObservation 2 2 :=
  let old := EmpiricalPairedSelection.Checks.raw false (0, 0, 0)
  { old with test := { old.test with final := fun metric =>
      if metric = .top1 then EmpiricalPairedSelection.Checks.lateFinal else old.test.final metric } }

/-- Original records equal to the synthetic designated captures except for that
one word. -/
def originalChangedWord :
    EmpiricalPairedComparison.Input EmpiricalPairedSelection.Checks.expected 1 2 2 2 2 :=
  { originalInput false .finalEligible with entries := fun i =>
      if i = (0, 0, 0) then ⟨.complete, some changedWordCapture⟩
      else EmpiricalPairedSelection.Checks.entries false i }

theorem changed_word_differs :
    changedWordCapture ≠ EmpiricalPairedSelection.Checks.raw false (0, 0, 0) := fun same =>
  absurd (congrArg (fun raw : EmpiricalLossExperiment.RawObservation 2 2 =>
    raw.test.final .top1) same) (by decide +kernel)

/-- One changed rounded word excludes the premise, and the importer's replay check
rejects the capture whose final word disagrees with its own inputs. -/
theorem original_changed_word_excludes_premise :
    ¬ OriginalMeasures originalChangedWord (originalDesignation .finalEligible)
        (EmpiricalPairedSelection.Checks.raw false) ∧
      originalChangedWord.select = none :=
  ⟨fun premise => not_supplies_of_payload (0, 0, 0) rfl changed_word_differs premise.supplies,
    by decide +kernel⟩

end AdamW.RecordPremise.Checks
