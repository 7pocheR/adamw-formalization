import AdamW.EmpiricalRoundedCoordinates
import AdamW.EmpiricalRoundedSlicesChecks

/-! Synthetic complete original-input coordinate queries. Test captures use
eight examples in batches of seven and one. All scores are tied, with supplied
valid rankings. These inputs are mathematical fixtures, not paper measurements.
Projection proofs are shared before any finite coordinate calculation. -/

namespace AdamW.EmpiricalRoundedCoordinates.Checks

open ExperimentComparisons ExperimentDesign MatchedLoss MetricArithmetic
open EmpiricalPairedSelection.Checks (expected)

/-- One error in the large batch, all examples incorrect, or one error in
the singleton batch. The first and third have equal exact percentages. -/
inductive TestCase where
  | earlyError
  | allErrors
  | lateError
  deriving DecidableEq

def allErrorsInputs : List BatchInput :=
  [⟨7, 0, by decide, by decide⟩, ⟨1, 0, by decide, by decide⟩]

def allErrorsCapture (epoch : Nat) : EmpiricalSelection.Capture 2 :=
  { EmpiricalPairedSelection.Checks.capture false epoch with
    ranks := fun b => EmpiricalBatches.Checks.rankMatrix
      (EmpiricalPairedSelection.Checks.sizes b)
      ((List.replicate (EmpiricalPairedSelection.Checks.sizes b)
        EmpiricalPairedSelection.Checks.miss).flatten)
    words := fun _ => CheckpointScan.Checks.modelWords initial allErrorsInputs
    final := fun _ => replayFinal allErrorsInputs }

def allErrorsMetric : MetricArithmetic.Result :=
  ⟨replayFinal allErrorsInputs, 100, 100, 0⟩

theorem allErrors_metric (epoch : Nat) (metric : ClassificationMetric) :
    (allErrorsCapture epoch).metric expected metric = some allErrorsMetric := by
  change (allErrorsCapture 0).metric expected metric = some allErrorsMetric
  cases metric <;> decide +kernel

def allErrorsPredictions : RankedPredictions 8 6 :=
  ((allErrorsCapture 0).observation expected).get (by decide +kernel)

theorem allErrors_predictions (epoch : Nat) :
    (allErrorsCapture epoch).observation expected = some allErrorsPredictions := by
  change (allErrorsCapture 0).observation expected = some allErrorsPredictions
  exact (Option.some_get _).symm

def testCapture : TestCase → Nat → EmpiricalSelection.Capture 2
  | .earlyError, epoch => EmpiricalPairedSelection.Checks.capture false epoch
  | .allErrors, epoch => allErrorsCapture epoch
  | .lateError, epoch => EmpiricalPairedSelection.Checks.capture true epoch

def testPair : TestCase → Nat → EmpiricalSelection.Pair 8 6
  | .earlyError, epoch => EmpiricalPairedSelection.Checks.compactTest false epoch
  | .allErrors, _ => ⟨allErrorsPredictions, allErrorsMetric, allErrorsMetric⟩
  | .lateError, epoch => EmpiricalPairedSelection.Checks.compactTest true epoch

theorem test_projected (test : TestCase) (epoch : Nat) :
    EmpiricalSelection.projectPair expected (testCapture test epoch) =
      some (testPair test epoch) := by
  cases test with
  | earlyError => exact EmpiricalPairedSelection.Checks.test_compact false epoch
  | lateError => exact EmpiricalPairedSelection.Checks.test_compact true epoch
  | allErrors =>
      unfold testCapture EmpiricalSelection.projectPair
      rw [allErrors_predictions, allErrors_metric epoch .top1, allErrors_metric epoch .top5]
      rfl

def design : Design .epochs 2 :=
  EmpiricalPairedSelection.Checks.design (.earliestBest .top1)

def trainSizes : ObservationIndex 3 3 2 → Fin 2 → Nat :=
  fun _ => EmpiricalLoss.Checks.sizes

def raw (casesAt : ObservationIndex 3 3 2 → TestCase) (i : ObservationIndex 3 3 2) :
    EmpiricalLossExperiment.RawObservation 2 2 :=
  { EmpiricalPairedSelection.Checks.raw false (0, 0, i.2.2) with
    rateIndex := i.1.val
    decayIndex := i.2.1.val
    test := testCapture (casesAt i) (21 + i.2.2.val) }

def entries (casesAt : ObservationIndex 3 3 2 → TestCase) (i : ObservationIndex 3 3 2) :
    ResultEntry (EmpiricalLossExperiment.RawObservation 2 2) :=
  ⟨.complete, some (raw casesAt i)⟩

def input (casesAt : ObservationIndex 3 3 2 → TestCase) :
    EmpiricalPairedComparison.Input expected 3 3 2 2 2 where
  startEpoch := 21
  design := design
  grid := ExperimentDesign.Examples.grid 3 3
  sizes := trainSizes
  method := .adamw
  convention := .normalizedDecay
  entries := entries casesAt

def pair (casesAt : ObservationIndex 3 3 2 → TestCase) (i : ObservationIndex 3 3 2) :
    EmpiricalLossExperiment.Paired 8 6 2 :=
  ⟨EmpiricalPairedSelection.Checks.compactTraining false (0, 0, i.2.2),
    testPair (casesAt i) (21 + i.2.2.val)⟩

/-- Every cell and epoch is projected from its original payload. Only training
records already checked by the existing fixture are reused. -/
theorem entry_projected (casesAt : ObservationIndex 3 3 2 → TestCase)
    (i : ObservationIndex 3 3 2) :
    EmpiricalLossExperiment.projectEntry expected i.1.val i.2.1.val (21 + i.2.2.val)
      (trainSizes i) (entries casesAt i) = some (pair casesAt i) := by
  have training : EmpiricalLoss.projectEpoch (21 + i.2.2.val) (trainSizes i)
      (raw casesAt i).training (raw casesAt i).lossWords (raw casesAt i).lossFinal =
      some (pair casesAt i).training := (Option.some_get _).symm
  have epoch : (testCapture (casesAt i) (21 + i.2.2.val)).epoch = 21 + i.2.2.val := by
    cases (casesAt i) <;> rfl
  have coordinates : (raw casesAt i).rateIndex = i.1.val ∧
      (raw casesAt i).decayIndex = i.2.1.val ∧ (raw casesAt i).test.epoch = 21 + i.2.2.val :=
    ⟨rfl, rfl, epoch⟩
  have test : EmpiricalSelection.projectPair expected (raw casesAt i).test =
      some (pair casesAt i).test := test_projected (casesAt i) (21 + i.2.2.val)
  change EmpiricalLossExperiment.projectObservation expected i.1.val i.2.1.val
    (21 + i.2.2.val) (trainSizes i) (raw casesAt i) = some (pair casesAt i)
  rw [EmpiricalLossExperiment.projectObservation, if_pos coordinates, training]
  simp only [Bind.bind, Pure.pure, Option.bind]
  simp only [test, Bind.bind, Pure.pure, Option.bind]

theorem pairs_projected (casesAt : ObservationIndex 3 3 2 → TestCase) :
    EmpiricalPairedSelection.projectPairs expected 21 trainSizes (entries casesAt) =
      some (pair casesAt) := by
  have checked : complete
      (EmpiricalPairedSelection.pairEntries expected 21 trainSizes (entries casesAt)) = true := by
    apply (complete_iff _).mpr
    intro i
    simp only [EmpiricalPairedSelection.pairEntries, ResultEntry.acceptedValue,
      entries, if_pos rfl]
    change (EmpiricalLossExperiment.projectEntry expected i.1.val i.2.1.val
      (21 + i.2.2.val) (trainSizes i) (entries casesAt i)).isSome = true
    rw [entry_projected]
    rfl
  rw [EmpiricalPairedSelection.projectPairs, dif_pos checked]
  congr 1
  funext i
  have preserved := (extract_preserves
    (EmpiricalPairedSelection.pairEntries expected 21 trainSizes (entries casesAt)) checked i).2
  exact Option.some.inj (preserved.symm.trans (entry_projected casesAt i))

theorem training_valid (casesAt : ObservationIndex 3 3 2 → TestCase)
    (i : ObservationIndex 3 3 2) :
    (pair casesAt i).observation.batches.map BatchLoss.examples = List.ofFn (trainSizes i) ∧
      validBatches (pair casesAt i).observation.batches := by
  have oldImport := EmpiricalPairedSelection.Checks.imported_compact false .finalEligible
  have same := (EmpiricalPairedSelection.importSelected_sound _ _ _ _ _ _ _ _ _
    oldImport).2.2 (0, 0, i.2.2)
  change (EmpiricalPairedSelection.Checks.compactPair false (0, 0, i.2.2)).observation =
    (EmpiricalPairedSelection.Checks.compactSelected false .finalEligible).experiment.observations
      (0, 0, i.2.2) at same
  have batchesEq : (pair casesAt i).observation.batches =
      (EmpiricalPairedSelection.Checks.compactPair false (0, 0, i.2.2)).observation.batches := by
    simp only [pair, EmpiricalPairedSelection.Checks.compactPair,
      EmpiricalLossExperiment.Paired.observation]
  rw [batchesEq]
  simp only [same]
  exact ⟨(EmpiricalPairedSelection.Checks.compactSelected false .finalEligible).experiment.sizes_preserved _,
    (EmpiricalPairedSelection.Checks.compactSelected false .finalEligible).experiment.batches_valid _⟩

theorem all_entries_accepted (casesAt : ObservationIndex 3 3 2 → TestCase) :
    acceptsEntries (fun i => List.ofFn (trainSizes i))
      (EmpiricalLossExperiment.projectedEntries expected 21 trainSizes (entries casesAt)) = true := by
  apply (acceptsEntries_iff _).mpr
  intro i
  refine ⟨rfl, (pair casesAt i).observation, ?_, (training_valid casesAt i).1,
    (training_valid casesAt i).2⟩
  change (EmpiricalLossExperiment.projectEntry expected i.1.val i.2.1.val
    (21 + i.2.2.val) (trainSizes i) (entries casesAt i)).map
      EmpiricalLossExperiment.Paired.observation = some (pair casesAt i).observation
  rw [entry_projected]
  rfl

def experiment (casesAt : ObservationIndex 3 3 2 → TestCase) :
    LossExperiment expected design (input casesAt).grid (fun i => List.ofFn (trainSizes i)) :=
  LossExperiment.ofEntries .adamw .normalizedDecay
    (EmpiricalLossExperiment.projectedEntries expected 21 trainSizes (entries casesAt))
    (all_entries_accepted casesAt)

theorem experiment_imported (casesAt : ObservationIndex 3 3 2 → TestCase) :
    EmpiricalLossExperiment.importExperiment expected 21 design (input casesAt).grid trainSizes
      .adamw .normalizedDecay (entries casesAt) = some (experiment casesAt) := by
  have budgets : ∀ i : Fin 2, design.plan.budget i = ((21 + i.val : Nat) : Rat) := by
    intro i
    fin_cases i <;> decide
  rw [EmpiricalLossExperiment.importExperiment, if_pos budgets]
  exact (LossExperiment.importEntries_eq_some_iff _ _ _ _).mpr
    ⟨all_entries_accepted casesAt, rfl⟩

def selected (casesAt : ObservationIndex 3 3 2 → TestCase) :
    EmpiricalPairedSelection.Selected expected design (input casesAt).grid trainSizes :=
  ⟨experiment casesAt, pair casesAt, by
    change (Finset.univ : Finset (Fin 2)).Nonempty
    decide⟩

theorem input_selected (casesAt : ObservationIndex 3 3 2 → TestCase) :
    (input casesAt).select = some (selected casesAt) := by
  change EmpiricalPairedSelection.importSelected expected 21 design (input casesAt).grid
    trainSizes .adamw .normalizedDecay (entries casesAt) = some (selected casesAt)
  unfold EmpiricalPairedSelection.importSelected
  rw [experiment_imported]
  simp only [Bind.bind, Pure.pure, Option.bind]
  simp only [pairs_projected, Bind.bind, Pure.pure, Option.bind,
    dif_pos (selected casesAt).eligible, selected]

def query (casesAt : ObservationIndex 3 3 2 → TestCase)
    (A D : Finset (Fin 3)) : Query (input casesAt) .top1 :=
  ⟨⟨selected casesAt⟩, A, D, 0, 0⟩

theorem query_imported (casesAt : ObservationIndex 3 3 2 → TestCase) (A D : Finset (Fin 3)) :
    importQuery (input casesAt) .top1 A D 0 0 = some (query casesAt A D) := by
  simp only [importQuery, EmpiricalRoundedSlices.importSlices, input_selected,
    Option.map_some, query]
  rfl

/-- All nonbase single-axis cells are worse. Every joint alternative is a
rounded improvement. Cell (1,1) reaches its best value only at epoch 22. -/
def positiveCases (i : ObservationIndex 3 3 2) : TestCase :=
  if i.1 = 0 ∧ i.2.1 = 0 then .earlyError
  else if i.1 = 0 ∨ i.2.1 = 0 ∨ (i.1 = 1 ∧ i.2.1 = 1 ∧ i.2.2 = 0)
    then .allErrors else .lateError

def positive : Query (input positiveCases) .top1 := query positiveCases Finset.univ Finset.univ

theorem positive_imported : importQuery (input positiveCases) .top1 Finset.univ Finset.univ 0 0 =
    some positive := query_imported _ _ _

theorem positive_check : positive.check = true := by decide +kernel

theorem full_original_query_returns_true :
    checkInput (input positiveCases) .top1 Finset.univ Finset.univ 0 0 = some true := by
  rw [checkInput, positive_imported]
  exact congrArg some positive_check

theorem all_four_improving_pairs :
    positive.improvingJointPairs = {(1, 1), (1, 2), (2, 1), (2, 2)} := by decide +kernel

theorem all_four_tied_minimizers :
    positive.slices.selected.configurations .top1 = {(1, 1), (1, 2), (2, 1), (2, 2)} := by
  decide +kernel

theorem positive_full_axis_consequences :
    positive.slices.bestRates 0 = {0} ∧ positive.slices.bestDecays 0 = {0} ∧
      (0, 0) ∉ positive.slices.selected.configurations .top1 :=
  positive.full_axis_consequences positive_check rfl rfl

/-- This gives the selected index and actual budget of every cell, including
all tied improving pairs. Those pairs need not share the base's budget. -/
theorem all_selected_endpoints_and_budgets (a b : Fin 3) :
    ((positive.slices.selected.endpoint (a, b)).val, positive.budget (a, b)) =
      if a = 1 ∧ b = 1 then (1, (22 : Rat)) else (0, (21 : Rat)) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem improving_pairs_have_different_budgets :
    positive.jointBudgets (1, 1) = (22, 21) ∧
      positive.jointBudgets (1, 2) = (21, 21) := by decide +kernel

theorem original_selected_words :
    (positive.report (0, 0)).originalWord = EmpiricalPairedSelection.Checks.earlyFinal ∧
      (positive.report (1, 1)).originalWord = EmpiricalPairedSelection.Checks.lateFinal := by
  constructor <;> decide +kernel

/-- A passing full-coordinate rounded query does not imply strict exact-count
joint improvement. Here all four improvements become exact-count ties. -/
theorem rounded_improvements_are_exact_ties :
    ∀ cell ∈ positive.improvingJointPairs,
      positive.jointChanges cell = -(1 / (2 ^ 48 : Rat)) ∧
      positive.exactJointChanges cell = 0 ∧
      positive.discrepancyChanges cell = -(1 / (2 ^ 48 : Rat)) := by
  decide +kernel

theorem computed_correction_blocks_exact_improvement :
    ¬ positive.jointChanges (1, 1) < positive.discrepancyChanges (1, 1) ∧
      ¬ positive.exactJointChanges (1, 1) < 0 := by decide +kernel

theorem same_original_endpoints_transfer :
    positive.exactJointChanges (1, 1) < 0 ↔
      positive.jointChanges (1, 1) < positive.discrepancyChanges (1, 1) :=
  exact_joint_improvement_iff _ _ _ _ _ _ _ positive_imported (1, 1)

def omittedRateCases (i : ObservationIndex 3 3 2) : TestCase :=
  if i.1 = 2 ∧ i.2.1 = 0 then .lateError else positiveCases i

def restricted : Query (input omittedRateCases) .top1 := query omittedRateCases {0, 1} {0, 1}
def unrestricted : Query (input omittedRateCases) .top1 :=
  query omittedRateCases Finset.univ Finset.univ

theorem restricted_imported : importQuery (input omittedRateCases) .top1 {0, 1} {0, 1} 0 0 =
    some restricted := query_imported _ _ _

theorem unrestricted_imported :
    importQuery (input omittedRateCases) .top1 Finset.univ Finset.univ 0 0 =
      some unrestricted := query_imported _ _ _

/-- The omitted rate changes the full rate minimizer. The four-cell restricted
answer is true on this same accepted nine-cell input. -/
theorem omitted_axis_counterexample :
    restricted.check = true ∧ unrestricted.check = false ∧
      minimizers restricted.learningRates (fun a => restricted.error a 0) = {0} ∧
      restricted.slices.bestRates 0 = {2} ∧ unrestricted.rateChanges 2 < 0 := by
  decide +kernel

theorem empty_and_missing_base_queries :
    checkInput (input positiveCases) .top1 ∅ Finset.univ 0 0 = some false ∧
      checkInput (input positiveCases) .top1 Finset.univ ∅ 0 0 = some false ∧
      checkInput (input positiveCases) .top1 {0} Finset.univ 0 0 = some false ∧
      checkInput (input positiveCases) .top1 Finset.univ {0} 0 0 = some false ∧
      checkInput (input positiveCases) .top1 {1, 2} Finset.univ 0 0 = some false ∧
      checkInput (input positiveCases) .top1 Finset.univ {1, 2} 0 0 = some false := by
  simp only [checkInput, query_imported, Option.map_some]
  decide +kernel

def tiedCases (_ : ObservationIndex 3 3 2) : TestCase := .earlyError

theorem all_nine_ties_and_no_improvement :
    (importQuery (input tiedCases) .top1 Finset.univ Finset.univ 0 0).map (fun q =>
      (q.check, q.improvingJointPairs, q.slices.bestRates 0, q.slices.bestDecays 0,
        (q.slices.selected.configurations .top1).card)) =
      some (false, ∅, Finset.univ, Finset.univ, 9) := by
  rw [query_imported]
  decide +kernel

def noImprovementCases (i : ObservationIndex 3 3 2) : TestCase :=
  if (i.1 = 0 ∧ i.2.1 ≠ 0) ∨ (i.1 ≠ 0 ∧ i.2.1 = 0) then .allErrors else .earlyError

theorem strict_axes_without_joint_improvement :
    (importQuery (input noImprovementCases) .top1 Finset.univ Finset.univ 0 0).map (fun q =>
      (decide (∀ a ∈ q.rateAlternatives, 0 < q.rateChanges a),
        decide (∀ b ∈ q.decayAlternatives, 0 < q.decayChanges b),
        q.improvingJointPairs, q.check)) = some (true, true, ∅, false) := by
  rw [query_imported]
  decide +kernel

def singleTieCases (i : ObservationIndex 3 3 2) : TestCase :=
  if i.1 = 1 ∧ i.2.1 = 0 then .earlyError else positiveCases i

theorem single_axis_tie_rejects_despite_joint_improvement :
    (importQuery (input singleTieCases) .top1 Finset.univ Finset.univ 0 0).map (fun q =>
      (q.rateChanges 1, (q.improvingJointPairs).card, q.check)) = some (0, 4, false) := by
  rw [query_imported]
  decide +kernel

/-- This slot is outside the restricted rate domain, is not a minimizing
configuration, and is not that cell's selected endpoint. -/
theorem rejected_slot_is_nonwinning_and_nonselected :
    (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) ∧
      (2, 0) ∉ positive.slices.selected.configurations .top1 ∧
      positive.slices.selected.endpoint (2, 0) ≠ 1 := by decide +kernel

def missingNonwinner : EmpiricalPairedComparison.Input expected 3 3 2 2 2 :=
  { input positiveCases with entries := fun i =>
      if i = (2, 0, 1) then ⟨.complete, none⟩ else entries positiveCases i }

def failedNonwinner : EmpiricalPairedComparison.Input expected 3 3 2 2 2 :=
  { input positiveCases with entries := fun i =>
      if i = (2, 0, 1) then ⟨.failed, some (raw positiveCases i)⟩ else entries positiveCases i }

def malformedNonwinner : EmpiricalPairedComparison.Input expected 3 3 2 2 2 :=
  { input positiveCases with entries := fun i =>
      (if i = (2, 0, 1) then ⟨.complete, some { raw positiveCases i with rateIndex := 99 }⟩
      else entries positiveCases i) }

theorem missing_nonwinner_rejected :
    checkInput missingNonwinner .top1 {0, 1} {0, 1} 0 0 = none := by
  rw [checkInput, rejects_missing _ _ _ _ _ _ (2, 0, 1) (by rfl)]
  rfl

theorem failed_nonwinner_with_payload_rejected :
    checkInput failedNonwinner .top1 {0, 1} {0, 1} 0 0 = none := by
  rw [checkInput, rejects_failed _ _ _ _ _ _ (2, 0, 1) (by decide +kernel)]
  rfl

theorem malformed_nonwinner_with_complete_status_rejected :
    checkInput malformedNonwinner .top1 {0, 1} {0, 1} 0 0 = none := by
  have malformed : EmpiricalLossExperiment.projectEntry expected 2 0 22
      (trainSizes (2, 0, 1)) (malformedNonwinner.entries (2, 0, 1)) = none := by
    change EmpiricalLossExperiment.projectObservation expected 2 0 22 (trainSizes (2, 0, 1))
      { raw positiveCases (2, 0, 1) with rateIndex := 99 } = none
    unfold EmpiricalLossExperiment.projectObservation
    apply if_neg
    intro coordinates
    have impossible : (99 : Nat) = 2 := coordinates.1
    omega
  rw [checkInput, rejects_malformed _ _ _ _ _ _ (2, 0, 1) malformed]
  rfl

def noEligible : EmpiricalPairedComparison.Input expected 3 3 2 2 2 :=
  { input positiveCases with design := { design with plan := { design.plan with eligible := ∅ } } }

theorem empty_eligible_rejected :
    checkInput noEligible .top1 Finset.univ Finset.univ 0 0 = none := by
  rw [checkInput, rejects_empty_eligible _ _ _ _ _ _ rfl]
  rfl

theorem empty_ambient_rate_has_no_coordinate_query
    (q : Query EmpiricalRoundedSlices.Checks.noRates .top1) : False :=
  (Nat.lt_irrefl 0) q.ambient_axes_nonempty.1

theorem empty_ambient_decay_has_no_coordinate_query
    (q : Query EmpiricalRoundedSlices.Checks.noDecays .top1) : False :=
  (Nat.lt_irrefl 0) q.ambient_axes_nonempty.2

#print axioms allErrors_metric
#print axioms allErrors_predictions
#print axioms test_projected
#print axioms entry_projected
#print axioms pairs_projected
#print axioms training_valid
#print axioms all_entries_accepted
#print axioms experiment_imported
#print axioms input_selected
#print axioms query_imported
#print axioms positive_imported
#print axioms positive_check
#print axioms full_original_query_returns_true
#print axioms all_four_improving_pairs
#print axioms all_four_tied_minimizers
#print axioms positive_full_axis_consequences
#print axioms all_selected_endpoints_and_budgets
#print axioms improving_pairs_have_different_budgets
#print axioms original_selected_words
#print axioms rounded_improvements_are_exact_ties
#print axioms computed_correction_blocks_exact_improvement
#print axioms same_original_endpoints_transfer
#print axioms restricted_imported
#print axioms unrestricted_imported
#print axioms omitted_axis_counterexample
#print axioms empty_and_missing_base_queries
#print axioms all_nine_ties_and_no_improvement
#print axioms strict_axes_without_joint_improvement
#print axioms single_axis_tie_rejects_despite_joint_improvement
#print axioms rejected_slot_is_nonwinning_and_nonselected
#print axioms missing_nonwinner_rejected
#print axioms failed_nonwinner_with_payload_rejected
#print axioms malformed_nonwinner_with_complete_status_rejected
#print axioms empty_eligible_rejected
#print axioms empty_ambient_rate_has_no_coordinate_query
#print axioms empty_ambient_decay_has_no_coordinate_query

end AdamW.EmpiricalRoundedCoordinates.Checks
