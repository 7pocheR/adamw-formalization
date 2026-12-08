import AdamW.LossComparisonArithmetic

/-! Configuration and checkpoint selection on the retained rounded test
metrics of complete original paired captures. The exact loss experiment stays
available for reference comparisons; it does not determine the rounded winner.
The declared endpoint rule distinguishes final-epoch queries from strict best
top-1 source selection. Configuration minimization retains all numerical ties. -/

namespace AdamW.EmpiricalPairedSelection

open ExperimentComparisons ExperimentDesign MatchedLoss
open EmpiricalLossExperiment (RawObservation Paired)

variable {n classes trainBatches testBatches k r d : Nat}

def pairEntries (expected : EvaluationSet n classes) (startEpoch : Nat)
    (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
    (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches))
    (i : ObservationIndex r d k) : ResultEntry (Paired n classes trainBatches) :=
  ⟨(entries i).status, EmpiricalLossExperiment.projectEntry expected i.1.val i.2.1.val
    (startEpoch + i.2.2.val) (sizes i) (entries i)⟩

def projectPairs (expected : EvaluationSet n classes) (startEpoch : Nat)
    (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
    (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches)) :
    Option (ObservationIndex r d k → Paired n classes trainBatches) :=
  if checked : complete (pairEntries expected startEpoch sizes entries) = true then
    some (extract (pairEntries expected startEpoch sizes entries) checked)
  else none

theorem projectPairs_sound (expected : EvaluationSet n classes) (startEpoch : Nat)
    (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
    (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches))
    (pairs : ObservationIndex r d k → Paired n classes trainBatches)
    (accepted : projectPairs expected startEpoch sizes entries = some pairs)
    (i : ObservationIndex r d k) :
    (entries i).status = .complete ∧
      EmpiricalLossExperiment.projectEntry expected i.1.val i.2.1.val
        (startEpoch + i.2.2.val) (sizes i) (entries i) = some (pairs i) := by
  unfold projectPairs at accepted
  split_ifs at accepted with checked
  cases Option.some.inj accepted
  exact extract_preserves (pairEntries expected startEpoch sizes entries) checked i

theorem pairs_match_import (expected : EvaluationSet n classes) (startEpoch : Nat)
    (design : Design .epochs k) (grid : ParameterGrid r d)
    (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
    (method : Method) (convention : CoefficientConvention)
    (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches))
    (experiment : LossExperiment expected design grid (fun i => List.ofFn (sizes i)))
    (accepted : EmpiricalLossExperiment.importExperiment expected startEpoch design grid sizes
      method convention entries = some experiment)
    (pairs : ObservationIndex r d k → Paired n classes trainBatches)
    (checked : projectPairs expected startEpoch sizes entries = some pairs)
    (i : ObservationIndex r d k) :
    (pairs i).observation = experiment.observations i := by
  have read := (projectPairs_sound _ _ _ _ _ checked i).2
  obtain ⟨pair, read', same⟩ :=
    (EmpiricalLossExperiment.importExperiment_entries _ _ _ _ _ _ _ _ _ accepted).2 i
  have equal : pairs i = pair := Option.some.inj (read.symm.trans read')
  rw [equal]
  exact same

def endpointIndex (rule : EndpointRule) (eligible : Finset (Fin k))
    (pairs : Fin k → Paired n classes trainBatches) : Option (Fin k) :=
  match rule with
  | .finalEligible => lastIndex eligible
  | .earliestBest metric =>
      CheckpointScan.indexed eligible (fun i => ((pairs i).test.metric metric).value)

theorem endpointIndex_final (eligible : Finset (Fin k))
    (pairs : Fin k → Paired n classes trainBatches) (i : Fin k) :
    endpointIndex .finalEligible eligible pairs = some i ↔
      i ∈ eligible ∧ ∀ j ∈ eligible, j ≤ i := lastIndex_eq_some_iff _ _

theorem endpointIndex_best (metric : ClassificationMetric) (eligible : Finset (Fin k))
    (pairs : Fin k → Paired n classes trainBatches) (i : Fin k) :
    endpointIndex (.earliestBest metric) eligible pairs = some i ↔
      IsMinimizer eligible (fun j => ((pairs j).test.metric metric).value) i ∧
        ∀ j, IsMinimizer eligible (fun t => ((pairs t).test.metric metric).value) j → i ≤ j := by
  rw [endpointIndex, CheckpointScan.indexed_eq_firstMinimum, firstIndex_eq_some_iff]
  simp only [mem_minimizers_iff]

theorem endpointIndex_none (rule : EndpointRule) (eligible : Finset (Fin k))
    (pairs : Fin k → Paired n classes trainBatches) :
    endpointIndex rule eligible pairs = none ↔ eligible = ∅ := by
  cases rule with
  | finalEligible => exact lastIndex_eq_none_iff _
  | earliestBest metric =>
      rw [endpointIndex, CheckpointScan.indexed_eq_firstMinimum, firstIndex_eq_none_iff]
      rw [← Finset.not_nonempty_iff_eq_empty, minimizers_nonempty_iff,
        Finset.not_nonempty_iff_eq_empty]

def chosenEndpoint (rule : EndpointRule) (eligible : Finset (Fin k))
    (pairs : Fin k → Paired n classes trainBatches) (nonempty : eligible.Nonempty) : Fin k :=
  (endpointIndex rule eligible pairs).get (by
    apply Option.isSome_iff_ne_none.mpr
    intro empty
    exact nonempty.ne_empty ((endpointIndex_none _ _ _).mp empty))

theorem chosenEndpoint_returned (rule : EndpointRule) (eligible : Finset (Fin k))
    (pairs : Fin k → Paired n classes trainBatches) (nonempty : eligible.Nonempty) :
    endpointIndex rule eligible pairs = some (chosenEndpoint rule eligible pairs nonempty) :=
  (Option.some_get _).symm

structure Selected (expected : EvaluationSet n classes) (design : Design .epochs k)
    (grid : ParameterGrid r d) (sizes : ObservationIndex r d k → Fin trainBatches → Nat) where
  experiment : LossExperiment expected design grid (fun i => List.ofFn (sizes i))
  pairs : ObservationIndex r d k → Paired n classes trainBatches
  eligible : design.plan.eligible.Nonempty

def importSelected (expected : EvaluationSet n classes) (startEpoch : Nat)
    (design : Design .epochs k) (grid : ParameterGrid r d)
    (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
    (method : Method) (convention : CoefficientConvention)
    (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches)) :
    Option (Selected expected design grid sizes) := do
  let experiment ← EmpiricalLossExperiment.importExperiment expected startEpoch design grid sizes
    method convention entries
  let pairs ← projectPairs expected startEpoch sizes entries
  if eligible : design.plan.eligible.Nonempty then pure ⟨experiment, pairs, eligible⟩ else none

theorem importSelected_sound (expected : EvaluationSet n classes) (startEpoch : Nat)
    (design : Design .epochs k) (grid : ParameterGrid r d)
    (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
    (method : Method) (convention : CoefficientConvention)
    (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches))
    (selected : Selected expected design grid sizes)
    (accepted : importSelected expected startEpoch design grid sizes method convention entries =
      some selected) :
    EmpiricalLossExperiment.importExperiment expected startEpoch design grid sizes method
      convention entries = some selected.experiment ∧
    projectPairs expected startEpoch sizes entries = some selected.pairs ∧
    ∀ i, (selected.pairs i).observation = selected.experiment.observations i := by
  unfold importSelected at accepted
  cases he : EmpiricalLossExperiment.importExperiment expected startEpoch design grid sizes
      method convention entries with
  | none => simp [he] at accepted
  | some experiment =>
      simp only [he, Option.bind_some] at accepted
      cases hp : projectPairs expected startEpoch sizes entries with
      | none => simp [hp] at accepted
      | some pairs =>
          simp only [hp, Option.bind_some] at accepted
          split_ifs at accepted with eligible
          · simp only [pure, Option.pure_def, Option.some.injEq] at accepted
            cases accepted
            exact ⟨rfl, rfl, pairs_match_import _ _ _ _ _ _ _ _ _ he _ hp⟩
          · simp at accepted

namespace Selected

variable {expected : EvaluationSet n classes} {design : Design .epochs k}
  {grid : ParameterGrid r d} {sizes : ObservationIndex r d k → Fin trainBatches → Nat}

def endpoint (selected : Selected expected design grid sizes) (cell : Fin r × Fin d) : Fin k :=
  chosenEndpoint design.rule design.plan.eligible (fun i => selected.pairs (cell.1, cell.2, i))
    selected.eligible

def report (selected : Selected expected design grid sizes) (metric : ClassificationMetric)
    (cell : Fin r × Fin d) : MetricArithmetic.Result :=
  ((selected.pairs (cell.1, cell.2, selected.endpoint cell)).test.metric metric)

def configurations (selected : Selected expected design grid sizes)
    (configurationMetric : ClassificationMetric) : Finset (Fin r × Fin d) :=
  minimizers Finset.univ (fun cell => (selected.report configurationMetric cell).value)

def side (selected : Selected expected design grid sizes)
    (configurationMetric : ClassificationMetric) : ComparisonSide expected r d k :=
  ⟨.epochs, design, grid, (fun i => List.ofFn (sizes i)), selected.experiment,
    selected.configurations configurationMetric⟩

def lossRead (selected : Selected expected design grid sizes)
    (i : ObservationIndex r d k) : Option LossArithmetic.Result :=
  some (selected.pairs i).training.metric

theorem configurations_iff (selected : Selected expected design grid sizes)
    (metric : ClassificationMetric) (cell : Fin r × Fin d) :
    cell ∈ selected.configurations metric ↔
      IsMinimizer Finset.univ (fun c => (selected.report metric c).value) cell :=
  mem_minimizers_iff _ _ _

theorem side_eligible (selected : Selected expected design grid sizes)
    (metric : ClassificationMetric) (i : ObservationIndex r d k) :
    i ∈ eligibleIndices (selected.side metric) ↔
      IsMinimizer Finset.univ (fun c => (selected.report metric c).value) (i.1, i.2.1) ∧
        i.2.2 ∈ design.plan.eligible := by
  rw [mem_eligibleIndices_iff]
  exact and_congr (selected.configurations_iff metric _) Iff.rfl

end Selected

section Original

variable (expected : EvaluationSet n classes) (startEpoch : Nat)
  (design : Design .epochs k) (grid : ParameterGrid r d)
  (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
  (method : Method) (convention : CoefficientConvention)
  (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches))
  (selected : Selected expected design grid sizes)
  (accepted : importSelected expected startEpoch design grid sizes method convention entries =
    some selected)

include accepted

theorem original_pair (i : ObservationIndex r d k) :
    (entries i).status = .complete ∧ ∃ raw, (entries i).payload = some raw ∧
      EmpiricalLossExperiment.projectObservation expected i.1.val i.2.1.val
        (startEpoch + i.2.2.val) (sizes i) raw = some (selected.pairs i) := by
  have checked := (importSelected_sound _ _ _ _ _ _ _ _ _ accepted).2.1
  have entry := (projectPairs_sound _ _ _ _ _ checked i).2
  exact EmpiricalLossExperiment.projectEntry_sound _ _ _ _ _ _ _ entry

theorem original_test_metric (i : ObservationIndex r d k) (metric : ClassificationMetric) :
    (entries i).status = .complete ∧ ∃ raw, (entries i).payload = some raw ∧
      ((selected.pairs i).test.metric metric).originalWord = raw.test.final metric ∧
      BinaryFloat.toRat (raw.test.final metric) = some ((selected.pairs i).test.metric metric).value ∧
      ((selected.pairs i).test.metric metric).exact =
        100 * (checkedCounts expected (selected.experiment.observations i).predictions).rate metric ∧
      ((selected.pairs i).test.metric metric).discrepancy =
        ((selected.pairs i).test.metric metric).value - ((selected.pairs i).test.metric metric).exact := by
  obtain ⟨status, raw, payload, projected⟩ := original_pair _ _ _ _ _ _ _ _ _ accepted i
  have test := (EmpiricalLossExperiment.projectObservation_sound _ _ _ _ _ _ _ projected).2.2.2.2
  have meanings := (EmpiricalSelection.projectPair_sound _ _ _ test).2 metric
  have same := (importSelected_sound _ _ _ _ _ _ _ _ _ accepted).2.2 i
  have predictions := congrArg CheckpointObservation.predictions same
  change (selected.pairs i).test.predictions = (selected.experiment.observations i).predictions
    at predictions
  refine ⟨status, raw, payload, meanings.1, meanings.2.1, ?_, meanings.2.2.2⟩
  rw [← predictions]
  exact meanings.2.2.1

theorem original_test_word_decodes (i : ObservationIndex r d k) (metric : ClassificationMetric) :
    BinaryFloat.toRat ((selected.pairs i).test.metric metric).originalWord =
      some ((selected.pairs i).test.metric metric).value := by
  obtain ⟨_status, raw, _payload, word, value, _⟩ :=
    original_test_metric _ _ _ _ _ _ _ _ _ accepted i metric
  rw [word]
  exact value

theorem lossRead_eq_original (i : ObservationIndex r d k) :
    selected.lossRead i = EmpiricalLossExperiment.metricAt expected startEpoch sizes entries i := by
  have checked := (importSelected_sound _ _ _ _ _ _ _ _ _ accepted).2.1
  have entry := (projectPairs_sound _ _ _ _ _ checked i).2
  simp only [Selected.lossRead, EmpiricalLossExperiment.metricAt, entry, Option.map_some]

theorem lossRead_readingsFor (metric : ClassificationMetric) :
    ReadingsFor (selected.side metric) selected.lossRead := by
  intro i
  have imported := (importSelected_sound _ _ _ _ _ _ _ _ _ accepted).1
  obtain ⟨result, read, exactLoss, discrepancy, _original⟩ :=
    EmpiricalLossExperiment.metricAt_imported _ _ _ _ _ _ _ _ _ imported i
  refine ⟨result, (lossRead_eq_original _ _ _ _ _ _ _ _ _ accepted i).trans read, exactLoss, ?_⟩
  rw [exactLoss]
  exact discrepancy

/-- Strict selection on the original retained words gives this same endpoint.
The source invocation policy is the specialization `metric = top1`. -/
theorem endpoint_original_word_scan (metric : ClassificationMetric)
    (rule : design.rule = .earliestBest metric) (cell : Fin r × Fin d) :
    BinaryCheckpointScan.indexed design.plan.eligible
      (fun i => ((selected.pairs (cell.1, cell.2, i)).test.metric metric).originalWord) =
      some (selected.endpoint cell) := by
  rw [BinaryCheckpointScan.indexed_eq_rational _ _
    (fun i => ((selected.pairs (cell.1, cell.2, i)).test.metric metric).value)
    (fun i _ => original_test_word_decodes _ _ _ _ _ _ _ _ _ accepted _ metric)]
  have chosen := chosenEndpoint_returned design.rule design.plan.eligible
    (fun i => selected.pairs (cell.1, cell.2, i)) selected.eligible
  simpa only [Selected.endpoint, rule, endpointIndex] using chosen

omit accepted in
theorem importSelected_rejects_missing (i : ObservationIndex r d k)
    (missing : (entries i).payload = none) :
    importSelected expected startEpoch design grid sizes method convention entries = none := by
  have absent := EmpiricalLossExperiment.importExperiment_rejects_missing expected startEpoch
    design grid sizes method convention entries i missing
  simp [importSelected, absent]

end Original

end AdamW.EmpiricalPairedSelection
