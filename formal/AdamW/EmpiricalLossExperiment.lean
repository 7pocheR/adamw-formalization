import AdamW.EmpiricalLoss
import AdamW.EmpiricalSelection
import AdamW.MatchedLossSelection

/-! A complete declared epoch/configuration product of original training-loss
and test captures. Numerical losses and metrics retain their original words;
the MatchedLoss projection uses their precisely stated exact reference values.
Configuration coordinates identify declared cells, not native configuration
loading or historical experiment identity. -/

namespace AdamW.EmpiricalLossExperiment

open ExperimentComparisons ExperimentDesign MatchedLoss

variable {n classes trainBatches testBatches k r d : Nat}

structure RawObservation (trainBatches testBatches : Nat) where
  rateIndex : Nat
  decayIndex : Nat
  training : Fin trainBatches → ResultEntry EmpiricalLoss.RawBatch
  lossWords : List LossArithmetic.StepWords
  lossFinal : MetricArithmetic.Scalar
  test : EmpiricalSelection.Capture testBatches

structure Paired (n classes trainBatches : Nat) where
  training : EmpiricalLoss.Projected trainBatches
  test : EmpiricalSelection.Pair n classes

def Paired.observation (pair : Paired n classes trainBatches) : CheckpointObservation n classes :=
  ⟨LossArithmetic.batches (List.ofFn pair.training.inputs), pair.test.predictions⟩

def projectObservation (expected : EvaluationSet n classes) (rateIndex decayIndex epoch : Nat)
    (sizes : Fin trainBatches → Nat) (raw : RawObservation trainBatches testBatches) :
    Option (Paired n classes trainBatches) :=
  if raw.rateIndex = rateIndex ∧ raw.decayIndex = decayIndex ∧ raw.test.epoch = epoch then do
    let training ← EmpiricalLoss.projectEpoch epoch sizes raw.training raw.lossWords raw.lossFinal
    let test ← EmpiricalSelection.projectPair expected raw.test
    pure ⟨training, test⟩
  else none

theorem projectObservation_sound (expected : EvaluationSet n classes)
    (rateIndex decayIndex epoch : Nat) (sizes : Fin trainBatches → Nat)
    (raw : RawObservation trainBatches testBatches) (pair : Paired n classes trainBatches)
    (accepted : projectObservation expected rateIndex decayIndex epoch sizes raw = some pair) :
    raw.rateIndex = rateIndex ∧ raw.decayIndex = decayIndex ∧ raw.test.epoch = epoch ∧
    EmpiricalLoss.projectEpoch epoch sizes raw.training raw.lossWords raw.lossFinal =
      some pair.training ∧
    EmpiricalSelection.projectPair expected raw.test = some pair.test := by
  unfold projectObservation at accepted
  split_ifs at accepted with coordinates
  cases ht : EmpiricalLoss.projectEpoch epoch sizes raw.training raw.lossWords raw.lossFinal with
  | none => simp [ht] at accepted
  | some training =>
      simp only [ht, Option.bind_some] at accepted
      cases hp : EmpiricalSelection.projectPair expected raw.test with
      | none => simp [hp] at accepted
      | some test =>
          simp only [hp, Option.bind_some, pure, Option.pure_def, Option.some.injEq] at accepted
          cases accepted
          exact ⟨coordinates.1, coordinates.2.1, coordinates.2.2, rfl, rfl⟩

def projectEntry (expected : EvaluationSet n classes) (rateIndex decayIndex epoch : Nat)
    (sizes : Fin trainBatches → Nat) (entry : ResultEntry (RawObservation trainBatches testBatches)) :
    Option (Paired n classes trainBatches) :=
  entry.acceptedValue.bind (projectObservation expected rateIndex decayIndex epoch sizes)

theorem projectEntry_sound (expected : EvaluationSet n classes)
    (rateIndex decayIndex epoch : Nat) (sizes : Fin trainBatches → Nat)
    (entry : ResultEntry (RawObservation trainBatches testBatches))
    (pair : Paired n classes trainBatches)
    (accepted : projectEntry expected rateIndex decayIndex epoch sizes entry = some pair) :
    entry.status = .complete ∧ ∃ raw, entry.payload = some raw ∧
      projectObservation expected rateIndex decayIndex epoch sizes raw = some pair := by
  unfold projectEntry ResultEntry.acceptedValue at accepted
  split_ifs at accepted with complete
  · cases payload : entry.payload with
    | none => simp [payload] at accepted
    | some raw => exact ⟨complete, raw, rfl, by simpa [payload] using accepted⟩
  · simp at accepted

def projectedEntries (expected : EvaluationSet n classes) (startEpoch : Nat)
    (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
    (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches))
    (i : ObservationIndex r d k) : ResultEntry (CheckpointObservation n classes) :=
  ⟨(entries i).status,
    (projectEntry expected i.1.val i.2.1.val (startEpoch + i.2.2.val) (sizes i) (entries i)).map
      Paired.observation⟩

/-- The epoch budget correspondence is checked along with the entire declared
product, before configuration selection or checkpoint eligibility is used. -/
def importExperiment (expected : EvaluationSet n classes) (startEpoch : Nat)
    (design : Design .epochs k) (grid : ParameterGrid r d)
    (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
    (method : Method) (convention : CoefficientConvention)
    (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches)) :
    Option (LossExperiment expected design grid (fun i => List.ofFn (sizes i))) :=
  if ∀ i, design.plan.budget i = ((startEpoch + i.val : Nat) : Rat) then
    LossExperiment.importEntries method convention (projectedEntries expected startEpoch sizes entries)
  else none

theorem importExperiment_entries (expected : EvaluationSet n classes) (startEpoch : Nat)
    (design : Design .epochs k) (grid : ParameterGrid r d)
    (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
    (method : Method) (convention : CoefficientConvention)
    (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches))
    (experiment : LossExperiment expected design grid (fun i => List.ofFn (sizes i)))
    (accepted : importExperiment expected startEpoch design grid sizes method convention entries =
      some experiment) :
    (∀ i, design.plan.budget i = ((startEpoch + i.val : Nat) : Rat)) ∧
    ∀ i, ∃ pair : Paired n classes trainBatches,
      projectEntry expected i.1.val i.2.1.val (startEpoch + i.2.2.val) (sizes i) (entries i) =
        some pair ∧ pair.observation = experiment.observations i := by
  unfold importExperiment at accepted
  split_ifs at accepted with budget
  obtain ⟨checked, same⟩ := (LossExperiment.importEntries_eq_some_iff _ _ _ _).mp accepted
  refine ⟨budget, ?_⟩
  intro i
  have preserved := LossExperiment.ofEntries_preserves
    (s := expected) (design := design) (grid := grid) method convention
    (projectedEntries expected startEpoch sizes entries) checked i
  rw [same] at preserved
  cases hp : projectEntry expected i.1.val i.2.1.val (startEpoch + i.2.2.val)
      (sizes i) (entries i) with
  | none => simp [projectedEntries, hp] at preserved
  | some pair =>
      exact ⟨pair, rfl, by simpa [projectedEntries, hp] using preserved.2⟩

/-- Every retained exact mean and test observation comes from the same original
configuration/epoch capture, with the original rounded loss also retained. -/
theorem importExperiment_original (expected : EvaluationSet n classes) (startEpoch : Nat)
    (design : Design .epochs k) (grid : ParameterGrid r d)
    (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
    (method : Method) (convention : CoefficientConvention)
    (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches))
    (experiment : LossExperiment expected design grid (fun i => List.ofFn (sizes i)))
    (accepted : importExperiment expected startEpoch design grid sizes method convention entries =
      some experiment) (i : ObservationIndex r d k) :
    (entries i).status = .complete ∧
    ∃ (raw : RawObservation trainBatches testBatches) (pair : Paired n classes trainBatches),
      (entries i).payload = some raw ∧
      raw.rateIndex = i.1.val ∧ raw.decayIndex = i.2.1.val ∧
      raw.test.epoch = startEpoch + i.2.2.val ∧
      EmpiricalLoss.projectEpoch (startEpoch + i.2.2.val) (sizes i)
        raw.training raw.lossWords raw.lossFinal = some pair.training ∧
      EmpiricalSelection.projectPair expected raw.test = some pair.test ∧
      pair.observation = experiment.observations i ∧
      experiment.loss i = pair.training.metric.exact ∧
      pair.training.metric.originalWord = raw.lossFinal ∧
      BinaryFloat.toRat raw.lossFinal = some pair.training.metric.value ∧
      pair.training.metric.discrepancy = pair.training.metric.value - experiment.loss i := by
  obtain ⟨pair, entry, observation⟩ :=
    (importExperiment_entries _ _ _ _ _ _ _ _ _ accepted).2 i
  obtain ⟨status, raw, payload, projected⟩ := projectEntry_sound _ _ _ _ _ _ _ entry
  obtain ⟨rate, decay, epoch, training, test⟩ := projectObservation_sound _ _ _ _ _ _ _ projected
  have loss := EmpiricalLoss.projectEpoch_meanLoss _ _ _ _ _ _ training
  have exactLoss : experiment.loss i = pair.training.metric.exact := by
    have exactMean := (experiment.loss_eq_meanLoss i)
    rw [← observation] at exactMean
    exact Option.some.inj (exactMean.symm.trans loss.2.2.2.1)
  refine ⟨status, raw, pair, payload, rate, decay, epoch, training, test, observation,
    exactLoss, loss.2.1, loss.2.2.1, ?_⟩
  rw [exactLoss]
  exact loss.2.2.2.2.2.1

theorem importExperiment_rejects_missing (expected : EvaluationSet n classes) (startEpoch : Nat)
    (design : Design .epochs k) (grid : ParameterGrid r d)
    (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
    (method : Method) (convention : CoefficientConvention)
    (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches))
    (i : ObservationIndex r d k) (missing : (entries i).payload = none) :
    importExperiment expected startEpoch design grid sizes method convention entries = none := by
  cases result : importExperiment expected startEpoch design grid sizes method convention entries with
  | none => rfl
  | some experiment =>
      obtain ⟨_status, raw, _pair, payload, _rest⟩ :=
        importExperiment_original _ _ _ _ _ _ _ _ _ result i
      rw [missing] at payload
      cases payload

end AdamW.EmpiricalLossExperiment
