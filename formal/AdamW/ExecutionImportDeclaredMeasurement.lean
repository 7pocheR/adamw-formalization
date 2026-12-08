import AdamW.ExecutionImportDeclaredGrid
import AdamW.ExecutionReported

/-!
# The reported measurement function applied to decoded run collections

Every supplied grid is imported in order. A rejected grid rejects the whole
collection; it is not removed before averaging. Seeds are read through the
designation already used to check the observed options. Execution identifiers
are supplied designations, not inferred from seeds or unequal predictions.
Their correspondence to actual distinct executions remains an external premise.
The numeric label is the designated `manualSeed` option, not a universal
generator seed. Matching the declaration's named generator seeds to the main
process and individual worker generators is not established by this importer.
Worker initialization can use an offset seed or retain a factory state.

The consumer is the existing `MeasurementMeaning.quantity`: select checkpoints
within each run, average each cell across runs, then minimize over the declared
cell domain. It is not the mean of the separately minimized runs. This module
adds no new measurement values, execution authentication or population inference.
The import remains within the partial rank-import domain, with its remaining
format, history, artifact and execution obligations.
-/

namespace AdamW.Execution

open EmpiricalV2 EmpiricalV2.Decode ExperimentComparisons ExperimentDesign

variable {C σ ρ : Type*} {m r d : ℕ} {e : EmpiricalV2.Expected}

abbrev DeclaredExperiment (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design) :=
  Experiment des.context.input.evaluation (experiment.design.toDesign valid) des.grid

def readDeclaredGridExperiment (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (input : DeclaredGridInput r d) : Option (DeclaredExperiment e des experiment valid) :=
  if hc : complete (input.records e des hs experiment valid).entries = true then
    some ((input.records e des hs experiment valid).experiment hc)
  else none

theorem readDeclaredGridExperiment_eq_some (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (input : DeclaredGridInput r d) (out : DeclaredExperiment e des experiment valid) :
    readDeclaredGridExperiment e des hs experiment valid input = some out ↔
      ∃ hc : complete (input.records e des hs experiment valid).entries = true,
        (input.records e des hs experiment valid).experiment hc = out := by
  by_cases hc : complete (input.records e des hs experiment valid).entries = true <;>
    simp [readDeclaredGridExperiment, hc]

/-- A rejected cell is not removed before forming a run's measurement table. -/
theorem readDeclaredGridExperiment_none_of_error (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (input : DeclaredGridInput r d)
    (i : Fin r × Fin d × Fin experiment.design.checkpoints.length)
    (error : RankImportError) (h : input.result e des experiment i = .error error) :
    readDeclaredGridExperiment e des hs experiment valid input = none := by
  have hc := input.failed_incomplete e des hs experiment valid i error h
  simp only [readDeclaredGridExperiment, hc, Bool.false_eq_true, ↓reduceDIte]

/-- Every prediction in a successful grid is the original accepted projection
at the same cell and declared checkpoint. -/
theorem readDeclaredGridExperiment_origin (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (input : DeclaredGridInput r d) (out : DeclaredExperiment e des experiment valid)
    (h : readDeclaredGridExperiment e des hs experiment valid input = some out)
    (i : Fin r × Fin d × Fin experiment.design.checkpoints.length) :
    ∃ source epoch,
      input.source e des experiment (i.1, i.2.1) = some source ∧
      source.declaration.experiment = experiment ∧
      assessDeclaredRank e source i.2.2.val =
        .ok (epoch, (out.curves i.1 i.2.1).predictions i.2.2) := by
  obtain ⟨hc, rfl⟩ := (readDeclaredGridExperiment_eq_some _ _ _ _ _ _ _).mp h
  exact input.complete_at e des hs experiment valid hc i

/-- The identifier is provided independently of the seed, which is obtained
from the same designation as the observed-option checks. -/
def readDeclaredLabelledExperiment (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (input : ℕ × DeclaredGridInput r d) :
    Option (RunLabel × DeclaredExperiment e des experiment valid) := do
  let seed ← des.seedOf input.2.seed
  let imported ← readDeclaredGridExperiment e des hs experiment valid input.2
  some ({ executionId := input.1, seed := seed }, imported)

theorem readDeclaredLabelledExperiment_eq_some (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (input : ℕ × DeclaredGridInput r d)
    (out : RunLabel × DeclaredExperiment e des experiment valid) :
    readDeclaredLabelledExperiment e des hs experiment valid input = some out ↔
      out.1.executionId = input.1 ∧ des.seedOf input.2.seed = some out.1.seed ∧
        readDeclaredGridExperiment e des hs experiment valid input.2 = some out.2 := by
  constructor
  · intro h
    obtain ⟨seed, hseed, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨imported, himported, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨rfl, hseed, himported⟩
  · rcases out with ⟨⟨id, seed⟩, imported⟩
    rintro ⟨hid, hseed, himported⟩
    simp only [readDeclaredLabelledExperiment, hseed, Option.bind_eq_bind,
      Option.bind_some, himported]
    simp only at hid
    subst id
    rfl

/-- Import every input, without filtering or deduplicating the collection. -/
def readDeclaredExperiments (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design) :
    List (ℕ × DeclaredGridInput r d) →
      Option (List (RunLabel × DeclaredExperiment e des experiment valid))
  | [] => some []
  | input :: rest => do
      let imported ← readDeclaredLabelledExperiment e des hs experiment valid input
      let others ← readDeclaredExperiments e des hs experiment valid rest
      some (imported :: others)

/-- Successful import is the order-preserving, one-for-one relation of the
whole input and output lists. This retains equal outcomes and their multiplicity. -/
theorem readDeclaredExperiments_eq_some (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (inputs : List (ℕ × DeclaredGridInput r d))
    (out : List (RunLabel × DeclaredExperiment e des experiment valid)) :
    readDeclaredExperiments e des hs experiment valid inputs = some out ↔
      List.Forall₂ (fun input imported =>
        readDeclaredLabelledExperiment e des hs experiment valid input = some imported)
        inputs out := by
  induction inputs generalizing out with
  | nil => cases out <;> simp [readDeclaredExperiments]
  | cons input rest ih =>
      constructor
      · intro h
        obtain ⟨first, hfirst, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨others, hothers, h⟩ := Option.bind_eq_some_iff.mp h
        cases Option.some.inj h
        exact .cons hfirst ((ih others).mp hothers)
      · intro h
        cases h with
        | cons hfirst hrest =>
            simp [readDeclaredExperiments, hfirst, (ih _).mpr hrest]

theorem readDeclaredExperiments_length (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (inputs : List (ℕ × DeclaredGridInput r d))
    (out : List (RunLabel × DeclaredExperiment e des experiment valid))
    (h : readDeclaredExperiments e des hs experiment valid inputs = some out) :
    inputs.length = out.length :=
  ((readDeclaredExperiments_eq_some _ _ _ _ _ _ _).mp h).length_eq

/-- The same function used to interpret reported observations, now fed by
the complete decoded collection. No per-run minimum is averaged here. -/
def readDeclaredMeasurement (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (inputs : List (ℕ × DeclaredGridInput r d)) (meaning : MeasurementMeaning) : Option ℚ := do
  let runs ← readDeclaredExperiments e des hs experiment valid inputs
  meaning.quantity runs

theorem readDeclaredMeasurement_eq_some (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (inputs : List (ℕ × DeclaredGridInput r d)) (meaning : MeasurementMeaning) (q : ℚ) :
    readDeclaredMeasurement e des hs experiment valid inputs meaning = some q ↔
      ∃ runs, readDeclaredExperiments e des hs experiment valid inputs = some runs ∧
        meaning.quantity runs = some q := by
  exact Option.bind_eq_some_iff

/-- Distinct execution designations, compatible seed policy and all declared
measurement-setting checks are enforced by the existing quantity function. -/
theorem readDeclaredMeasurement_accepts (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (inputs : List (ℕ × DeclaredGridInput r d)) (meaning : MeasurementMeaning) (q : ℚ)
    (h : readDeclaredMeasurement e des hs experiment valid inputs meaning = some q) :
    ∃ runs, readDeclaredExperiments e des hs experiment valid inputs = some runs ∧
      meaning.Accepts runs ∧ runs.length = inputs.length := by
  obtain ⟨runs, hr, hq⟩ := (readDeclaredMeasurement_eq_some _ _ _ _ _ _ _ _).mp h
  exact ⟨runs, hr, MeasurementMeaning.accepts_of_quantity hq,
    (readDeclaredExperiments_length _ _ _ _ _ _ _ hr).symm⟩

/-- Supply the decoded collection to the existing replication-value interface.
The name identifies the consumer, not evidence that the supplied bytes were
produced by an execution. That premise remains separate. -/
def readDeclaredReplication (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (inputs : List (ℕ × DeclaredGridInput r d)) (meaning : MeasurementMeaning) :
    Option ReplicatedQuantity := do
  let runs ← readDeclaredExperiments e des hs experiment valid inputs
  replicatedOf meaning runs

/-- Both consumers compute exactly the same quantity, with its meaning
retained; no numerical agreement assumption connects them. -/
theorem readDeclaredReplication_eq (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (inputs : List (ℕ × DeclaredGridInput r d)) (meaning : MeasurementMeaning) :
    readDeclaredReplication e des hs experiment valid inputs meaning =
      (readDeclaredMeasurement e des hs experiment valid inputs meaning).map
        (fun q => ⟨meaning, q⟩) := by
  cases hr : readDeclaredExperiments e des hs experiment valid inputs <;>
    simp [readDeclaredReplication, readDeclaredMeasurement, hr, replicatedOf]

end AdamW.Execution
