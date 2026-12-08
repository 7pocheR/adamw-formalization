import AdamW.ExecutionImportDeclaredMeasurement
import AdamW.ExecutionImportDeclaredGridOneCellChecks

/-! Synthetic one-run measurement checks, including changed meanings, rejected imports and
repeated observations. No paper measurement or execution evidence is introduced. -/

namespace AdamW.Execution.ImportDeclaredMeasurementChecks

open EmpiricalV2 EmpiricalV2.Decode EmpiricalWire ExperimentComparisons ExperimentDesign
open ImportExpectedChecks (designation experimentSyntax evaluationSyntax)
open DesignDecodeChecks (setMember seedV generatorV)
open ExpectedDecodeChecks (declarationV)
open CoordinateGridChecks (tenthSyntax)

/-! ## Meaning parts declared by the fixtures -/

/-- The evaluation examples of the fixture declaration: identifiers (dataset digest, split
`val`, one-based index) and zero-based labels. -/
def fixtureExamples : List String × List ℕ :=
  (["[\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\",\"val\",\"1\"]",
    "[\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\",\"val\",\"2\"]",
    "[\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\",\"val\",\"3\"]",
    "[\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\",\"val\",\"4\"]"],
   [0, 0, 0, 0])

/-- Every condition of the fixture declaration. -/
def fixtureConditions : ConditionsDeclaration where
  depth := some 26
  residualBranches := some 2
  firstBlockWidth := some 64
  trainingExamples := some 2
  batchSize := some 2
  evaluationCrops := some 1
  forwardShake := some true
  backwardShake := some true
  shakeImage := some true
  schedule := some .fixed

/-- The two-checkpoint fixture plan: budgets 1 and 2, both eligible, final rule, horizon 2,
selected endpoint budget 2. -/
def fixturePlan : PlanDeclaration where
  unit := .epochs
  horizon := some 2
  rule := some .finalEligible
  budgets := some [1, 2]
  eligible := some [true, true]
  endpointBudget := some 2

/-- The sparse plan: one eligible checkpoint with budget 3/2, final rule, horizon 2. -/
def sparsePlan : PlanDeclaration where
  unit := .epochs
  horizon := some 2
  rule := some .finalEligible
  budgets := some [3 / 2]
  eligible := some [true]
  endpointBudget := some (3 / 2)

/-- Top-1 error fraction of AdamW with normalized decay over every cell of the one-cell grid,
for one run. The evaluation names are the declared dataset reference and split; only the
example identifiers and labels are compared. -/
def oneCellMeaning : MeasurementMeaning where
  metric := .top1
  unit := .fraction
  method := .adamw
  conventions := some [.normalizedDecay]
  learningRates := .values [1 / 10]
  decays := .values [1 / 10]
  domain := .all
  plan := fixturePlan
  conditions := fixtureConditions
  evaluation := ⟨"artifact", "val", some fixtureExamples⟩
  seeds := .single

/-- Whether a collection of exactly two runs has equal prediction tables. -/
def equalTables {n classes k r d : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
    {design : Design unit k} {grid : ParameterGrid r d}
    (runs : List (RunLabel × Experiment s design grid)) : Bool :=
  match runs with
  | [a, b] => decide (runTable a.2 = runTable b.2)
  | _ => false

/-! ## One run -/

def oneCellRuns (inputs : List (ℕ × DeclaredGridInput 1 1)) :=
  readDeclaredExperiments ImportSynthetic.expected designation
    ImportExpectedChecks.designation_agrees.1 ImportDeclaredGridChecks.experiment
    ImportDeclaredGridChecks.experiment_valid inputs

def oneCellMeasure (inputs : List (ℕ × DeclaredGridInput 1 1))
    (meaning : MeasurementMeaning) : Option ℚ :=
  readDeclaredMeasurement ImportSynthetic.expected designation
    ImportExpectedChecks.designation_agrees.1 ImportDeclaredGridChecks.experiment
    ImportDeclaredGridChecks.experiment_valid inputs meaning

/-- The single run's final endpoint (checkpoint 1, budget 2) has top-1 rate 3/4. -/
theorem single_run_measurement :
    oneCellMeasure [(1, ImportDeclaredGridChecks.input)] oneCellMeaning = some (3 / 4) := by
  simp only [oneCellMeasure, readDeclaredMeasurement, readDeclaredExperiments,
    readDeclaredLabelledExperiment, readDeclaredGridExperiment, DeclaredGridInput.records,
    rankRecordsOf, ImportDeclaredGridChecks.result_at]
  decide +kernel

/-- The same run under a meaning that declares the rate 1/5, endpoint budget 1, or a mean over
seeds 0 and 1 gives no quantity. -/
theorem changed_meaning_rejected :
    oneCellMeasure [(1, ImportDeclaredGridChecks.input)]
      { oneCellMeaning with learningRates := .values [1 / 5] } = none ∧
    oneCellMeasure [(1, ImportDeclaredGridChecks.input)]
      { oneCellMeaning with plan := { fixturePlan with endpointBudget := some 1 } } = none ∧
    oneCellMeasure [(1, ImportDeclaredGridChecks.input)]
      { oneCellMeaning with seeds := .mean [0, 1] } = none := by
  simp only [oneCellMeasure, readDeclaredMeasurement, readDeclaredExperiments,
    readDeclaredLabelledExperiment, readDeclaredGridExperiment, DeclaredGridInput.records,
    rankRecordsOf, ImportDeclaredGridChecks.result_at]
  decide +kernel

theorem one_failed_import :
    readDeclaredGridExperiment ImportSynthetic.expected designation
      ImportExpectedChecks.designation_agrees.1 ImportDeclaredGridChecks.experiment
      ImportDeclaredGridChecks.experiment_valid
      { ImportDeclaredGridChecks.input with
        observedBytes := encodeDocument ImportDeclaredRanksChecks.failureSyntax } = none := by
  apply readDeclaredGridExperiment_none_of_error _ _ _ _ _ _
    (0, 0, ImportDeclaredGridChecks.firstCheckpoint) .incompleteCapture
  have hs : ({ ImportDeclaredGridChecks.input with
      observedBytes := encodeDocument ImportDeclaredRanksChecks.failureSyntax } :
      DeclaredGridInput 1 1).source ImportSynthetic.expected designation
      ImportDeclaredGridChecks.experiment (0, 0) = some ImportDeclaredGridChecks.failureSource :=
    ImportDeclaredGridChecks.failure_source
  exact (DeclaredGridInput.result_of_source
    { ImportDeclaredGridChecks.input with
      observedBytes := encodeDocument ImportDeclaredRanksChecks.failureSyntax }
    ImportSynthetic.expected designation ImportDeclaredGridChecks.experiment
    (0, 0, ImportDeclaredGridChecks.firstCheckpoint)
    ImportDeclaredGridChecks.failureSource hs rfl).trans ImportDeclaredGridChecks.failure_rank

/-- An observation with a failed capture and an invalid rank table, and an undeclared seed
identifier, give no quantity. -/
theorem rejected_inputs :
    oneCellMeasure [(1, { ImportDeclaredGridChecks.input with
      observedBytes := encodeDocument ImportDeclaredRanksChecks.failureSyntax })]
      oneCellMeaning = none ∧
    oneCellMeasure [(1, { ImportDeclaredGridChecks.input with seed := "other" })]
      oneCellMeaning = none := by
  constructor
  · simp [oneCellMeasure, readDeclaredMeasurement, readDeclaredExperiments,
      readDeclaredLabelledExperiment, one_failed_import]
  · have hs : designation.seedOf "other" = none := by decide +kernel
    simp [oneCellMeasure, readDeclaredMeasurement, readDeclaredExperiments,
      readDeclaredLabelledExperiment, hs]

/-- The same run supplied twice: both copies are imported, with execution identifiers 1 and 2
and seed 0. The `unstated` convention requires distinct seeds and `single` one run, so neither
gives a quantity. -/
theorem repeated_run :
    (oneCellRuns [(1, ImportDeclaredGridChecks.input), (2, ImportDeclaredGridChecks.input)]).map
      (fun runs => runs.map Prod.fst) = some [⟨1, 0⟩, ⟨2, 0⟩] ∧
    oneCellMeasure [(1, ImportDeclaredGridChecks.input), (2, ImportDeclaredGridChecks.input)]
      { oneCellMeaning with seeds := .unstated } = none ∧
    oneCellMeasure [(1, ImportDeclaredGridChecks.input), (2, ImportDeclaredGridChecks.input)]
      oneCellMeaning = none := by
  simp only [oneCellMeasure, oneCellRuns, readDeclaredMeasurement, readDeclaredExperiments,
    readDeclaredLabelledExperiment, readDeclaredGridExperiment, DeclaredGridInput.records,
    rankRecordsOf, ImportDeclaredGridChecks.result_at]
  decide +kernel

end AdamW.Execution.ImportDeclaredMeasurementChecks
