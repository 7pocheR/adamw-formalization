import AdamW.ExecutionPaperInputs
import AdamW.RecordPremise

/-!
# Transport from prediction records to reported quantities

The record-to-measurement premise identifies complete supplied prediction records
with a designated measurement function. It does not assert that an execution took
place. The existing prediction-record importer and its field-preservation theorem
identify the imported experiment with that measurement function's experiment.
Consequently the *existing* `MeasurementMeaning.quantity` and `ReportedHolds`
have the same values on both collections. No numerical comparison, execution
authentication, or program/model correspondence is included in the premise.

This optional record route does not change aggregate-only reported premises:
there need not be raw prediction records for a paper-reported aggregate.
-/

namespace AdamW.Execution.ReportedRecordTransport

open ExperimentComparisons ExperimentDesign

/-- One supplied prediction-record table, its unchanged run label, and the
precise record-to-designated-measurement premise. -/
structure PredictionRecordsWithMeasurement {n classes k r d : ℕ} {unit : BudgetUnit}
    (s : EvaluationSet n classes) (design : Design unit k) (grid : ParameterGrid r d) where
  label : RunLabel
  records : RecordPremise.PredictionRecords s design grid
  designation : RecordPremise.PredictionDesignation s design grid
  measure : Fin r × Fin d × Fin k → RankedPredictions n classes
  premise : records.Measures designation measure

namespace PredictionRecordsWithMeasurement

variable {n classes k r d : ℕ} {unit : BudgetUnit}
  {s : EvaluationSet n classes} {design : Design unit k} {grid : ParameterGrid r d}

/-- The actual existing importer of the complete supplied table. Completeness
is derived from the record premise and checked by the importer. -/
def importedExperiment (run : PredictionRecordsWithMeasurement s design grid) :
    Experiment s design grid :=
  run.records.experiment (RecordPremise.PredictionRecords.complete_of_measures run.premise)

def imported (run : PredictionRecordsWithMeasurement s design grid) :
    RunLabel × Experiment s design grid := (run.label, run.importedExperiment)

def designated (run : PredictionRecordsWithMeasurement s design grid) :
    RunLabel × Experiment s design grid :=
  (run.label, run.designation.experiment run.measure)

/-- The importer preserves method, coefficient convention, and each ranked
prediction field. The label is identical on both sides. -/
theorem imported_eq_designated (run : PredictionRecordsWithMeasurement s design grid) :
    run.imported = run.designated := by
  unfold imported designated importedExperiment
  rw [RecordPremise.PredictionRecords.experiment_eq run.premise
    (RecordPremise.PredictionRecords.complete_of_measures run.premise)]

end PredictionRecordsWithMeasurement

variable {n classes k r d : ℕ} {unit : BudgetUnit}
  {s : EvaluationSet n classes} {design : Design unit k} {grid : ParameterGrid r d}

def importedRuns (runs : List (PredictionRecordsWithMeasurement s design grid)) :
    List (RunLabel × Experiment s design grid) :=
  runs.map PredictionRecordsWithMeasurement.imported

def designatedRuns (runs : List (PredictionRecordsWithMeasurement s design grid)) :
    List (RunLabel × Experiment s design grid) :=
  runs.map PredictionRecordsWithMeasurement.designated

/-- Import is pointwise; it preserves order, multiplicity, execution IDs and
seeds. Equal outputs of different IDs are not collapsed. -/
theorem importedRuns_eq_designatedRuns
    (runs : List (PredictionRecordsWithMeasurement s design grid)) :
    importedRuns runs = designatedRuns runs := by
  induction runs with
  | nil => rfl
  | cons run rest ih =>
      simp only [importedRuns, designatedRuns, List.map_cons] at ih ⊢
      rw [run.imported_eq_designated, ih]

theorem importedRuns_labels
    (runs : List (PredictionRecordsWithMeasurement s design grid)) :
    (importedRuns runs).map Prod.fst = runs.map (·.label) := by
  simp [importedRuns, PredictionRecordsWithMeasurement.imported]

/-- Quantity preservation is a consequence of the importer equality, not a
premise. All compatibility checks and the cell-mean-then-minimum calculation
are the existing definition's checks and calculation. -/
theorem quantity_eq (runs : List (PredictionRecordsWithMeasurement s design grid))
    (meaning : MeasurementMeaning) :
    meaning.quantity (importedRuns runs) = meaning.quantity (designatedRuns runs) := by
  rw [importedRuns_eq_designatedRuns]

theorem reportedHolds_iff (runs : List (PredictionRecordsWithMeasurement s design grid))
    (observation : ReportedObservation) :
    ReportedHolds observation (importedRuns runs) ↔
      ReportedHolds observation (designatedRuns runs) := by
  rw [importedRuns_eq_designatedRuns]

/-- A family may have any finite number of runs. Its record route is optional;
paper-reported aggregates can continue to use `DesignatedRuns` directly. -/
structure Family where
  {examples : ℕ}
  {classes : ℕ}
  {checkpoints : ℕ}
  {rates : ℕ}
  {decays : ℕ}
  {unit : BudgetUnit}
  {evaluation : EvaluationSet examples classes}
  {design : Design unit checkpoints}
  {grid : ParameterGrid rates decays}
  runs : List (PredictionRecordsWithMeasurement evaluation design grid)

def Family.imported (family : Family) : DesignatedRuns :=
  { runs := importedRuns family.runs }

def Family.designated (family : Family) : DesignatedRuns :=
  { runs := designatedRuns family.runs }

theorem Family.reportedHolds_iff (family : Family) (observation : ReportedObservation) :
    ReportedHolds observation family.imported.runs ↔
      ReportedHolds observation family.designated.runs :=
  _root_.AdamW.Execution.ReportedRecordTransport.reportedHolds_iff family.runs observation

/-- Apply the existing paper interval theorem to the quantities of the same
designated measurement functions that the prediction records identify. The
two reported-observation hypotheses are additional to the explicit
record-to-designated-measurement premises in both families. -/
theorem adamw_below_adam_of_records (adam adamw : Family)
    (ha : ReportedHolds Paper.f2AdamMin adam.imported.runs)
    (hw : ReportedHolds Paper.f2AdamwMin adamw.imported.runs) :
    ∃ qa qw : ℚ,
      Paper.f2AdamMin.meaning.quantity adam.designated.runs = some qa ∧
      Paper.f2AdamwMin.meaning.quantity adamw.designated.runs = some qw ∧
      qw < qa ∧ -5 / 4 ≤ qw - qa ∧ qw - qa ≤ -3 / 4 ∧
      3 / 19 ≤ relativeImprovement qa qw ∧ relativeImprovement qa qw ≤ 1 / 4 := by
  exact Paper.adamw_below_adam adam.designated adamw.designated
    ((adam.reportedHolds_iff Paper.f2AdamMin).mp ha)
    ((adamw.reportedHolds_iff Paper.f2AdamwMin).mp hw)

end AdamW.Execution.ReportedRecordTransport
