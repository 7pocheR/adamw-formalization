import AdamW.ExecutionImportDeclaredAgreement
import AdamW.ExecutionImportDeclaredMeasurementOneCellChecks

/-!
# Agreement checks using the decoded synthetic observation

The value comes from the one-cell byte-input fixture through the same importer
and measurement function as the replication interface. These checks distinguish
numerical disagreement from import failure and incompatible meanings. The
reported locations and intervals below are synthetic; none is paper evidence
or a premise that an experiment was executed.
-/

namespace AdamW.Execution.ImportDeclaredAgreementChecks

open ExperimentDesign
open ImportDeclaredMeasurementChecks (oneCellMeaning oneCellMeasure)

def reported (q : ℚ) : ReportedObservation :=
  ⟨⟨"synthetic", "synthetic", "", "exact-value fixture"⟩,
    oneCellMeaning, .figure q q (le_refl q) "Synthetic exact value, not a figure reading."⟩

def zeroTolerance : Tolerance := ⟨0, le_refl 0, "Exact synthetic comparison."⟩
def quarterTolerance : Tolerance :=
  ⟨1 / 4, by norm_num, "Synthetic test of the declared tolerance boundary."⟩

def compare (inputs : List (ℕ × DeclaredGridInput 1 1))
    (observation : ReportedObservation) (tolerance : Tolerance) : Option (ℚ × Bool) :=
  (readDeclaredAgreement ImportSynthetic.expected ImportExpectedChecks.designation
    ImportExpectedChecks.designation_agrees.1 ImportDeclaredGridChecks.experiment
    ImportDeclaredGridChecks.experiment_valid inputs oneCellMeaning observation tolerance).map
      (fun pair => (pair.1.value, pair.2))

theorem compare_of_measurement (inputs : List (ℕ × DeclaredGridInput 1 1))
    (observation : ReportedObservation) (tolerance : Tolerance) (q : ℚ)
    (h : oneCellMeasure inputs oneCellMeaning = some q) :
    compare inputs observation tolerance =
      some (q, decide (Agrees observation ⟨oneCellMeaning, q⟩ tolerance)) := by
  unfold compare readDeclaredAgreement
  rw [readDeclaredReplication_eq]
  change (((oneCellMeasure inputs oneCellMeaning).map
    (fun v => (⟨oneCellMeaning, v⟩ : ReplicatedQuantity))).map
      (fun v => (v, decide (Agrees observation v tolerance)))).map
        (fun pair => (pair.1.value, pair.2)) = _
  rw [h]
  rfl

theorem compare_of_rejected (inputs : List (ℕ × DeclaredGridInput 1 1))
    (observation : ReportedObservation) (tolerance : Tolerance)
    (h : oneCellMeasure inputs oneCellMeaning = none) :
    compare inputs observation tolerance = none := by
  unfold compare readDeclaredAgreement
  rw [readDeclaredReplication_eq]
  change (((oneCellMeasure inputs oneCellMeaning).map
    (fun v => (⟨oneCellMeaning, v⟩ : ReplicatedQuantity))).map
      (fun v => (v, decide (Agrees observation v tolerance)))).map
        (fun pair => (pair.1.value, pair.2)) = _
  rw [h]
  rfl

/-- The accepted bytes compute 3/4; exact comparison preserves that value. -/
theorem exact_agreement :
    compare [(1, ImportDeclaredGridChecks.input)] (reported (3 / 4)) zeroTolerance =
      some (3 / 4, true) := by
  rw [compare_of_measurement _ _ _ _ ImportDeclaredMeasurementChecks.single_run_measurement]
  decide +kernel

/-- Disagreement is an accepted computed result, not an import failure. -/
theorem numerical_disagreement :
    compare [(1, ImportDeclaredGridChecks.input)] (reported (1 / 2)) zeroTolerance =
      some (3 / 4, false) := by
  rw [compare_of_measurement _ _ _ _ ImportDeclaredMeasurementChecks.single_run_measurement]
  decide +kernel

/-- An explicitly supplied tolerance can cover the numerical gap. -/
theorem declared_tolerance :
    compare [(1, ImportDeclaredGridChecks.input)] (reported (1 / 2)) quarterTolerance =
      some (3 / 4, true) := by
  rw [compare_of_measurement _ _ _ _ ImportDeclaredMeasurementChecks.single_run_measurement]
  decide +kernel

/-- A numerical tolerance does not make a different coordinate declaration agree. -/
theorem changed_coordinate_disagrees :
    compare [(1, ImportDeclaredGridChecks.input)]
      { reported (3 / 4) with
        meaning := { oneCellMeaning with learningRates := .values [1 / 5] } }
      quarterTolerance = some (3 / 4, false) := by
  rw [compare_of_measurement _ _ _ _ ImportDeclaredMeasurementChecks.single_run_measurement]
  decide +kernel

/-- A rejected seed designation stays a failed import under every comparison. -/
theorem rejected_input_stays_none (observation : ReportedObservation) (tolerance : Tolerance) :
    compare [(1, { ImportDeclaredGridChecks.input with seed := "other" })]
      observation tolerance = none :=
  compare_of_rejected _ _ _ ImportDeclaredMeasurementChecks.rejected_inputs.2

end AdamW.Execution.ImportDeclaredAgreementChecks
