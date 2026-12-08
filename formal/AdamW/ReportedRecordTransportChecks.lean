import AdamW.ReportedRecordTransport
import AdamW.ExecutionReportedChecks

/-!
# Synthetic checks of the reusable prediction-record transport

The records and readings here are synthetic. They exercise the existing
prediction-record importer and reported quantity without a decoded historical
document, an execution assertion, or a new measurement definition.
-/

namespace AdamW.Execution.ReportedRecordTransport.Checks

open ExperimentComparisons ExperimentDesign
open ExperimentComparisons.Examples (evaluation grid)
open ExperimentDesign.Examples (finalDesign)

/-- Complete ranked predictions for the existing four-example synthetic run. -/
def fixtureMeasure (i : Fin 2 × Fin 3 × Fin 4) : RankedPredictions 4 6 :=
  (ReportedChecks.run.curves i.1 i.2.1).predictions i.2.2

def fixtureRecords : RecordPremise.PredictionRecords evaluation finalDesign grid where
  method := .adamw
  convention := .normalizedDecay
  entries i := ⟨.complete, some (fixtureMeasure i)⟩

theorem fixture_measures :
    fixtureRecords.Measures ⟨.adamw, .normalizedDecay⟩ fixtureMeasure :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

def fixtureRun (id seed : ℕ) :
    PredictionRecordsWithMeasurement evaluation finalDesign grid :=
  { label := ⟨id, seed⟩
    records := fixtureRecords
    designation := ⟨.adamw, .normalizedDecay⟩
    measure := fixtureMeasure
    premise := fixture_measures }

theorem designated_is_fixture (id seed : ℕ) :
    (fixtureRun id seed).designated = (⟨id, seed⟩, ReportedChecks.run) := by
  rfl

/-- The imported table and the designated measurement function give the same
nonzero synthetic quantity. -/
theorem one_run_quantity :
    ReportedChecks.meaning.quantity (importedRuns [fixtureRun 0 0]) = some 25 ∧
      ReportedChecks.meaning.quantity (designatedRuns [fixtureRun 0 0]) = some 25 := by
  have hq : ReportedChecks.meaning.quantity
      (designatedRuns [fixtureRun 0 0]) = some 25 := by
    rw [show designatedRuns [fixtureRun 0 0] =
      [(⟨0, 0⟩, ReportedChecks.run)] by
        simp [designatedRuns, designated_is_fixture]]
    exact ReportedChecks.quantity_value
  exact ⟨(quantity_eq [fixtureRun 0 0] ReportedChecks.meaning).trans hq, hq⟩

/-- Distinct IDs retain identical outcomes in the mean. -/
theorem equal_outcomes_accepted :
    ({ ReportedChecks.meaning with seeds := .mean [0, 1] } : MeasurementMeaning).quantity
      (importedRuns [fixtureRun 10 0, fixtureRun 20 1]) = some 25 := by
  have hq : ({ ReportedChecks.meaning with seeds := .mean [0, 1] } :
      MeasurementMeaning).quantity
      (designatedRuns [fixtureRun 10 0, fixtureRun 20 1]) = some 25 := by
    rw [show designatedRuns [fixtureRun 10 0, fixtureRun 20 1] =
      [(⟨10, 0⟩, ReportedChecks.run), (⟨20, 1⟩, ReportedChecks.run)] by
        simp [designatedRuns, designated_is_fixture]]
    exact ReportedChecks.equal_outcomes_accepted.1
  exact (quantity_eq [fixtureRun 10 0, fixtureRun 20 1] _).trans hq

/-- A repeated execution identifier is rejected before aggregation. -/
theorem repeated_identifier_rejected :
    ({ ReportedChecks.meaning with seeds := .mean [0, 1] } : MeasurementMeaning).quantity
      (importedRuns [fixtureRun 10 0, fixtureRun 10 1]) = none := by
  apply MeasurementMeaning.quantity_eq_none_of_repeated
  change ¬ RunsDistinct
      [(⟨10, 0⟩, (fixtureRun 10 0).importedExperiment),
       (⟨10, 1⟩, (fixtureRun 10 1).importedExperiment)]
  exact not_runsDistinct_repeated 10 0 1
    (fixtureRun 10 0).importedExperiment (fixtureRun 10 1).importedExperiment

def missingRecords : RecordPremise.PredictionRecords evaluation finalDesign grid :=
  { fixtureRecords with
    entries := fun i => if i = (0, 0, 0) then ⟨.failed, none⟩ else fixtureRecords.entries i }

/-- A missing or failed declared slot cannot satisfy the precise record premise. -/
theorem missing_slot_rejected :
    ¬ missingRecords.Measures ⟨.adamw, .normalizedDecay⟩ fixtureMeasure := by
  intro h
  have hp := (h.supplies (0, 0, 0)).2
  simp [missingRecords] at hp

end AdamW.Execution.ReportedRecordTransport.Checks
