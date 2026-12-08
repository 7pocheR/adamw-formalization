import ModernMeasurementCollection

/-! Small synthetic checks of success-only extraction and failure origin. -/

namespace ModernMeasurementCollectionChecks

open ModernMeasurementCollection

private def twoCellResults (firstFails : Bool) (cell : Fin 1 × Fin 2) :
    Except (ModernTop1.EvaluationError 1) (ModernTop1.Evaluation 1) :=
  if cell.2 = 0 then
    if firstFails then .error (0, .missing)
    else .ok ⟨by decide, fun _ => 0, fun _ => 0⟩
  else .error (0, .nonfinite)

/-- An earlier failed cell determines the reported error. -/
theorem firstFailure_reportsEarlierCell :
    firstFailure (twoCellResults true) (gridCells 1 2) =
    some ⟨(0, 0), (0, .missing)⟩ := by
  rfl

/-- Once the earlier cell succeeds, the later cell's own error is reported. -/
theorem firstFailure_reportsLaterCell :
    firstFailure (twoCellResults false) (gridCells 1 2) =
    some ⟨(0, 1), (0, .nonfinite)⟩ := by
  rfl

end ModernMeasurementCollectionChecks
