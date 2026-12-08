import ModernTop1

/-!
Small exact-score regressions for the pinned TorchLean Top1 path.
These do not establish binary-score equivalence.
-/

namespace ModernTop1

private def uniqueScores : Array ℚ := #[0, 8, 1, 2, 3, 4, 5, 6, 7, 1]
private def tiedScores : Array ℚ := #[0, 8, 1, 8, 3, 4, 5, 6, 7, 1]

theorem unique_maximum_check :
    match rowTop1 (.scores uniqueScores) with
    | .ok selected => selected = (1 : Fin 10)
    | .error _ => False := by
  change (1 : Fin 10) = 1
  rfl

theorem first_tie_check :
    match rowTop1 (.scores tiedScores) with
    | .ok selected => selected = (1 : Fin 10)
    | .error _ => False := by
  change (1 : Fin 10) = 1
  rfl

theorem typed_tensor_check :
    match rowTop1 (.tensor (TorchLean.Tensor.from
      (#[0, 8, 1, 8, 3, 4, 5, 6, 7, 1] : Array ℚ))) with
    | .ok selected => selected = (1 : Fin 10)
    | .error _ => False := by
  change (1 : Fin 10) = 1
  rfl

theorem empty_scores_check :
    match rowTop1 (.scores (#[] : Array ℚ)) with
    | .error .empty => True
    | _ => False := by
  change True
  exact True.intro

theorem wrong_class_count_check :
    match rowTop1 (.scores (#[1, 2] : Array ℚ)) with
    | .error (.wrongClassCount 2) => True
    | _ => False := by
  change True
  exact True.intro

theorem missing_score_check :
    match rowTop1 .missing with
    | .error .missing => True
    | _ => False := by
  change True
  exact True.intro

theorem nonfinite_score_check :
    match rowTop1 .nonfinite with
    | .error .nonfinite => True
    | _ => False := by
  change True
  exact True.intro

theorem computation_failure_check :
    match rowTop1 (.computationFailed "graph failure") with
    | .error (.computationFailed "graph failure") => True
    | _ => False := by
  change True
  exact True.intro

/-- Three indexed rows, with the third label differing from the selected
class. The finite count is one and the fraction is exactly one third. -/
private def sampleRows : Fin 3 → ScoreRow := fun i =>
  if i.val = 1 then .scores tiedScores else .scores uniqueScores

private def sampleTargets : Fin 3 → Fin 10 := fun i =>
  if i.val = 2 then 2 else 1

theorem different_label_count_check :
    match evaluate (by decide) sampleRows sampleTargets with
    | .ok result => mistakeCount result = 1 ∧ errorFraction result = 1 / 3
    | .error _ => False := by
  change (1 : Nat) = 1 ∧ (1 / 3 : ℚ) = 1 / 3
  exact ⟨rfl, rfl⟩

private def oneMissing : Fin 2 → ScoreRow := fun i =>
  if i.val = 0 then .scores uniqueScores else .missing

theorem missing_row_fails_check :
    match evaluate (by decide) oneMissing (fun _ => (1 : Fin 10)) with
    | .error (index, .missing) => index.val = 1
    | _ => False := by
  change (1 : Nat) = 1
  rfl

private def oneNonfinite : Fin 2 → ScoreRow := fun i =>
  if i.val = 0 then .scores uniqueScores else .nonfinite

theorem nonfinite_row_fails_check :
    match evaluate (by decide) oneNonfinite (fun _ => (1 : Fin 10)) with
    | .error (index, .nonfinite) => index.val = 1
    | _ => False := by
  change (1 : Nat) = 1
  rfl

private def oneComputationFailure : Fin 2 → ScoreRow := fun i =>
  if i.val = 0 then .scores uniqueScores else .computationFailed "graph failure"

theorem computation_failure_row_fails_check :
    match evaluate (by decide) oneComputationFailure (fun _ => (1 : Fin 10)) with
    | .error (index, .computationFailed "graph failure") => index.val = 1
    | _ => False := by
  change (1 : Nat) = 1
  rfl

end ModernTop1
