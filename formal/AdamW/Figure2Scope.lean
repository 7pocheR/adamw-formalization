import AdamW.ExecutionPaperInputs

/-!
A finite-surface counterexample to a stronger reading of the Figure 2 grid-minimum
comparison. These rational scores are synthetic mathematical values, not historical
measurements, replicated training results, population statements, or a realization
of `DesignatedRuns`. The two minima use the existing reported reading intervals and
the existing finite `minimumValue`; neither reading determines every matched cell.
-/

namespace AdamW.Figure2Scope

open ExperimentComparisons

/-- Indices of the 11 learning rates and 11 decay settings in each Figure 2 panel. -/
abbrev GridCell := Fin 11 × Fin 11

theorem grid_cardinality : (Finset.univ : Finset GridCell).card = 121 := by
  simp [GridCell, Fintype.card_prod]

def bestCell : GridCell := (0, 0)
def worseCell : GridCell := (0, 1)

theorem best_ne_worse : bestCell ≠ worseCell := by decide

/-- Synthetic Adam percent-error surface; this is not a reconstructed panel. -/
def adamError (cell : GridCell) : ℚ :=
  if cell = worseCell then 5 else 19 / 4

/-- Synthetic AdamW percent-error surface on the same grid. -/
def adamwError (cell : GridCell) : ℚ :=
  if cell = worseCell then 6 else 15 / 4

theorem adam_bounds (cell : GridCell) :
    0 ≤ adamError cell ∧ adamError cell ≤ 100 := by
  by_cases h : cell = worseCell
  · simp [adamError, h] <;> norm_num
  · simp [adamError, h] <;> norm_num

theorem adamw_bounds (cell : GridCell) :
    0 ≤ adamwError cell ∧ adamwError cell ≤ 100 := by
  by_cases h : cell = worseCell
  · simp [adamwError, h] <;> norm_num
  · simp [adamwError, h] <;> norm_num

private theorem adam_at_best : adamError bestCell = 19 / 4 := by
  simp [adamError, best_ne_worse]

private theorem adamw_at_best : adamwError bestCell = 15 / 4 := by
  simp [adamwError, best_ne_worse]

private theorem adam_lower (cell : GridCell) : (19 / 4 : ℚ) ≤ adamError cell := by
  by_cases h : cell = worseCell
  · simp [adamError, h] <;> norm_num
  · simp [adamError, h] <;> norm_num

private theorem adamw_lower (cell : GridCell) : (15 / 4 : ℚ) ≤ adamwError cell := by
  by_cases h : cell = worseCell
  · simp [adamwError, h] <;> norm_num
  · simp [adamwError, h] <;> norm_num

theorem adam_minimum :
    minimumValue (Finset.univ : Finset GridCell) adamError = some (19 / 4) := by
  apply (minimumValue_eq_some_iff _ _ _).2
  refine ⟨bestCell, ⟨Finset.mem_univ _, ?_⟩, adam_at_best⟩
  intro cell _
  rw [adam_at_best]
  exact adam_lower cell

theorem adamw_minimum :
    minimumValue (Finset.univ : Finset GridCell) adamwError = some (15 / 4) := by
  apply (minimumValue_eq_some_iff _ _ _).2
  refine ⟨bestCell, ⟨Finset.mem_univ _, ?_⟩, adamw_at_best⟩
  intro cell _
  rw [adamw_at_best]
  exact adamw_lower cell

theorem adam_reading_admits :
    Execution.Paper.f2AdamMin.reading.Admits (19 / 4) := by
  norm_num [Execution.Paper.f2AdamMin, Execution.Paper.contourObservation,
    Execution.Reading.Admits, Execution.Reading.lower, Execution.Reading.upper]

theorem adamw_reading_admits :
    Execution.Paper.f2AdamwMin.reading.Admits (15 / 4) := by
  norm_num [Execution.Paper.f2AdamwMin, Execution.Paper.contourObservation,
    Execution.Reading.Admits, Execution.Reading.lower, Execution.Reading.upper]

/-- At a matched grid cell distinct from `bestCell`, AdamW is strictly worse. -/
theorem adamw_worse_at_other_cell : adamError worseCell < adamwError worseCell := by
  norm_num [adamError, adamwError]

/-- Even bounded surfaces with admitted, strictly ordered Figure 2 minima need not
have AdamW error no greater than Adam error at every matched grid setting. -/
theorem admitted_minima_do_not_imply_pointwise :
    ¬ (∀ (a w : GridCell → ℚ),
      (∀ cell, 0 ≤ a cell ∧ a cell ≤ 100) →
      (∀ cell, 0 ≤ w cell ∧ w cell ≤ 100) →
      (∃ qa qw : ℚ,
        minimumValue (Finset.univ : Finset GridCell) a = some qa ∧
        minimumValue (Finset.univ : Finset GridCell) w = some qw ∧
        Execution.Paper.f2AdamMin.reading.Admits qa ∧
        Execution.Paper.f2AdamwMin.reading.Admits qw ∧ qw < qa) →
      ∀ cell, w cell ≤ a cell) := by
  intro implication
  have hadmitted :
      ∃ qa qw : ℚ,
        minimumValue (Finset.univ : Finset GridCell) adamError = some qa ∧
        minimumValue (Finset.univ : Finset GridCell) adamwError = some qw ∧
        Execution.Paper.f2AdamMin.reading.Admits qa ∧
        Execution.Paper.f2AdamwMin.reading.Admits qw ∧ qw < qa := by
    refine ⟨19 / 4, 15 / 4, adam_minimum, adamw_minimum,
      adam_reading_admits, adamw_reading_admits, ?_⟩
    norm_num
  have hpointwise := implication adamError adamwError adam_bounds adamw_bounds hadmitted
  exact (not_le.mpr adamw_worse_at_other_cell) (hpointwise worseCell)

end AdamW.Figure2Scope
