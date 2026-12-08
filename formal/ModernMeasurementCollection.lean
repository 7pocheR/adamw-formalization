import ModernTop1
import AdamW.Top1FinalMeasurement

/-!
Collection of modern Top-1 evaluations into the final Top-1 measurement.

Each designated execution supplies one `ModernTop1.ScoreRow` for every example
at every cell of the shared grid. A cell is evaluated by `ModernTop1.evaluate`
with the evaluation set's own nonempty witness and target function; no other
target is accepted by this interface. A `Top1FinalMeasurement.Run` is
constructed only when every grid cell evaluates successfully. Its prediction
table at a cell is the prediction function of that cell's own successful
evaluation. The construction contains no fallback prediction: extraction from a
cell evaluation requires a proof that the evaluation succeeded. Otherwise the
first failed cell in `gridCells` order is returned with its original failure,
which retains the example index and the row-level reason.

Executions are collected in list order. The first failed execution stops the
collection and is reported with its zero-based position, its label and its
failed cell. Failed evaluations are not filtered, denominators are not
shortened and outcomes are not deduplicated. Repeated identifiers are retained
and left to the existing acceptance checks of the measurement. The collected
runs are passed unchanged to `Top1FinalMeasurement.quantity`.

This component does not establish, by names or metadata: selection of the final
eligible checkpoint whose scores are supplied; the relation between source
programs and the supplied score values; dataset and class encoding; training
state evolution; numerical formats of machine scores; or provenance of actual
executions. Labels, method and convention fields are copied, not authenticated.

In particular, the application must establish that each cell's rows correspond
to its nominal and loaded configuration and that row `i` belongs to example
`s.exampleId i`. One label here identifies a supplied whole-grid table, not
separate training executions at each cell. Distinct table labels alone do not
establish distinct cell-level executions or completeness of the supplied list.
The design, grid and measurement meaning are supplied declarations. Their
acceptance checks do not establish historical use of that protocol. Top-1 uses
the first maximum of the supplied exact rational scores; agreement with a
machine prediction rule, including its treatment of ties, is a separate
obligation.
-/

namespace ModernMeasurementCollection

open AdamW AdamW.Execution AdamW.ExperimentComparisons AdamW.ExperimentDesign

/-- One designated execution: its label, declared method and coefficient
convention, and one score row for every example at every grid cell. The rows
are those of the checkpoint designated by the application; this structure does
not select or certify that checkpoint. -/
structure DesignatedExecution (n r d : Nat) where
  label : RunLabel
  method : Method
  coefficientConvention : CoefficientConvention
  rows : (Fin r × Fin d) → Fin n → ModernTop1.ScoreRow

/-- A failed grid cell with the original failure of its evaluation: the
failing example index and its row-level reason. -/
structure CellFailure (n r d : Nat) where
  cell : Fin r × Fin d
  failure : ModernTop1.EvaluationError n

/-- A failed collection: the zero-based position of the execution in the
designated list, its label, and its first failed cell. -/
structure CollectionFailure (n r d : Nat) where
  position : Nat
  label : RunLabel
  cellFailure : CellFailure n r d

/-- Evaluate one cell's rows with the evaluation set's own nonempty witness and
target function. -/
def cellEvaluation {n : Nat} (s : EvaluationSet n 10) (rows : Fin n → ModernTop1.ScoreRow) :
    Except (ModernTop1.EvaluationError n) (ModernTop1.Evaluation n) :=
  ModernTop1.evaluate s.nonempty rows s.target

/-- The value of a result proved successful. The failure branch is eliminated
by the supplied proof; there is no fallback value. -/
def okValue {ε α : Type} : (result : Except ε α) → (∃ value, result = .ok value) → α
  | .ok value, _ => value
  | .error _, h => False.elim (by
      obtain ⟨_, impossible⟩ := h
      cases impossible)

/-- Extraction returns precisely the value in the successful result. -/
theorem okValue_eq {ε α : Type} (result : Except ε α)
    (h : ∃ value, result = .ok value) :
    result = .ok (okValue result h) := by
  cases result with
  | ok value => rfl
  | error failure =>
      obtain ⟨_, impossible⟩ := h
      cases impossible

/-- A successful cell uses the set's target and selects every supplied row. -/
theorem cellEvaluation_success {n : Nat} (s : EvaluationSet n 10)
    (rows : Fin n → ModernTop1.ScoreRow) (result : ModernTop1.Evaluation n)
    (h : cellEvaluation s rows = .ok result) :
    result.nonempty = s.nonempty ∧ result.target = s.target ∧
      ∀ i, ModernTop1.rowTop1 (rows i) = .ok (result.prediction i) := by
  exact ModernTop1.evaluate_success s.nonempty rows s.target result h

/-- The successful value is the evaluation on this set, with its own predictions. -/
theorem cellEvaluation_result {n : Nat} (s : EvaluationSet n 10)
    (rows : Fin n → ModernTop1.ScoreRow) (result : ModernTop1.Evaluation n)
    (h : cellEvaluation s rows = .ok result) :
    result = ⟨s.nonempty, result.prediction, s.target⟩ := by
  have htarget := (cellEvaluation_success s rows result h).2.1
  cases result with
  | mk nonempty prediction target =>
      cases htarget
      rfl

/-- The exact mismatch count agrees with the saved final Top-1 measurement. -/
theorem cellEvaluation_errorCount {n : Nat} (s : EvaluationSet n 10)
    (rows : Fin n → ModernTop1.ScoreRow) (result : ModernTop1.Evaluation n)
    (h : cellEvaluation s rows = .ok result) :
    Top1FinalMeasurement.errorCount s result.prediction =
      ModernTop1.mistakeCount result := by
  have htarget := (cellEvaluation_success s rows result h).2.1
  unfold Top1FinalMeasurement.errorCount ModernTop1.mistakeCount
  rw [htarget]

/-- The exact rational rate has the same numerator and denominator. -/
theorem cellEvaluation_rate {n : Nat} (s : EvaluationSet n 10)
    (rows : Fin n → ModernTop1.ScoreRow) (result : ModernTop1.Evaluation n)
    (h : cellEvaluation s rows = .ok result) :
    Top1FinalMeasurement.rate s result.prediction =
      ModernTop1.errorFraction result := by
  change (Top1FinalMeasurement.errorCount s result.prediction : ℚ) / n =
    (ModernTop1.mistakeCount result : ℚ) / n
  rw [cellEvaluation_errorCount s rows result h]

/-- Every grid cell once, learning-rate index major and decay index minor. -/
def gridCells (r d : Nat) : List (Fin r × Fin d) :=
  (List.finRange r).flatMap fun a => (List.finRange d).map fun b => (a, b)

/-- No grid cell is omitted from the traversal order. -/
theorem mem_gridCells {r d : Nat} (cell : Fin r × Fin d) : cell ∈ gridCells r d := by
  obtain ⟨a, b⟩ := cell
  exact List.mem_flatMap.mpr
    ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩

/-- The first failed cell in the listed order, with its original failure. -/
def firstFailure {n r d : Nat}
    (results : (Fin r × Fin d) → Except (ModernTop1.EvaluationError n) (ModernTop1.Evaluation n)) :
    List (Fin r × Fin d) → Option (CellFailure n r d)
  | [] => none
  | cell :: rest =>
      match results cell with
      | .error failure => some ⟨cell, failure⟩
      | .ok _ => firstFailure results rest

/-- When no listed cell failed, every listed cell has a successful result. -/
theorem firstFailure_none {n r d : Nat}
    (results : (Fin r × Fin d) → Except (ModernTop1.EvaluationError n) (ModernTop1.Evaluation n))
    (cells : List (Fin r × Fin d)) :
    firstFailure results cells = none → ∀ cell ∈ cells, ∃ value, results cell = .ok value := by
  induction cells with
  | nil =>
      intro _ cell hmem
      cases hmem
  | cons head rest ih =>
      intro h cell hmem
      cases hhead : results head with
      | error failure =>
          simp [firstFailure, hhead] at h
      | ok value =>
          have hrest : firstFailure results rest = none := by
            simpa [firstFailure, hhead] using h
          rcases List.mem_cons.mp hmem with heq | hmem'
          · subst heq
            exact ⟨value, hhead⟩
          · exact ih hrest cell hmem'

/-- A reported first failure is the original error at a listed cell. -/
theorem firstFailure_some {n r d : Nat}
    (results : (Fin r × Fin d) → Except (ModernTop1.EvaluationError n) (ModernTop1.Evaluation n))
    (cells : List (Fin r × Fin d)) (failure : CellFailure n r d) :
    firstFailure results cells = some failure →
      failure.cell ∈ cells ∧ results failure.cell = .error failure.failure := by
  induction cells with
  | nil =>
      intro h
      simp [firstFailure] at h
  | cons head rest ih =>
      intro h
      cases hhead : results head with
      | error err =>
          have heq : (⟨head, err⟩ : CellFailure n r d) = failure := by
            simpa [firstFailure, hhead] using h
          cases heq
          exact ⟨by simp, hhead⟩
      | ok value =>
          have hrest : firstFailure results rest = some failure := by
            simpa [firstFailure, hhead] using h
          obtain ⟨hmem, herr⟩ := ih hrest
          exact ⟨List.mem_cons_of_mem head hmem, herr⟩

/-- One final Top-1 run, constructed only when every grid cell evaluates
successfully; each cell's predictions are those of its own evaluation.
Otherwise the first failed cell is returned with its original failure. -/
def collectRun {n r d : Nat} (s : EvaluationSet n 10) (execution : DesignatedExecution n r d) :
    Except (CellFailure n r d) (Top1FinalMeasurement.Run n 10 r d) :=
  match hfirst : firstFailure (fun cell => cellEvaluation s (execution.rows cell)) (gridCells r d) with
  | some failure => .error failure
  | none => .ok
      { label := execution.label
        method := execution.method
        coefficientConvention := execution.coefficientConvention
        predictions := fun cell =>
          (okValue (cellEvaluation s (execution.rows cell))
            (firstFailure_none _ _ hfirst cell (mem_gridCells cell))).prediction }

/-- A collected run retains its declaration and each cell's actual evaluation. -/
theorem collectRun_success {n r d : Nat} (s : EvaluationSet n 10)
    (execution : DesignatedExecution n r d)
    (run : Top1FinalMeasurement.Run n 10 r d)
    (h : collectRun s execution = .ok run) :
    run.label = execution.label ∧ run.method = execution.method ∧
      run.coefficientConvention = execution.coefficientConvention ∧
      ∀ cell, cellEvaluation s (execution.rows cell) =
        .ok ⟨s.nonempty, run.predictions cell, s.target⟩ := by
  unfold collectRun at h
  split at h
  · cases h
  · have hfirst : firstFailure (fun cell => cellEvaluation s (execution.rows cell))
        (gridCells r d) = none := by
      assumption
    cases h
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro cell
    have hw : ∃ value, cellEvaluation s (execution.rows cell) = .ok value :=
      firstFailure_none _ _ hfirst cell (mem_gridCells cell)
    have hvalue := okValue_eq (cellEvaluation s (execution.rows cell)) hw
    have hresult := cellEvaluation_result s (execution.rows cell)
      (okValue (cellEvaluation s (execution.rows cell)) hw) hvalue
    rw [hresult] at hvalue
    exact hvalue

/-- Every prediction of a collected run is its row's Top-1 selection. -/
theorem collectRun_rowTop1 {n r d : Nat} (s : EvaluationSet n 10)
    (execution : DesignatedExecution n r d)
    (run : Top1FinalMeasurement.Run n 10 r d)
    (h : collectRun s execution = .ok run)
    (cell : Fin r × Fin d) (i : Fin n) :
    ModernTop1.rowTop1 (execution.rows cell i) = .ok (run.predictions cell i) := by
  have hcell := (collectRun_success s execution run h).2.2.2 cell
  exact (cellEvaluation_success s (execution.rows cell)
    ⟨s.nonempty, run.predictions cell, s.target⟩ hcell).2.2 i

/-- Each collected cell has the evaluator's exact count and rational rate. -/
theorem collectRun_count_rate {n r d : Nat} (s : EvaluationSet n 10)
    (execution : DesignatedExecution n r d)
    (run : Top1FinalMeasurement.Run n 10 r d)
    (h : collectRun s execution = .ok run)
    (cell : Fin r × Fin d) :
    ∃ result : ModernTop1.Evaluation n,
      cellEvaluation s (execution.rows cell) = .ok result ∧
      run.predictions cell = result.prediction ∧
      Top1FinalMeasurement.errorCount s (run.predictions cell) =
        ModernTop1.mistakeCount result ∧
      Top1FinalMeasurement.rate s (run.predictions cell) =
        ModernTop1.errorFraction result := by
  have hcell := (collectRun_success s execution run h).2.2.2 cell
  refine ⟨⟨s.nonempty, run.predictions cell, s.target⟩, hcell, rfl, ?_, ?_⟩
  · exact cellEvaluation_errorCount s (execution.rows cell)
      ⟨s.nonempty, run.predictions cell, s.target⟩ hcell
  · exact cellEvaluation_rate s (execution.rows cell)
      ⟨s.nonempty, run.predictions cell, s.target⟩ hcell

/-- A failed collection of one run reports an actual error at that cell. -/
theorem collectRun_error {n r d : Nat} (s : EvaluationSet n 10)
    (execution : DesignatedExecution n r d) (failure : CellFailure n r d)
    (h : collectRun s execution = .error failure) :
    failure.cell ∈ gridCells r d ∧
      cellEvaluation s (execution.rows failure.cell) = .error failure.failure := by
  unfold collectRun at h
  split at h
  · cases h
    exact firstFailure_some (fun cell => cellEvaluation s (execution.rows cell))
      (gridCells r d) _ (by assumption)
  · cases h

/-- Collect the listed executions in order from the given position. The first
failure is returned with its position and label; no execution is skipped. -/
def collectFrom {n r d : Nat} (s : EvaluationSet n 10) :
    Nat → List (DesignatedExecution n r d) →
      Except (CollectionFailure n r d) (List (Top1FinalMeasurement.Run n 10 r d))
  | _, [] => .ok []
  | position, execution :: rest =>
      match collectRun s execution with
      | .error failure => .error ⟨position, execution.label, failure⟩
      | .ok run =>
          match collectFrom s (position + 1) rest with
          | .error failure => .error failure
          | .ok runs => .ok (run :: runs)

/-- Collect a designated list of executions; positions are zero-based. -/
def collectRuns {n r d : Nat} (s : EvaluationSet n 10)
    (executions : List (DesignatedExecution n r d)) :
    Except (CollectionFailure n r d) (List (Top1FinalMeasurement.Run n 10 r d)) :=
  collectFrom s 0 executions

/-- The existing final Top-1 measurement of the collected runs. A collection
failure is returned unchanged; it never becomes a value or a shorter list.
Collection requires every grid cell, including cells outside the measurement's
selected domain. Successful collection may still yield `.ok none` when the
declared measurement is rejected or undefined. -/
def collectedQuantity {n r d k : Nat} {unit : BudgetUnit} (s : EvaluationSet n 10)
    (design : Design unit k) (grid : ParameterGrid r d) (μ : MeasurementMeaning)
    (executions : List (DesignatedExecution n r d)) :
    Except (CollectionFailure n r d) (Option ℚ) :=
  match collectRuns s executions with
  | .error failure => .error failure
  | .ok runs =>
      .ok (Top1FinalMeasurement.quantity (s := s) (design := design) (grid := grid) μ runs)

end ModernMeasurementCollection
