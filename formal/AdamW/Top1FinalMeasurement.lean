import AdamW.ExecutionPaperInputs

/-!
Top-1 error at the final eligible checkpoint. Supplied classifications are
observations, not assertions about program execution or evidence provenance.
No ranks beyond the predicted class are required for this measurement.
-/

namespace AdamW.Execution.Top1FinalMeasurement

open ExperimentComparisons ExperimentDesign

variable {n classes k r d : ℕ} {unit : BudgetUnit}
  {s : EvaluationSet n classes} {design : Design unit k}
  {grid : ParameterGrid r d}

/-- One supplied final-checkpoint Top-1 prediction table on the shared grid. -/
structure Run (n classes r d : ℕ) where
  label : RunLabel
  method : Method
  coefficientConvention : CoefficientConvention
  predictions : (Fin r × Fin d) → Fin n → Fin classes

/-- Number of incorrect classifications on the actual evaluation set. -/
def errorCount (s : EvaluationSet n classes) (predictions : Fin n → Fin classes) : ℕ :=
  ∑ i : Fin n, if predictions i ≠ s.target i then 1 else 0

/-- A fraction, with denominator equal to the number of evaluation examples. -/
def rate (s : EvaluationSet n classes) (predictions : Fin n → Fin classes) : ℚ :=
  (errorCount s predictions : ℚ) / n

theorem errorCount_ranked (s : EvaluationSet n classes)
    (p : RankedPredictions n classes) :
    errorCount s (fun i => p.rank i 0) = top1ErrorCount s p := rfl

theorem rate_ranked (s : EvaluationSet n classes)
    (p : RankedPredictions n classes) :
    rate s (fun i => p.rank i 0) = (checkedCounts s p).rate .top1 := rfl

/-- The final eligible index depends on the plan, never on predictions. -/
def finalCheckpoint (h : design.plan.eligible.Nonempty) : Fin k :=
  design.plan.eligible.max' h

theorem finalCheckpoint_eligible (h : design.plan.eligible.Nonempty) :
    finalCheckpoint (design := design) h ∈ design.plan.eligible :=
  Finset.max'_mem _ _

theorem finalCheckpoint_maximal (h : design.plan.eligible.Nonempty)
    {j : Fin k} (hj : j ∈ design.plan.eligible) :
    j ≤ finalCheckpoint (design := design) h :=
  Finset.le_max' _ j hj

/-- A repeated execution identifier is rejected, regardless of predictions. -/
def distinctExecutionIds (runs : List (Run n classes r d)) : Prop :=
  runs.Pairwise fun a b => a.label.executionId ≠ b.label.executionId

instance (runs : List (Run n classes r d)) : Decidable (distinctExecutionIds runs) :=
  inferInstanceAs (Decidable (List.Pairwise _ _))

def FitsRun (μ : MeasurementMeaning) (run : Run n classes r d) : Prop :=
  run.method = μ.method ∧ IfDeclared μ.conventions (run.coefficientConvention ∈ ·)

instance (μ : MeasurementMeaning) (run : Run n classes r d) : Decidable (FitsRun μ run) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The selected endpoint budget is the same for every cell and every run. -/
def FitsEndpoints (μ : MeasurementMeaning) (runs : List (Run n classes r d))
    (h : design.plan.eligible.Nonempty) : Prop :=
  IfDeclared μ.plan.endpointBudget fun b =>
    ∀ run ∈ runs, ∀ cell ∈ μ.domain.cells grid,
      design.plan.budget (finalCheckpoint (design := design) h) = b

instance (μ : MeasurementMeaning) (runs : List (Run n classes r d))
    (h : design.plan.eligible.Nonempty) : Decidable (FitsEndpoints (design := design) (grid := grid) μ runs h) :=
  inferInstanceAs (Decidable (IfDeclared _ _))

/-- The same seed convention, execution identities, run labels and setting
checks used by the ranked route, restricted to a Top-1 final-endpoint meaning. -/
def Accepts (μ : MeasurementMeaning) (runs : List (Run n classes r d)) : Prop :=
  μ.metric = .top1 ∧ design.rule = .finalEligible ∧
    (μ.seeds.Fits (runs.map (·.label.seed)) ∧ distinctExecutionIds runs) ∧
    (∀ run ∈ runs, FitsRun μ run) ∧ μ.FitsSetting s unit design grid

instance (μ : MeasurementMeaning) (runs : List (Run n classes r d)) :
    Decidable (Accepts (s := s) (design := design) (grid := grid) μ runs) :=
  inferInstanceAs (Decidable (_ ∧ _))

def cellScore (μ : MeasurementMeaning) (runs : List (Run n classes r d))
    (cell : Fin r × Fin d) : ℚ :=
  μ.unit.scale * (seedMean (runs.map fun run => rate s (run.predictions cell))).getD 0

/-- The minimum of mean final Top-1 rates over the declared selected cells.
Every invalid declaration and empty eligible or cell domain returns `none`. -/
def quantity (μ : MeasurementMeaning) (runs : List (Run n classes r d)) : Option ℚ :=
  if Accepts (s := s) (design := design) (grid := grid) μ runs then
    if h : design.plan.eligible.Nonempty then
      if FitsEndpoints (design := design) (grid := grid) μ runs h then
        minimumValue (μ.domain.cells grid) (cellScore (s := s) μ runs)
      else none
    else none
  else none

theorem quantity_none_of_not_accepts (μ : MeasurementMeaning) (runs : List (Run n classes r d))
    (h : ¬ Accepts (s := s) (design := design) (grid := grid) μ runs) :
    quantity (s := s) (design := design) (grid := grid) μ runs = none := by
  simp [quantity, h]

theorem quantity_none_of_empty_eligible (μ : MeasurementMeaning)
    (runs : List (Run n classes r d)) (h : design.plan.eligible = ∅) :
    quantity (s := s) (design := design) (grid := grid) μ runs = none := by
  simp [quantity, h]

theorem quantity_none_of_empty_cells (μ : MeasurementMeaning)
    (runs : List (Run n classes r d)) (h : μ.domain.cells grid = ∅) :
    quantity (s := s) (design := design) (grid := grid) μ runs = none := by
  simp [quantity, h, minimumValue]

theorem quantity_none_of_repeated (μ : MeasurementMeaning)
    (runs : List (Run n classes r d)) (h : ¬ distinctExecutionIds runs) :
    quantity (s := s) (design := design) (grid := grid) μ runs = none := by
  apply quantity_none_of_not_accepts
  exact fun ha => h ha.2.2.1.2

/-- Forget the unused four ranks of each final selected ranked prediction. -/
def projectRun (h : design.plan.eligible.Nonempty)
    (p : RunLabel × Experiment s design grid) : Run n classes r d where
  label := p.1
  method := p.2.method
  coefficientConvention := p.2.coefficientConvention
  predictions cell i :=
    ((p.2.curves cell.1 cell.2).predictions (finalCheckpoint (design := design) h)).rank i 0

def projectRuns (h : design.plan.eligible.Nonempty)
    (runs : List (RunLabel × Experiment s design grid)) : List (Run n classes r d) :=
  runs.map (projectRun h)

theorem checkpoint_eq_final (e : Experiment s design grid)
    (h : design.plan.eligible.Nonempty) (hr : design.rule = .finalEligible)
    (cell : Fin r × Fin d) :
    e.checkpoint h cell.1 cell.2 = finalCheckpoint (design := design) h := by
  have hs := e.checkpoint_selected h cell.1 cell.2
  simpa [selectIndex, hr, lastIndex, h, finalCheckpoint] using hs.symm

theorem projectRun_rate (e : Experiment s design grid) (label : RunLabel)
    (h : design.plan.eligible.Nonempty) (hr : design.rule = .finalEligible)
    (cell : Fin r × Fin d) :
    rate s ((projectRun h (label, e)).predictions cell) =
      (e.surface h).rate .top1 cell.1 cell.2 := by
  change rate s (fun i => ((e.curves cell.1 cell.2).predictions
    (finalCheckpoint (design := design) h)).rank i 0) =
      (checkedCounts s ((e.curves cell.1 cell.2).predictions
        (e.checkpoint h cell.1 cell.2))).rate .top1
  rw [checkpoint_eq_final e h hr cell]
  exact rate_ranked s _

theorem projectRuns_distinct (runs : List (RunLabel × Experiment s design grid))
    (h : design.plan.eligible.Nonempty) :
    distinctExecutionIds (projectRuns h runs) ↔ RunsDistinct runs := by
  induction runs with
  | nil => simp [distinctExecutionIds, projectRuns, RunsDistinct]
  | cons p ps ih =>
      simp only [projectRuns, List.map_cons, distinctExecutionIds, RunsDistinct,
        List.pairwise_cons, List.mem_map]
      constructor
      · rintro ⟨hp, ht⟩
        refine ⟨?_, ih.mp ht⟩
        intro q hq
        exact hp (projectRun h q) ⟨q, hq, rfl⟩
      · rintro ⟨hp, ht⟩
        refine ⟨?_, ih.mpr ht⟩
        intro q hq
        obtain ⟨x, hx, rfl⟩ := hq
        exact hp x hx

theorem projectRuns_accepts (μ : MeasurementMeaning)
    (runs : List (RunLabel × Experiment s design grid))
    (h : design.plan.eligible.Nonempty) (hm : μ.metric = .top1)
    (hr : design.rule = .finalEligible) :
    Accepts (s := s) (design := design) (grid := grid) μ (projectRuns h runs) ↔
      μ.Accepts runs := by
  have hseeds : (projectRuns h runs).map (fun x => x.label.seed) =
      runs.map (fun p => p.1.seed) := by
    simp only [projectRuns, List.map_map]
    apply List.map_congr_left
    intro p hp
    rfl
  simp only [Accepts, hm, hr, true_and, MeasurementMeaning.Accepts,
    projectRuns_distinct]
  constructor
  · rintro ⟨⟨hs, hd⟩, hf, hset⟩
    refine ⟨⟨?_, hd⟩, ?_, hset⟩
    · rw [hseeds] at hs
      exact hs
    · intro p hp
      exact (show FitsRun μ (projectRun h p) from hf _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  · rintro ⟨⟨hs, hd⟩, hf, hset⟩
    refine ⟨⟨?_, hd⟩, ?_, hset⟩
    · rw [hseeds]
      exact hs
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hf q hq

theorem projectRuns_endpoints (μ : MeasurementMeaning)
    (runs : List (RunLabel × Experiment s design grid))
    (h : design.plan.eligible.Nonempty) (hr : design.rule = .finalEligible) :
    FitsEndpoints (design := design) (grid := grid) μ (projectRuns h runs) h ↔
      μ.FitsEndpoints runs h := by
  unfold FitsEndpoints MeasurementMeaning.FitsEndpoints IfDeclared
  constructor
  · intro hf b hb p hp cell hc
    simpa only [checkpoint_eq_final p.2 h hr cell] using
      hf b hb (projectRun h p) (List.mem_map.mpr ⟨p, hp, rfl⟩) cell hc
  · intro hf b hb p hp cell hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simpa only [checkpoint_eq_final q.2 h hr cell] using hf b hb q hq cell hc

theorem projectRuns_score (μ : MeasurementMeaning)
    (runs : List (RunLabel × Experiment s design grid))
    (h : design.plan.eligible.Nonempty) (hm : μ.metric = .top1)
    (hr : design.rule = .finalEligible) (cell : Fin r × Fin d) :
    cellScore (s := s) μ (projectRuns h runs) cell =
      Execution.cellScore μ.metric μ.unit runs h cell := by
  have hv : ((projectRuns h runs).map fun run => rate s (run.predictions cell)) =
      runs.map fun p => (p.2.surface h).rate μ.metric cell.1 cell.2 := by
    simp only [projectRuns, List.map_map]
    apply List.map_congr_left
    intro p hp
    simpa [hm] using projectRun_rate p.2 p.1 h hr cell
  simp only [cellScore, Execution.cellScore, hv]

/-- Equality includes rejection, seed/run multiplicity and the selected-cell
minimum. No premise equates the two computed quantities. -/
theorem projectRuns_quantity (μ : MeasurementMeaning)
    (runs : List (RunLabel × Experiment s design grid))
    (h : design.plan.eligible.Nonempty) (hm : μ.metric = .top1)
    (hr : design.rule = .finalEligible) :
    quantity (s := s) (design := design) (grid := grid) μ (projectRuns h runs) =
      μ.quantity runs := by
  unfold quantity MeasurementMeaning.quantity
  by_cases ha : μ.Accepts runs
  · have ha' := (projectRuns_accepts μ runs h hm hr).mpr ha
    simp only [if_pos ha, if_pos ha', dif_pos h]
    by_cases hf : μ.FitsEndpoints runs h
    · have hf' := (projectRuns_endpoints μ runs h hr).mpr hf
      simp only [if_pos hf, if_pos hf']
      exact congrArg (minimumValue (μ.domain.cells grid))
        (funext fun cell => projectRuns_score μ runs h hm hr cell)
    · have hf' : ¬ FitsEndpoints (design := design) (grid := grid) μ (projectRuns h runs) h :=
        fun hx => hf ((projectRuns_endpoints μ runs h hr).mp hx)
      simp only [if_neg hf, if_neg hf']
  · have ha' : ¬ Accepts (s := s) (design := design) (grid := grid) μ (projectRuns h runs) :=
      fun hx => ha ((projectRuns_accepts μ runs h hm hr).mp hx)
    simp only [if_neg ha, if_neg ha']

theorem ranked_quantity_eq_none_of_empty_eligible (μ : MeasurementMeaning)
    (runs : List (RunLabel × Experiment s design grid))
    (h : design.plan.eligible = ∅) : μ.quantity runs = none := by
  simp [MeasurementMeaning.quantity, h]

/-- Projection is partial precisely when the plan has no final checkpoint. In
that case both measurement routes reject the collection. -/
def projectedQuantity (μ : MeasurementMeaning)
    (runs : List (RunLabel × Experiment s design grid)) : Option ℚ :=
  if h : design.plan.eligible.Nonempty then
    quantity (s := s) (design := design) (grid := grid) μ (projectRuns h runs)
  else none

theorem projectedQuantity_eq_ranked (μ : MeasurementMeaning)
    (runs : List (RunLabel × Experiment s design grid))
    (hm : μ.metric = .top1) (hr : design.rule = .finalEligible) :
    projectedQuantity μ runs = μ.quantity runs := by
  by_cases h : design.plan.eligible.Nonempty
  · simp [projectedQuantity, h, projectRuns_quantity μ runs h hm hr]
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp [projectedQuantity, h, ranked_quantity_eq_none_of_empty_eligible μ runs he]

theorem eligible_of_ranked_quantity {μ : MeasurementMeaning}
    {runs : List (RunLabel × Experiment s design grid)} {q : ℚ}
    (hq : μ.quantity runs = some q) : design.plan.eligible.Nonempty :=
  ((MeasurementMeaning.quantity_eq_some_iff μ runs q).mp hq).2.1

theorem final_rule_of_ranked_quantity {μ : MeasurementMeaning}
    {runs : List (RunLabel × Experiment s design grid)} {q : ℚ}
    (hq : μ.quantity runs = some q) (hr : μ.plan.rule = some .finalEligible) :
    design.rule = .finalEligible := by
  obtain ⟨_, _, hp, _, _⟩ := (MeasurementMeaning.accepts_of_quantity hq).2.2
  obtain ⟨_, _, hrule, _, _⟩ := hp
  exact hrule .finalEligible hr

/-- The existing Figure 2 inference applies to the projected Top-1 quantities
under exactly its reported-observation premises. These remain statements about
the designated historical observations, not observations of a modern program. -/
theorem figure2_projected (adam adamw : DesignatedRuns)
    (ha : ReportedHolds Paper.f2AdamMin adam.runs)
    (hw : ReportedHolds Paper.f2AdamwMin adamw.runs) :
    ∃ qa qw : ℚ,
      projectedQuantity Paper.f2AdamMin.meaning adam.runs = some qa ∧
      projectedQuantity Paper.f2AdamwMin.meaning adamw.runs = some qw ∧
      qw < qa ∧ -5 / 4 ≤ qw - qa ∧ qw - qa ≤ -3 / 4 ∧
      3 / 19 ≤ relativeImprovement qa qw ∧ relativeImprovement qa qw ≤ 1 / 4 := by
  obtain ⟨qa, qw, hqa, hqw, hlt, hlo, hhi, hrlo, hrhi⟩ :=
    Paper.adamw_below_adam adam adamw ha hw
  have hrA : adam.design.rule = .finalEligible :=
    final_rule_of_ranked_quantity hqa rfl
  have hrW : adamw.design.rule = .finalEligible :=
    final_rule_of_ranked_quantity hqw rfl
  refine ⟨qa, qw, ?_, ?_, hlt, hlo, hhi, hrlo, hrhi⟩
  · rw [projectedQuantity_eq_ranked Paper.f2AdamMin.meaning adam.runs (by rfl) hrA]
    exact hqa
  · rw [projectedQuantity_eq_ranked Paper.f2AdamwMin.meaning adamw.runs (by rfl) hrW]
    exact hqw

end AdamW.Execution.Top1FinalMeasurement
