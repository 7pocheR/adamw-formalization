import AdamW.ExecutionPaperInputs

/-!
# The premises of the fixed-schedule comparison of Figure 1 admit both orders

STMT-F1-ADAMW-BELOW-ADAM at the fixed learning rate compares the AdamW and the
Adam grid minimum of the left column of Figure 1. `figure1_fixed_undetermined`
shows that the two readings overlap. This module shows more: the two
reported-observation premises themselves are satisfied by designated runs with
AdamW below Adam and by designated runs with Adam below AdamW, so no proof from
these premises decides the order.

The runs are constructed and synthetic: the existing four-example evaluation
set, the declared Figure 1 grid of 11 learning rates and 8 decay coefficients,
one checkpoint at 100 epochs, the declared conditions, and runs whose prediction
table is the same in every cell, with one top-1 error or none. The runs of one
realization have distinct designated execution identifiers; repeated prediction
tables are permitted. The meanings of both observations leave
the seed convention unstated, so a plotted value may be a mean over several runs;
the realizations use means over 13, 17 and 30 runs. They are not statements about
the historical runs; they show that the premises leave the order open.
-/

namespace AdamW.Execution.Paper.Undetermined

open ExperimentComparisons ExperimentDesign
open ExperimentComparisons.Examples (evaluation absentRank correctRank)

/-! ## A defined quantity of runs with equal cell scores -/

section General

variable {n classes k r d : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {grid : ParameterGrid r d}

/-- When the meaning accepts the runs, the endpoint budgets fit, the domain
selects some cell and every cell has the same score, the quantity is that score. -/
theorem quantity_of_constant {μ : MeasurementMeaning} {runs : List (RunLabel × Experiment s design grid)}
    {v : ℚ} (ha : μ.Accepts runs) (he : design.plan.eligible.Nonempty) (hf : μ.FitsEndpoints runs he)
    (hne : (μ.domain.cells grid).Nonempty) (hv : ∀ c, cellScore μ.metric μ.unit runs he c = v) :
    μ.quantity runs = some v := by
  obtain ⟨c, hc⟩ := hne
  exact (μ.quantity_eq_some_iff runs v).mpr ⟨ha, he, hf, c, ⟨hc, fun c' _ => by rw [hv, hv]⟩, hv c⟩

/-- An experiment whose prediction table is the same at every cell and checkpoint. -/
def constantExperiment (method : Method) (convention : CoefficientConvention)
    (p : RankedPredictions n classes) : Experiment s design grid :=
  ⟨method, convention, fun _ _ => ⟨fun _ => p⟩⟩

/-- `m` designated executions with identifiers and seeds `0, ..., m - 1`;
execution `i` has table `table i` in every cell. These are synthetic labels,
not evidence of physical execution or independence. -/
def constantRuns (method : Method) (convention : CoefficientConvention) (m : ℕ)
    (table : ℕ → RankedPredictions n classes) : List (RunLabel × Experiment s design grid) :=
  (List.range m).map fun i => (⟨i, i⟩, constantExperiment method convention (table i))

/-- The cell score of such runs does not depend on the cell. -/
theorem cellScore_constantRuns (metric : ClassificationMetric) (u : ReportedUnit) (method : Method)
    (convention : CoefficientConvention) (m : ℕ) (table : ℕ → RankedPredictions n classes)
    (he : design.plan.eligible.Nonempty) (c : Fin r × Fin d) :
    cellScore metric u (constantRuns (s := s) (design := design) (grid := grid) method convention m table) he c =
      u.scale * (seedMean ((List.range m).map fun i => (checkedCounts s (table i)).rate metric)).getD 0 := by
  simp only [cellScore, constantRuns, List.map_map]
  rfl

end General

/-! ## The Figure 1 setting -/

/-- The declared grid of the Figure 1 panels. -/
def figure1Grid : ParameterGrid 11 8 where
  learningRate i := adamRates.getD i.val 0
  decay j := figure1Decays.getD j.val 0
  learningRate_unique := by
    unfold Function.Injective
    decide +kernel
  decay_unique := by
    unfold Function.Injective
    decide +kernel

/-- One checkpoint at 100 epochs, eligible. -/
def onePlan : CheckpointPlan .epochs 1 where
  budget _ := 100
  budget_nonneg := fun _ => by norm_num
  budget_monotone := fun _ _ _ => le_rfl
  eligible := Finset.univ

/-- The design: final eligible endpoint at 100 epochs and the declared conditions
of Figure 1 with the fixed schedule (the undeclared fields take arbitrary values). -/
def fixedDesign : Design .epochs 1 :=
  ⟨onePlan, 100, by norm_num, fun _ => le_rfl, .finalEligible, ⟨26, 2, 64, 4, 128, 1, true, true, true, .fixed⟩⟩

/-- Ranks with class `0` first and then the classes `1` to `5` except `c + 1`. -/
def omitRank (c : Fin 5) : Fin 5 → Fin 6 := fun j =>
  if j.val = 0 then 0 else if j.val ≤ c.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

theorem omitRank_injective (c : Fin 5) : Function.Injective (omitRank c) := by
  revert c
  unfold Function.Injective
  decide

/-- The prediction table of designated execution `i`: the first example is
ranked wrong when `i < ones` and right otherwise; the other examples are right.
Executions with the same outcome have identical tables. -/
def table (ones : ℕ) (i : ℕ) : RankedPredictions 4 6 where
  rank ex := if ex.val = 0 then (if i < ones then absentRank else correctRank)
    else correctRank
  distinct := by
    intro ex
    split_ifs
    · decide
    · decide
    · decide

/-- `m` runs of the method, the first `ones` of them with one error and the rest
with none. -/
def runs (method : Method) (convention : CoefficientConvention) (m ones : ℕ) :
    List (RunLabel × Experiment evaluation fixedDesign figure1Grid) :=
  constantRuns method convention m (table ones)

theorem eligible : fixedDesign.plan.eligible.Nonempty := ⟨0, Finset.mem_univ _⟩

theorem all_cells (μ : MeasurementMeaning) (h : μ.domain = .all) : (μ.domain.cells figure1Grid).Nonempty :=
  ⟨(0, 0), by rw [h, CellDomain.mem_cells]; rfl⟩

/-- The quantity of the Adam observation for `m` runs with `ones` single errors. -/
theorem adam_quantity (m ones : ℕ) (hs : f1AdamFixedMin.meaning.Accepts (runs .adam .l2 m ones))
    (v : ℚ) (hv : 100 * (seedMean ((List.range m).map fun i =>
      (checkedCounts evaluation (table ones i)).rate .top1)).getD 0 = v) :
    f1AdamFixedMin.meaning.quantity (runs .adam .l2 m ones) = some v :=
  quantity_of_constant hs eligible ((ifDeclared_some _ _).mpr fun _ _ _ _ => rfl) (all_cells _ rfl)
    fun c => (cellScore_constantRuns .top1 .percent .adam .l2 m (table ones) eligible c).trans hv

/-- The quantity of the AdamW observation for `m` runs with `ones` single errors. -/
theorem adamw_quantity (m ones : ℕ) (hs : f1AdamwFixedMin.meaning.Accepts (runs .adamw .normalizedDecay m ones))
    (v : ℚ) (hv : 100 * (seedMean ((List.range m).map fun i =>
      (checkedCounts evaluation (table ones i)).rate .top1)).getD 0 = v) :
    f1AdamwFixedMin.meaning.quantity (runs .adamw .normalizedDecay m ones) = some v :=
  quantity_of_constant hs eligible ((ifDeclared_some _ _).mpr fun _ _ _ _ => rfl) (all_cells _ rfl)
    fun c => (cellScore_constantRuns .top1 .percent .adamw .normalizedDecay m (table ones) eligible c).trans hv

/-- Means of the constructed runs: `3/52`, `7/120` and `1/17` errors per example. -/
theorem means :
    100 * (seedMean ((List.range 13).map fun i => (checkedCounts evaluation (table 3 i)).rate .top1)).getD 0 =
        75 / 13 ∧
      100 * (seedMean ((List.range 30).map fun i => (checkedCounts evaluation (table 7 i)).rate .top1)).getD 0 =
        35 / 6 ∧
      100 * (seedMean ((List.range 17).map fun i => (checkedCounts evaluation (table 4 i)).rate .top1)).getD 0 =
        100 / 17 := by
  decide +kernel

theorem accepts :
    f1AdamFixedMin.meaning.Accepts (runs .adam .l2 30 7) ∧
      f1AdamFixedMin.meaning.Accepts (runs .adam .l2 13 3) ∧
      f1AdamwFixedMin.meaning.Accepts (runs .adamw .normalizedDecay 13 3) ∧
      f1AdamwFixedMin.meaning.Accepts (runs .adamw .normalizedDecay 17 4) := by
  decide +kernel

/-- The premises of the fixed-schedule observations of Figure 1 are satisfied by
designated runs with the AdamW grid minimum below the Adam grid minimum
(`75/13 < 35/6` percent), and by designated runs with the Adam grid minimum below
the AdamW grid minimum (`75/13 < 100/17` percent): they do not determine the
order. -/
theorem figure1_fixed_premises_admit_both_orders :
    (∃ adamFixed adamwFixed : DesignatedRuns,
      ReportedHolds f1AdamFixedMin adamFixed.runs ∧ ReportedHolds f1AdamwFixedMin adamwFixed.runs ∧
      ∃ qa qw, f1AdamFixedMin.meaning.quantity adamFixed.runs = some qa ∧
        f1AdamwFixedMin.meaning.quantity adamwFixed.runs = some qw ∧ qw < qa) ∧
    (∃ adamFixed adamwFixed : DesignatedRuns,
      ReportedHolds f1AdamFixedMin adamFixed.runs ∧ ReportedHolds f1AdamwFixedMin adamwFixed.runs ∧
      ∃ qa qw, f1AdamFixedMin.meaning.quantity adamFixed.runs = some qa ∧
        f1AdamwFixedMin.meaning.quantity adamwFixed.runs = some qw ∧ qa < qw) := by
  obtain ⟨m1, m2, m3⟩ := means
  obtain ⟨a1, a2, a3, a4⟩ := accepts
  have qa1 := adam_quantity 30 7 a1 _ m2
  have qa2 := adam_quantity 13 3 a2 _ m1
  have qw1 := adamw_quantity 13 3 a3 _ m1
  have qw2 := adamw_quantity 17 4 a4 _ m3
  refine ⟨⟨⟨runs .adam .l2 30 7⟩, ⟨runs .adamw .normalizedDecay 13 3⟩, ⟨35 / 6, qa1, ?_⟩, ⟨75 / 13, qw1, ?_⟩,
    35 / 6, 75 / 13, qa1, qw1, by norm_num⟩,
    ⟨⟨runs .adam .l2 13 3⟩, ⟨runs .adamw .normalizedDecay 17 4⟩, ⟨75 / 13, qa2, ?_⟩, ⟨100 / 17, qw2, ?_⟩,
    75 / 13, 100 / 17, qa2, qw2, by norm_num⟩⟩ <;>
    norm_num [f1AdamFixedMin, f1AdamwFixedMin, contourObservation, Reading.Admits, Reading.lower, Reading.upper]

end AdamW.Execution.Paper.Undetermined
