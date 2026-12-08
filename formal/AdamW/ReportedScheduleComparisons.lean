import AdamW.TerminalReports
import AdamW.ReportedSurface
import AdamW.PaperSurfaces.F1AdamFixed
import AdamW.PaperSurfaces.F1AdamStep
import AdamW.PaperSurfaces.F1AdamCosine
import AdamW.PaperSurfaces.F1AdamwFixed
import AdamW.PaperSurfaces.F1AdamwStep
import AdamW.PaperSurfaces.F1AdamwCosine

/-!
# Section 4.1: differences of the Figure 1 grid minima across schedules

TeX lines 504-505: "decoupled weight decay outperforms L2 regularization for all
learning rate schedules, with larger differences for better learning rate
schedules". Figure 1 (caption, TeX line 438) has six panels: Adam with L2
regularization (top row, the baseline) and AdamW (bottom row, the candidate), each
with a fixed learning rate, step-drop at epochs 30, 60 and 80, and cosine
annealing. Every panel retains 11 learning rates by 8 decay values.

## Conditional reported inference

The empirical premises are the 528 node observations of the six existing
`PaperSurfaces` tables, with one designated run collection per panel shared by all
88 nodes of that panel. `figure1Tables_of_reportedHolds` constructs the six
complete score tables: every entry is the designated quantity of its own node
meaning for its panel's runs and is admitted by its original reading. Method,
admitted coefficient conventions, schedule pattern, declared grid values,
100-epoch final-eligible endpoint, Top-1 percent metric and the unstated seed
convention stay attached through those meanings (`schedules_attached` exposes the
schedule of each index). Nothing here identifies the historical runs with a
modern program, and no label is execution evidence.

Each grid minimum is the existing `ExperimentComparisons.minimum` over all 88 cells
of the retained table, including the censored cells whose reading reaches the
colour-scale end 100, and including every tie. Its interval is derived from a floor
of all 88 lower endpoints and one actual cell whose upper endpoint is the upper
bound (`PanelFloors`). The existing aggregate observations `Paper.f1*Min` are not
premises. These minima select on test error over the declared grid; they do not
denote an independent evaluation after hyperparameter selection.

The three-schedule table is the existing `TerminalReports.ScheduleBests` over
`Fin 3` in the explicit order 0 fixed, 1 step-drop, 2 cosine, built with the
existing `minimumValue` (`Figure1Tables.bests`, `Figure1Tables.bests_table`). Its
differences are `TerminalReports.bestDifference`, candidate minus baseline, so a
lower difference is a larger improvement of AdamW.

For every admitted collection of six tables (`admitted_report`):

* baseline (Adam) order: cosine strictly below step-drop and fixed; step-drop at
  most fixed. A tie of step-drop and fixed is admitted (`baselineTieWitness`); a
  reversal is not.
* candidate (AdamW) order: cosine strictly below step-drop strictly below fixed.
* differences: step-drop and cosine negative and strictly below the fixed
  difference; the fixed difference lies in `[-1/8, 1/4]` and has either sign.
* the strict reading `DifferencesFollow` under either score order is equivalent to
  `bestDifference 2 < bestDifference 1`, the weak reading `DifferencesWeaklyFollow`
  to `bestDifference 2 ≤ bestDifference 1` (`readings_reduce_of_forced`); the same
  holds for the reading by absolute differences (`magnitudes_reduce`).
* the cosine difference minus the step-drop difference lies in `[-3/4, 1/4]`.

## What the readings do not determine

`strict_reading_undetermined`, `weak_reading_undetermined` and
`strict_and_weak_differ` give complete admitted collections, each panel the table of
lower or of upper reading endpoints, on which the reused predicates hold, fail, or
separate strict from weak. These witnesses are rational members of the uncertainty
set of the readings. They are not historical executions, and they are not asserted
to satisfy the `ReportedHolds` premises of any designated runs.
The readings include the adopted one-colour-band rendering allowance in addition
to node-position uncertainty. Non-determination here is relative to those widened
intervals, not an assertion that narrower, separately justified readings would
also be inconclusive.

## Interpretation

The comparison scale is percentage-point differences, signed or absolute; relative
improvement is not analyzed here. Within that scale, both score orders and both
strict and weak predicates are reported without selecting one as the authors'
meaning. No tolerance, population, significance or causal statement is made, and
optimizer decoupling is not equated with separability of the measured surface.
-/

namespace AdamW.ReportedScheduleComparisons

open AdamW.Execution AdamW.Execution.Paper.Surfaces
open AdamW.ExperimentComparisons AdamW.TerminalReports

/-! ## Complete panel tables and their minima -/

/-- A complete score table of one Figure 1 panel, indexed by the panel's
learning-rate and decay indices. -/
abbrev PanelTable : Type := ReportedSurface.ScoreTable 11 8

/-- The 88 cells of a Figure 1 panel. -/
theorem cells_nonempty : (Finset.univ : Finset (Fin 11 × Fin 8)).Nonempty :=
  ⟨(0, 0), Finset.mem_univ _⟩

/-- The table as a score on cells. -/
def cellValue (score : PanelTable) : Fin 11 × Fin 8 → ℚ := fun c => score c.1 c.2

/-- The existing finite minimum over all 88 cells, censored cells and ties included. -/
def tableMinimum (score : PanelTable) : ℚ :=
  minimum Finset.univ (cellValue score) cells_nonempty

/-- On the complete grid the existing optional minimum is defined and equals the
minimum. -/
private theorem minimumValue_univ (score : PanelTable) :
    minimumValue Finset.univ (cellValue score) = some (tableMinimum score) := by
  unfold minimumValue tableMinimum
  rw [dif_pos cells_nonempty]

/-- A common lower bound of every cell bounds the minimum. -/
private theorem le_tableMinimum (score : PanelTable) {b : ℚ} (hb : ∀ a d, b ≤ score a d) :
    b ≤ tableMinimum score := by
  obtain ⟨c, -, hc⟩ := minimum_attained Finset.univ (cellValue score) cells_nonempty
  unfold tableMinimum
  rw [← hc]
  exact hb c.1 c.2

/-- The minimum is at most every cell. -/
theorem tableMinimum_le (score : PanelTable) (a : Fin 11) (d : Fin 8) :
    tableMinimum score ≤ score a d :=
  minimum_le Finset.univ (cellValue score) cells_nonempty (Finset.mem_univ (a, d))

/-- A table bounded below by `m` everywhere and equal to `m` at one cell has minimum `m`. -/
theorem tableMinimum_eq (score : PanelTable) {m : ℚ} (hfloor : ∀ a d, m ≤ score a d)
    (a : Fin 11) (d : Fin 8) (hcell : score a d = m) : tableMinimum score = m := by
  apply le_antisymm
  · rw [← hcell]
    exact tableMinimum_le score a d
  · exact le_tableMinimum score hfloor

/-! ## Interval of a panel minimum from all cell readings -/

/-- Finite facts of one panel's 88 readings: every lower endpoint is at least `lo`,
every upper endpoint is at least `hi`, and one actual cell has lower endpoint `lo`
and upper endpoint `hi`. -/
structure PanelFloors (readings : ReportedSurface.ReadingTable 11 8) (lo hi : ℚ) : Prop where
  lower_floor : ∀ a d, lo ≤ (readings a d).lower
  upper_floor : ∀ a d, hi ≤ (readings a d).upper
  cell : ∃ a d, (readings a d).lower = lo ∧ (readings a d).upper = hi

/-- The table of lower reading endpoints. -/
def lowerTable (readings : ReportedSurface.ReadingTable 11 8) : PanelTable :=
  fun a d => (readings a d).lower

/-- The table of upper reading endpoints. -/
def upperTable (readings : ReportedSurface.ReadingTable 11 8) : PanelTable :=
  fun a d => (readings a d).upper

theorem lowerTable_admitted (readings : ReportedSurface.ReadingTable 11 8) :
    ReportedSurface.Admitted readings (lowerTable readings) := by
  intro a d
  exact ⟨le_rfl, (readings a d).lower_le_upper⟩

theorem upperTable_admitted (readings : ReportedSurface.ReadingTable 11 8) :
    ReportedSurface.Admitted readings (upperTable readings) := by
  intro a d
  exact ⟨(readings a d).lower_le_upper, le_rfl⟩

namespace PanelFloors

variable {readings : ReportedSurface.ReadingTable 11 8} {lo hi : ℚ}

/-- Every admitted table has its minimum in `[lo, hi]`: the lower bound from all 88
lower endpoints, the upper bound from the reading of the attaining cell. -/
theorem bounds (hP : PanelFloors readings lo hi) (score : PanelTable)
    (hread : ReportedSurface.Admitted readings score) :
    lo ≤ tableMinimum score ∧ tableMinimum score ≤ hi := by
  obtain ⟨a, d, -, hcell⟩ := hP.cell
  constructor
  · exact le_tableMinimum score fun a' d' => (hP.lower_floor a' d').trans (hread a' d').1
  · rw [← hcell]
    exact (tableMinimum_le score a d).trans (hread a d).2

/-- The lower end of the interval is attained by the admitted table of lower endpoints. -/
theorem lower_minimum (hP : PanelFloors readings lo hi) :
    tableMinimum (lowerTable readings) = lo := by
  obtain ⟨a, d, hlo, -⟩ := hP.cell
  exact tableMinimum_eq (lowerTable readings) hP.lower_floor a d hlo

/-- The upper end of the interval is attained by the admitted table of upper endpoints. -/
theorem upper_minimum (hP : PanelFloors readings lo hi) :
    tableMinimum (upperTable readings) = hi := by
  obtain ⟨a, d, -, hhi⟩ := hP.cell
  exact tableMinimum_eq (upperTable readings) hP.upper_floor a d hhi

/-- Every minimizing cell of an admitted table has a lower endpoint at most `hi`;
cells above that cannot be minimizers, all others are retained. -/
theorem minimizer_lower_le (hP : PanelFloors readings lo hi) (score : PanelTable)
    (hread : ReportedSurface.Admitted readings score) {c : Fin 11 × Fin 8}
    (hc : c ∈ minimizers Finset.univ (cellValue score)) :
    (readings c.1 c.2).lower ≤ hi := by
  obtain ⟨a, d, -, hcell⟩ := hP.cell
  have hmin := ((mem_minimizers_iff _ _ _).mp hc).2 (a, d) (Finset.mem_univ _)
  have h1 : score c.1 c.2 ≤ score a d := hmin
  have h2 : (readings c.1 c.2).lower ≤ score c.1 c.2 := (hread c.1 c.2).1
  have h3 : score a d ≤ (readings a d).upper := (hread a d).2
  linarith

end PanelFloors

/-! ## Closed finite checks over all 88 readings of each panel

Censored cells keep their reading, with upper endpoint 100. -/

theorem adamFixed_lower_floor :
    ∀ (a : Fin 11) (d : Fin 8), (91 / 16 : ℚ) ≤ (F1AdamFixed.readings a d).lower := by
  intro a
  fin_cases a <;> decide +kernel

theorem adamFixed_upper_floor :
    ∀ (a : Fin 11) (d : Fin 8), (47 / 8 : ℚ) ≤ (F1AdamFixed.readings a d).upper := by
  intro a
  fin_cases a <;> decide +kernel

/-- Learning-rate index 8 (1/2560) and decay index 0 (no L2 factor). -/
theorem adamFixed_cell :
    (F1AdamFixed.readings 8 0).lower = 91 / 16 ∧ (F1AdamFixed.readings 8 0).upper = 47 / 8 := by
  decide +kernel

theorem adamFixed_floors : PanelFloors F1AdamFixed.readings (91 / 16) (47 / 8) :=
  ⟨adamFixed_lower_floor, adamFixed_upper_floor, ⟨8, 0, adamFixed_cell⟩⟩

theorem adamStep_lower_floor :
    ∀ (a : Fin 11) (d : Fin 8), (87 / 16 : ℚ) ≤ (F1AdamStep.readings a d).lower := by
  intro a
  fin_cases a <;> decide +kernel

theorem adamStep_upper_floor :
    ∀ (a : Fin 11) (d : Fin 8), (91 / 16 : ℚ) ≤ (F1AdamStep.readings a d).upper := by
  intro a
  fin_cases a <;> decide +kernel

/-- Learning-rate index 7 (1/1280) and decay index 2 (1/16000). -/
theorem adamStep_cell :
    (F1AdamStep.readings 7 2).lower = 87 / 16 ∧ (F1AdamStep.readings 7 2).upper = 91 / 16 := by
  decide +kernel

theorem adamStep_floors : PanelFloors F1AdamStep.readings (87 / 16) (91 / 16) :=
  ⟨adamStep_lower_floor, adamStep_upper_floor, ⟨7, 2, adamStep_cell⟩⟩

theorem adamCosine_lower_floor :
    ∀ (a : Fin 11) (d : Fin 8), (19 / 4 : ℚ) ≤ (F1AdamCosine.readings a d).lower := by
  intro a
  fin_cases a <;> decide +kernel

theorem adamCosine_upper_floor :
    ∀ (a : Fin 11) (d : Fin 8), (5 : ℚ) ≤ (F1AdamCosine.readings a d).upper := by
  intro a
  fin_cases a <;> decide +kernel

/-- Learning-rate index 7 (1/1280) and decay index 3 (1/8000). -/
theorem adamCosine_cell :
    (F1AdamCosine.readings 7 3).lower = 19 / 4 ∧ (F1AdamCosine.readings 7 3).upper = 5 := by
  decide +kernel

theorem adamCosine_floors : PanelFloors F1AdamCosine.readings (19 / 4) 5 :=
  ⟨adamCosine_lower_floor, adamCosine_upper_floor, ⟨7, 3, adamCosine_cell⟩⟩

theorem adamwFixed_lower_floor :
    ∀ (a : Fin 11) (d : Fin 8), (23 / 4 : ℚ) ≤ (F1AdamwFixed.readings a d).lower := by
  intro a
  fin_cases a <;> decide +kernel

theorem adamwFixed_upper_floor :
    ∀ (a : Fin 11) (d : Fin 8), (95 / 16 : ℚ) ≤ (F1AdamwFixed.readings a d).upper := by
  intro a
  fin_cases a <;> decide +kernel

/-- Learning-rate index 7 (1/1280) and decay index 0 (no decay). -/
theorem adamwFixed_cell :
    (F1AdamwFixed.readings 7 0).lower = 23 / 4 ∧ (F1AdamwFixed.readings 7 0).upper = 95 / 16 := by
  decide +kernel

theorem adamwFixed_floors : PanelFloors F1AdamwFixed.readings (23 / 4) (95 / 16) :=
  ⟨adamwFixed_lower_floor, adamwFixed_upper_floor, ⟨7, 0, adamwFixed_cell⟩⟩

theorem adamwStep_lower_floor :
    ∀ (a : Fin 11) (d : Fin 8), (75 / 16 : ℚ) ≤ (F1AdamwStep.readings a d).lower := by
  intro a
  fin_cases a <;> decide +kernel

theorem adamwStep_upper_floor :
    ∀ (a : Fin 11) (d : Fin 8), (79 / 16 : ℚ) ≤ (F1AdamwStep.readings a d).upper := by
  intro a
  fin_cases a <;> decide +kernel

/-- Learning-rate index 6 (1/640) and decay index 4 (1/4000). -/
theorem adamwStep_cell :
    (F1AdamwStep.readings 6 4).lower = 75 / 16 ∧ (F1AdamwStep.readings 6 4).upper = 79 / 16 := by
  decide +kernel

theorem adamwStep_floors : PanelFloors F1AdamwStep.readings (75 / 16) (79 / 16) :=
  ⟨adamwStep_lower_floor, adamwStep_upper_floor, ⟨6, 4, adamwStep_cell⟩⟩

theorem adamwCosine_lower_floor :
    ∀ (a : Fin 11) (d : Fin 8), (15 / 4 : ℚ) ≤ (F1AdamwCosine.readings a d).lower := by
  intro a
  fin_cases a <;> decide +kernel

theorem adamwCosine_upper_floor :
    ∀ (a : Fin 11) (d : Fin 8), (4 : ℚ) ≤ (F1AdamwCosine.readings a d).upper := by
  intro a
  fin_cases a <;> decide +kernel

/-- Learning-rate index 6 (1/640) and decay index 4 (1/4000). -/
theorem adamwCosine_cell :
    (F1AdamwCosine.readings 6 4).lower = 15 / 4 ∧ (F1AdamwCosine.readings 6 4).upper = 4 := by
  decide +kernel

theorem adamwCosine_floors : PanelFloors F1AdamwCosine.readings (15 / 4) 4 :=
  ⟨adamwCosine_lower_floor, adamwCosine_upper_floor, ⟨6, 4, adamwCosine_cell⟩⟩

/-! ## The six tables and the three-schedule table -/

/-- Every element of `Fin 3` is one of the three schedule indices. -/
theorem fin3_cases : ∀ σ : Fin 3, σ = 0 ∨ σ = 1 ∨ σ = 2 := by
  decide +kernel

/-- Entries of a three-element vector, stated on variables. Rewriting with these
reduces the vector notation syntactically, so the proofs below never compare a
table minimum with an unreduced term (which would make the elaborator unfold the
finite minimum over all 88 cells). -/
private theorem vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl

private theorem vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl

private theorem vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

/-- The schedule pattern of each index of the three-schedule table: 0 fixed,
1 step-drop at epochs 30, 60 and 80, 2 cosine annealing. -/
def schedulePattern : Fin 3 → SchedulePattern :=
  ![SchedulePattern.fixed, SchedulePattern.stepDropAt [30, 60, 80], SchedulePattern.cosine]

/-- Every node meaning of the six panels declares the schedule of its index. -/
theorem schedules_attached (a : Fin 11) (d : Fin 8) :
    (F1AdamFixed.observation a d).meaning.conditions.schedule = some (schedulePattern 0) ∧
    (F1AdamwFixed.observation a d).meaning.conditions.schedule = some (schedulePattern 0) ∧
    (F1AdamStep.observation a d).meaning.conditions.schedule = some (schedulePattern 1) ∧
    (F1AdamwStep.observation a d).meaning.conditions.schedule = some (schedulePattern 1) ∧
    (F1AdamCosine.observation a d).meaning.conditions.schedule = some (schedulePattern 2) ∧
    (F1AdamwCosine.observation a d).meaning.conditions.schedule = some (schedulePattern 2) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The six complete Figure 1 score tables: Adam with L2 regularization (the
baseline) and AdamW (the candidate), each under the fixed, step-drop and cosine
schedules. -/
structure Figure1Tables where
  adamFixed : PanelTable
  adamStep : PanelTable
  adamCosine : PanelTable
  adamwFixed : PanelTable
  adamwStep : PanelTable
  adamwCosine : PanelTable

namespace Figure1Tables

/-- Every cell of every table is admitted by the reading of the same cell of its own
panel. Admitted collections are candidates for the designated quantities;
constructing one asserts nothing historical. -/
def Admitted (T : Figure1Tables) : Prop :=
  ReportedSurface.Admitted F1AdamFixed.readings T.adamFixed ∧
    ReportedSurface.Admitted F1AdamStep.readings T.adamStep ∧
    ReportedSurface.Admitted F1AdamCosine.readings T.adamCosine ∧
    ReportedSurface.Admitted F1AdamwFixed.readings T.adamwFixed ∧
    ReportedSurface.Admitted F1AdamwStep.readings T.adamwStep ∧
    ReportedSurface.Admitted F1AdamwCosine.readings T.adamwCosine

/-- Every entry is the designated quantity of its own node meaning for its panel's
run collection. -/
def Designated (T : Figure1Tables)
    (adamFixedRuns adamStepRuns adamCosineRuns adamwFixedRuns adamwStepRuns
      adamwCosineRuns : DesignatedRuns) : Prop :=
  (∀ a d, (F1AdamFixed.observation a d).meaning.quantity adamFixedRuns.runs =
      some (T.adamFixed a d)) ∧
    (∀ a d, (F1AdamStep.observation a d).meaning.quantity adamStepRuns.runs =
      some (T.adamStep a d)) ∧
    (∀ a d, (F1AdamCosine.observation a d).meaning.quantity adamCosineRuns.runs =
      some (T.adamCosine a d)) ∧
    (∀ a d, (F1AdamwFixed.observation a d).meaning.quantity adamwFixedRuns.runs =
      some (T.adamwFixed a d)) ∧
    (∀ a d, (F1AdamwStep.observation a d).meaning.quantity adamwStepRuns.runs =
      some (T.adamwStep a d)) ∧
    (∀ a d, (F1AdamwCosine.observation a d).meaning.quantity adamwCosineRuns.runs =
      some (T.adamwCosine a d))

/-- Baseline (Adam) and candidate (AdamW) best errors per schedule, 0 fixed,
1 step-drop, 2 cosine, each the existing optional minimum over the complete table. -/
def bests (T : Figure1Tables) : ScheduleBests (Fin 3) :=
  ⟨![minimumValue Finset.univ (cellValue T.adamFixed),
      minimumValue Finset.univ (cellValue T.adamStep),
      minimumValue Finset.univ (cellValue T.adamCosine)],
    ![minimumValue Finset.univ (cellValue T.adamwFixed),
      minimumValue Finset.univ (cellValue T.adamwStep),
      minimumValue Finset.univ (cellValue T.adamwCosine)]⟩

/-- The three-schedule table of (Adam minimum, AdamW minimum), 0 fixed,
1 step-drop, 2 cosine. -/
def table (T : Figure1Tables) : Fin 3 → ℚ × ℚ :=
  ![(tableMinimum T.adamFixed, tableMinimum T.adamwFixed),
    (tableMinimum T.adamStep, tableMinimum T.adamwStep),
    (tableMinimum T.adamCosine, tableMinimum T.adamwCosine)]

/-- No schedule is missing: the existing complete table of best errors is `table`. -/
theorem bests_table (T : Figure1Tables) : T.bests.table = some T.table := by
  rw [ScheduleBests.table_eq_some_iff]
  intro σ
  -- Expose both definitions syntactically, then reduce the structure projections
  -- and vector entries by rewriting; the remaining goals match `minimumValue_univ`
  -- syntactically, so no minimum is unfolded.
  rw [Figure1Tables.bests, Figure1Tables.table]
  rcases fin3_cases σ with rfl | rfl | rfl
  · simp only [vec3_zero]
    exact ⟨minimumValue_univ T.adamFixed, minimumValue_univ T.adamwFixed⟩
  · simp only [vec3_one]
    exact ⟨minimumValue_univ T.adamStep, minimumValue_univ T.adamwStep⟩
  · simp only [vec3_two]
    exact ⟨minimumValue_univ T.adamCosine, minimumValue_univ T.adamwCosine⟩

/-- The scores and differences of the three-schedule table are the six table minima
and their candidate-minus-baseline differences. -/
theorem table_apply (T : Figure1Tables) :
    baselineScore T.table 0 = tableMinimum T.adamFixed ∧
    baselineScore T.table 1 = tableMinimum T.adamStep ∧
    baselineScore T.table 2 = tableMinimum T.adamCosine ∧
    candidateScore T.table 0 = tableMinimum T.adamwFixed ∧
    candidateScore T.table 1 = tableMinimum T.adamwStep ∧
    candidateScore T.table 2 = tableMinimum T.adamwCosine ∧
    bestDifference T.table 0 = tableMinimum T.adamwFixed - tableMinimum T.adamFixed ∧
    bestDifference T.table 1 = tableMinimum T.adamwStep - tableMinimum T.adamStep ∧
    bestDifference T.table 2 = tableMinimum T.adamwCosine - tableMinimum T.adamCosine := by
  -- Each equation by rewriting with the definitions and the vector entries; the
  -- closing reducible `rfl` only reduces `Prod.fst`/`Prod.snd` of a pair.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [baselineScore, Figure1Tables.table, vec3_zero]
  · rw [baselineScore, Figure1Tables.table, vec3_one]
  · rw [baselineScore, Figure1Tables.table, vec3_two]
  · rw [candidateScore, Figure1Tables.table, vec3_zero]
  · rw [candidateScore, Figure1Tables.table, vec3_one]
  · rw [candidateScore, Figure1Tables.table, vec3_two]
  · rw [bestDifference, Figure1Tables.table, vec3_zero]
  · rw [bestDifference, Figure1Tables.table, vec3_one]
  · rw [bestDifference, Figure1Tables.table, vec3_two]

/-- A three-schedule table from the six minima. -/
theorem table_eq (T : Figure1Tables) {af ast ac wf ws wc : ℚ}
    (h1 : tableMinimum T.adamFixed = af) (h2 : tableMinimum T.adamStep = ast)
    (h3 : tableMinimum T.adamCosine = ac) (h4 : tableMinimum T.adamwFixed = wf)
    (h5 : tableMinimum T.adamwStep = ws) (h6 : tableMinimum T.adamwCosine = wc) :
    T.table = ![(af, wf), (ast, ws), (ac, wc)] := by
  subst h1 h2 h3 h4 h5 h6
  rfl

end Figure1Tables

/-! ## From the reported observations to the six tables -/

/-- A complete score table from cellwise reported-observation premises over one
designated run collection. -/
private theorem table_of_reportedHolds
    (observation : Fin 11 → Fin 8 → ReportedObservation) (runs : DesignatedRuns)
    (h : ∀ a d, ReportedHolds (observation a d) runs.runs) :
    ∃ score : PanelTable,
      ∀ a d, (observation a d).meaning.quantity runs.runs = some (score a d) ∧
        (observation a d).reading.Admits (score a d) := by
  classical
  exact ⟨fun a d => Classical.choose (h a d), fun a d => Classical.choose_spec (h a d)⟩

/-- The 528 node premises, one designated run collection per panel, give six complete
tables whose entries are the designated node quantities and are admitted by the
original readings. -/
theorem figure1Tables_of_reportedHolds
    (adamFixedRuns adamStepRuns adamCosineRuns adamwFixedRuns adamwStepRuns
      adamwCosineRuns : DesignatedRuns)
    (hAF : ∀ a d, ReportedHolds (F1AdamFixed.observation a d) adamFixedRuns.runs)
    (hAS : ∀ a d, ReportedHolds (F1AdamStep.observation a d) adamStepRuns.runs)
    (hAC : ∀ a d, ReportedHolds (F1AdamCosine.observation a d) adamCosineRuns.runs)
    (hWF : ∀ a d, ReportedHolds (F1AdamwFixed.observation a d) adamwFixedRuns.runs)
    (hWS : ∀ a d, ReportedHolds (F1AdamwStep.observation a d) adamwStepRuns.runs)
    (hWC : ∀ a d, ReportedHolds (F1AdamwCosine.observation a d) adamwCosineRuns.runs) :
    ∃ T : Figure1Tables,
      T.Designated adamFixedRuns adamStepRuns adamCosineRuns adamwFixedRuns adamwStepRuns
        adamwCosineRuns ∧ T.Admitted := by
  obtain ⟨sAF, hsAF⟩ := table_of_reportedHolds F1AdamFixed.observation adamFixedRuns hAF
  obtain ⟨sAS, hsAS⟩ := table_of_reportedHolds F1AdamStep.observation adamStepRuns hAS
  obtain ⟨sAC, hsAC⟩ := table_of_reportedHolds F1AdamCosine.observation adamCosineRuns hAC
  obtain ⟨sWF, hsWF⟩ := table_of_reportedHolds F1AdamwFixed.observation adamwFixedRuns hWF
  obtain ⟨sWS, hsWS⟩ := table_of_reportedHolds F1AdamwStep.observation adamwStepRuns hWS
  obtain ⟨sWC, hsWC⟩ := table_of_reportedHolds F1AdamwCosine.observation adamwCosineRuns hWC
  refine ⟨⟨sAF, sAS, sAC, sWF, sWS, sWC⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun a d => (hsAF a d).1
  · exact fun a d => (hsAS a d).1
  · exact fun a d => (hsAC a d).1
  · exact fun a d => (hsWF a d).1
  · exact fun a d => (hsWS a d).1
  · exact fun a d => (hsWC a d).1
  · exact fun a d => (hsAF a d).2
  · exact fun a d => (hsAS a d).2
  · exact fun a d => (hsAC a d).2
  · exact fun a d => (hsWF a d).2
  · exact fun a d => (hsWS a d).2
  · exact fun a d => (hsWC a d).2

/-! ## What every admitted collection forces -/

/-- Bounds of the six grid minima, in percent. -/
def MinimaBounds (T : Figure1Tables) : Prop :=
  91 / 16 ≤ tableMinimum T.adamFixed ∧ tableMinimum T.adamFixed ≤ 47 / 8 ∧
    87 / 16 ≤ tableMinimum T.adamStep ∧ tableMinimum T.adamStep ≤ 91 / 16 ∧
    19 / 4 ≤ tableMinimum T.adamCosine ∧ tableMinimum T.adamCosine ≤ 5 ∧
    23 / 4 ≤ tableMinimum T.adamwFixed ∧ tableMinimum T.adamwFixed ≤ 95 / 16 ∧
    75 / 16 ≤ tableMinimum T.adamwStep ∧ tableMinimum T.adamwStep ≤ 79 / 16 ∧
    15 / 4 ≤ tableMinimum T.adamwCosine ∧ tableMinimum T.adamwCosine ≤ 4

/-- The pairwise comparisons forced for a three-schedule table, 0 fixed, 1 step-drop,
2 cosine. The baseline comparison of step-drop and fixed is only non-strict. -/
def ForcedComparisons (t : Fin 3 → ℚ × ℚ) : Prop :=
  baselineScore t 2 < baselineScore t 1 ∧ baselineScore t 2 < baselineScore t 0 ∧
    baselineScore t 1 ≤ baselineScore t 0 ∧
    candidateScore t 2 < candidateScore t 1 ∧ candidateScore t 1 < candidateScore t 0 ∧
    candidateScore t 2 < candidateScore t 0 ∧
    bestDifference t 1 < bestDifference t 0 ∧ bestDifference t 2 < bestDifference t 0 ∧
    bestDifference t 1 < 0 ∧ bestDifference t 2 < 0

/-- Bounds, in percentage points, of the three candidate-minus-baseline differences
and of the cosine difference minus the step-drop difference. -/
def DifferenceBounds (t : Fin 3 → ℚ × ℚ) : Prop :=
  -1 / 8 ≤ bestDifference t 0 ∧ bestDifference t 0 ≤ 1 / 4 ∧
    -1 ≤ bestDifference t 1 ∧ bestDifference t 1 ≤ -1 / 2 ∧
    -5 / 4 ≤ bestDifference t 2 ∧ bestDifference t 2 ≤ -3 / 4 ∧
    -3 / 4 ≤ bestDifference t 2 - bestDifference t 1 ∧
    bestDifference t 2 - bestDifference t 1 ≤ 1 / 4

/-- Under both score orders, the strict predicate is the strict comparison of the
cosine and step-drop differences and the weak predicate is the non-strict one. -/
def ReadingsReduce (t : Fin 3 → ℚ × ℚ) : Prop :=
  (DifferencesFollow (baselineScore t) (bestDifference t) ↔
      bestDifference t 2 < bestDifference t 1) ∧
    (DifferencesFollow (candidateScore t) (bestDifference t) ↔
      bestDifference t 2 < bestDifference t 1) ∧
    (DifferencesWeaklyFollow (baselineScore t) (bestDifference t) ↔
      bestDifference t 2 ≤ bestDifference t 1) ∧
    (DifferencesWeaklyFollow (candidateScore t) (bestDifference t) ↔
      bestDifference t 2 ≤ bestDifference t 1)

/-- The six minima of every admitted collection lie in the derived intervals. -/
theorem minima_bounds (T : Figure1Tables) (hT : T.Admitted) : MinimaBounds T := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT
  obtain ⟨l1, u1⟩ := adamFixed_floors.bounds T.adamFixed h1
  obtain ⟨l2, u2⟩ := adamStep_floors.bounds T.adamStep h2
  obtain ⟨l3, u3⟩ := adamCosine_floors.bounds T.adamCosine h3
  obtain ⟨l4, u4⟩ := adamwFixed_floors.bounds T.adamwFixed h4
  obtain ⟨l5, u5⟩ := adamwStep_floors.bounds T.adamwStep h5
  obtain ⟨l6, u6⟩ := adamwCosine_floors.bounds T.adamwCosine h6
  exact ⟨l1, u1, l2, u2, l3, u3, l4, u4, l5, u5, l6, u6⟩

/-- Every admitted collection forces the comparisons and difference bounds. -/
theorem admitted_report (T : Figure1Tables) (hT : T.Admitted) :
    ForcedComparisons T.table ∧ DifferenceBounds T.table := by
  obtain ⟨l1, u1, l2, u2, l3, u3, l4, u4, l5, u5, l6, u6⟩ := minima_bounds T hT
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := T.table_apply
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    linarith

/-- With the forced comparisons, every reused predicate reduces to the comparison of
the cosine and step-drop differences. The proof checks all nine ordered pairs. -/
theorem readings_reduce_of_forced {t : Fin 3 → ℚ × ℚ} (hf : ForcedComparisons t) :
    ReadingsReduce t := by
  obtain ⟨b21, b20, b10, c21, c10, c20, d10, d20, -, -⟩ := hf
  refine ⟨⟨fun h => h 2 1 b21, fun h σ τ hlt => ?_⟩, ⟨fun h => h 2 1 c21, fun h σ τ hlt => ?_⟩,
    ⟨fun h => h 2 1 b21, fun h σ τ hlt => ?_⟩, ⟨fun h => h 2 1 c21, fun h σ τ hlt => ?_⟩⟩ <;>
  rcases fin3_cases σ with rfl | rfl | rfl <;> rcases fin3_cases τ with rfl | rfl | rfl <;>
  linarith

/-- The reading by absolute differences ("larger" as larger magnitude) reduces to
the same comparison, although the fixed difference may be positive: every admitted
collection has the fixed difference at most 1/4 in absolute value and the two other
differences at least 1/2. -/
theorem magnitudes_reduce (T : Figure1Tables) (hT : T.Admitted) :
    ((∀ σ τ, baselineScore T.table σ < baselineScore T.table τ →
        |bestDifference T.table τ| < |bestDifference T.table σ|) ↔
      bestDifference T.table 2 < bestDifference T.table 1) ∧
    ((∀ σ τ, candidateScore T.table σ < candidateScore T.table τ →
        |bestDifference T.table τ| < |bestDifference T.table σ|) ↔
      bestDifference T.table 2 < bestDifference T.table 1) ∧
    ((∀ σ τ, baselineScore T.table σ < baselineScore T.table τ →
        |bestDifference T.table τ| ≤ |bestDifference T.table σ|) ↔
      bestDifference T.table 2 ≤ bestDifference T.table 1) ∧
    ((∀ σ τ, candidateScore T.table σ < candidateScore T.table τ →
        |bestDifference T.table τ| ≤ |bestDifference T.table σ|) ↔
      bestDifference T.table 2 ≤ bestDifference T.table 1) := by
  obtain ⟨hf, hb⟩ := admitted_report T hT
  obtain ⟨b21, b20, b10, c21, c10, c20, d10, d20, d1neg, d2neg⟩ := hf
  obtain ⟨f0, f0', -, f1', -, f2', -, -⟩ := hb
  have a0 : |bestDifference T.table 0| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, f0'⟩
  have a1 : |bestDifference T.table 1| = -bestDifference T.table 1 := abs_of_neg d1neg
  have a2 : |bestDifference T.table 2| = -bestDifference T.table 2 := abs_of_neg d2neg
  refine ⟨⟨fun h => ?_, fun h σ τ hlt => ?_⟩, ⟨fun h => ?_, fun h σ τ hlt => ?_⟩,
    ⟨fun h => ?_, fun h σ τ hlt => ?_⟩, ⟨fun h => ?_, fun h σ τ hlt => ?_⟩⟩
  · have := h 2 1 b21
    linarith
  · rcases fin3_cases σ with rfl | rfl | rfl <;> rcases fin3_cases τ with rfl | rfl | rfl <;>
      linarith
  · have := h 2 1 c21
    linarith
  · rcases fin3_cases σ with rfl | rfl | rfl <;> rcases fin3_cases τ with rfl | rfl | rfl <;>
      linarith
  · have := h 2 1 b21
    linarith
  · rcases fin3_cases σ with rfl | rfl | rfl <;> rcases fin3_cases τ with rfl | rfl | rfl <;>
      linarith
  · have := h 2 1 c21
    linarith
  · rcases fin3_cases σ with rfl | rfl | rfl <;> rcases fin3_cases τ with rfl | rfl | rfl <;>
      linarith

/-! ## The terminal conditional statement -/

/-- Section 4.1, TeX lines 504-505, at its terminal quantitative reading. From the
528 node premises, one designated run collection per panel, the six complete tables
are constructed with every entry the designated quantity of its node meaning and
admitted by its reading; their minima lie in the derived intervals; the existing
schedule-best table is complete; and the forced comparisons, difference bounds and
the reduction of both predicates under both score orders hold. Which side of the
reduced comparison holds is not determined by the readings
(`strict_reading_undetermined`, `weak_reading_undetermined`). -/
theorem reported_schedule_comparisons
    (adamFixedRuns adamStepRuns adamCosineRuns adamwFixedRuns adamwStepRuns
      adamwCosineRuns : DesignatedRuns)
    (hAF : ∀ a d, ReportedHolds (F1AdamFixed.observation a d) adamFixedRuns.runs)
    (hAS : ∀ a d, ReportedHolds (F1AdamStep.observation a d) adamStepRuns.runs)
    (hAC : ∀ a d, ReportedHolds (F1AdamCosine.observation a d) adamCosineRuns.runs)
    (hWF : ∀ a d, ReportedHolds (F1AdamwFixed.observation a d) adamwFixedRuns.runs)
    (hWS : ∀ a d, ReportedHolds (F1AdamwStep.observation a d) adamwStepRuns.runs)
    (hWC : ∀ a d, ReportedHolds (F1AdamwCosine.observation a d) adamwCosineRuns.runs) :
    ∃ T : Figure1Tables,
      T.Designated adamFixedRuns adamStepRuns adamCosineRuns adamwFixedRuns adamwStepRuns
        adamwCosineRuns ∧
      T.Admitted ∧ MinimaBounds T ∧ T.bests.table = some T.table ∧
      ForcedComparisons T.table ∧ DifferenceBounds T.table ∧ ReadingsReduce T.table := by
  obtain ⟨T, hD, hA⟩ := figure1Tables_of_reportedHolds adamFixedRuns adamStepRuns
    adamCosineRuns adamwFixedRuns adamwStepRuns adamwCosineRuns hAF hAS hAC hWF hWS hWC
  obtain ⟨hF, hB⟩ := admitted_report T hA
  exact ⟨T, hD, hA, minima_bounds T hA, T.bests_table, hF, hB, readings_reduce_of_forced hF⟩

/-! ## Complete admitted witnesses where the order is not determined

Each witness takes in every panel the table of lower or of upper reading endpoints.
They are members of the uncertainty set of the readings, not historical executions,
and not asserted to satisfy any `ReportedHolds` premise. -/

/-- Differences `-1/8`, `-1/2`, `-5/4`: all negative and strictly ordered. -/
def strictWitness : Figure1Tables :=
  ⟨upperTable F1AdamFixed.readings, lowerTable F1AdamStep.readings,
    upperTable F1AdamCosine.readings, lowerTable F1AdamwFixed.readings,
    upperTable F1AdamwStep.readings, lowerTable F1AdamwCosine.readings⟩

/-- Differences `-1/8`, `-3/4`, `-3/4`: the cosine and step-drop differences tie. -/
def tiedWitness : Figure1Tables :=
  ⟨upperTable F1AdamFixed.readings, lowerTable F1AdamStep.readings,
    lowerTable F1AdamCosine.readings, lowerTable F1AdamwFixed.readings,
    lowerTable F1AdamwStep.readings, upperTable F1AdamwCosine.readings⟩

/-- Differences `-1/8`, `-1`, `-3/4`: all negative, the cosine improvement smaller
than the step-drop improvement. -/
def reversedWitness : Figure1Tables :=
  ⟨upperTable F1AdamFixed.readings, upperTable F1AdamStep.readings,
    lowerTable F1AdamCosine.readings, lowerTable F1AdamwFixed.readings,
    lowerTable F1AdamwStep.readings, upperTable F1AdamwCosine.readings⟩

/-- Adam minima `91/16` for both fixed and step-drop (a baseline score tie);
differences `1/16`, `-3/4`, `-5/4`. -/
def baselineTieWitness : Figure1Tables :=
  ⟨lowerTable F1AdamFixed.readings, upperTable F1AdamStep.readings,
    upperTable F1AdamCosine.readings, lowerTable F1AdamwFixed.readings,
    upperTable F1AdamwStep.readings, lowerTable F1AdamwCosine.readings⟩

theorem strictWitness_admitted : strictWitness.Admitted :=
  ⟨upperTable_admitted F1AdamFixed.readings, lowerTable_admitted F1AdamStep.readings,
    upperTable_admitted F1AdamCosine.readings, lowerTable_admitted F1AdamwFixed.readings,
    upperTable_admitted F1AdamwStep.readings, lowerTable_admitted F1AdamwCosine.readings⟩

theorem tiedWitness_admitted : tiedWitness.Admitted :=
  ⟨upperTable_admitted F1AdamFixed.readings, lowerTable_admitted F1AdamStep.readings,
    lowerTable_admitted F1AdamCosine.readings, lowerTable_admitted F1AdamwFixed.readings,
    lowerTable_admitted F1AdamwStep.readings, upperTable_admitted F1AdamwCosine.readings⟩

theorem reversedWitness_admitted : reversedWitness.Admitted :=
  ⟨upperTable_admitted F1AdamFixed.readings, upperTable_admitted F1AdamStep.readings,
    lowerTable_admitted F1AdamCosine.readings, lowerTable_admitted F1AdamwFixed.readings,
    lowerTable_admitted F1AdamwStep.readings, upperTable_admitted F1AdamwCosine.readings⟩

theorem baselineTieWitness_admitted : baselineTieWitness.Admitted :=
  ⟨lowerTable_admitted F1AdamFixed.readings, upperTable_admitted F1AdamStep.readings,
    upperTable_admitted F1AdamCosine.readings, lowerTable_admitted F1AdamwFixed.readings,
    upperTable_admitted F1AdamwStep.readings, lowerTable_admitted F1AdamwCosine.readings⟩

/-- The minima of the strict witness, each computed from its complete table. -/
theorem strictWitness_table :
    strictWitness.table =
      (![(47 / 8, 23 / 4), (87 / 16, 79 / 16), (5, 15 / 4)] : Fin 3 → ℚ × ℚ) :=
  strictWitness.table_eq adamFixed_floors.upper_minimum adamStep_floors.lower_minimum
    adamCosine_floors.upper_minimum adamwFixed_floors.lower_minimum
    adamwStep_floors.upper_minimum adamwCosine_floors.lower_minimum

theorem tiedWitness_table :
    tiedWitness.table =
      (![(47 / 8, 23 / 4), (87 / 16, 75 / 16), (19 / 4, 4)] : Fin 3 → ℚ × ℚ) :=
  tiedWitness.table_eq adamFixed_floors.upper_minimum adamStep_floors.lower_minimum
    adamCosine_floors.lower_minimum adamwFixed_floors.lower_minimum
    adamwStep_floors.lower_minimum adamwCosine_floors.upper_minimum

theorem reversedWitness_table :
    reversedWitness.table =
      (![(47 / 8, 23 / 4), (91 / 16, 75 / 16), (19 / 4, 4)] : Fin 3 → ℚ × ℚ) :=
  reversedWitness.table_eq adamFixed_floors.upper_minimum adamStep_floors.upper_minimum
    adamCosine_floors.lower_minimum adamwFixed_floors.lower_minimum
    adamwStep_floors.lower_minimum adamwCosine_floors.upper_minimum

theorem baselineTieWitness_table :
    baselineTieWitness.table =
      (![(91 / 16, 23 / 4), (91 / 16, 79 / 16), (5, 15 / 4)] : Fin 3 → ℚ × ℚ) :=
  baselineTieWitness.table_eq adamFixed_floors.lower_minimum adamStep_floors.upper_minimum
    adamCosine_floors.upper_minimum adamwFixed_floors.lower_minimum
    adamwStep_floors.upper_minimum adamwCosine_floors.lower_minimum

/-- Strict witness: both predicates hold under both orders and every difference is
negative. This collection satisfies the finite-grid superiority comparison and
both strict schedule-difference interpretations. -/
theorem strictWitness_holds :
    DifferencesFollow (baselineScore strictWitness.table) (bestDifference strictWitness.table) ∧
    DifferencesFollow (candidateScore strictWitness.table) (bestDifference strictWitness.table) ∧
    DifferencesWeaklyFollow (baselineScore strictWitness.table)
      (bestDifference strictWitness.table) ∧
    DifferencesWeaklyFollow (candidateScore strictWitness.table)
      (bestDifference strictWitness.table) ∧
    ∀ σ, bestDifference strictWitness.table σ < 0 := by
  rw [strictWitness_table]
  decide +kernel

/-- Tie witness: the weak predicates hold and the strict ones fail under both
orders; every difference is negative. -/
theorem tiedWitness_separates :
    ¬ DifferencesFollow (baselineScore tiedWitness.table) (bestDifference tiedWitness.table) ∧
    ¬ DifferencesFollow (candidateScore tiedWitness.table) (bestDifference tiedWitness.table) ∧
    DifferencesWeaklyFollow (baselineScore tiedWitness.table)
      (bestDifference tiedWitness.table) ∧
    DifferencesWeaklyFollow (candidateScore tiedWitness.table)
      (bestDifference tiedWitness.table) ∧
    ∀ σ, bestDifference tiedWitness.table σ < 0 := by
  rw [tiedWitness_table]
  decide +kernel

/-- Reversed witness: both predicates fail under both orders although every
difference is negative. -/
theorem reversedWitness_fails :
    ¬ DifferencesFollow (baselineScore reversedWitness.table)
      (bestDifference reversedWitness.table) ∧
    ¬ DifferencesFollow (candidateScore reversedWitness.table)
      (bestDifference reversedWitness.table) ∧
    ¬ DifferencesWeaklyFollow (baselineScore reversedWitness.table)
      (bestDifference reversedWitness.table) ∧
    ¬ DifferencesWeaklyFollow (candidateScore reversedWitness.table)
      (bestDifference reversedWitness.table) ∧
    ∀ σ, bestDifference reversedWitness.table σ < 0 := by
  rw [reversedWitness_table]
  decide +kernel

/-- Baseline tie witness: the Adam step-drop and fixed minima are equal, both
predicates still hold under both orders, and the fixed difference is positive. -/
theorem baselineTieWitness_holds :
    baselineScore baselineTieWitness.table 1 = baselineScore baselineTieWitness.table 0 ∧
    DifferencesFollow (baselineScore baselineTieWitness.table)
      (bestDifference baselineTieWitness.table) ∧
    DifferencesFollow (candidateScore baselineTieWitness.table)
      (bestDifference baselineTieWitness.table) ∧
    0 < bestDifference baselineTieWitness.table 0 := by
  rw [baselineTieWitness_table]
  decide +kernel

/-- The strict predicate under either score order is not determined by the readings. -/
theorem strict_reading_undetermined :
    (∃ T : Figure1Tables, T.Admitted ∧
      DifferencesFollow (baselineScore T.table) (bestDifference T.table) ∧
      DifferencesFollow (candidateScore T.table) (bestDifference T.table)) ∧
    (∃ T : Figure1Tables, T.Admitted ∧
      ¬ DifferencesFollow (baselineScore T.table) (bestDifference T.table) ∧
      ¬ DifferencesFollow (candidateScore T.table) (bestDifference T.table)) :=
  ⟨⟨strictWitness, strictWitness_admitted, strictWitness_holds.1, strictWitness_holds.2.1⟩,
    ⟨reversedWitness, reversedWitness_admitted, reversedWitness_fails.1,
      reversedWitness_fails.2.1⟩⟩

/-- The weak predicate under either score order is not determined by the readings. -/
theorem weak_reading_undetermined :
    (∃ T : Figure1Tables, T.Admitted ∧
      DifferencesWeaklyFollow (baselineScore T.table) (bestDifference T.table) ∧
      DifferencesWeaklyFollow (candidateScore T.table) (bestDifference T.table)) ∧
    (∃ T : Figure1Tables, T.Admitted ∧
      ¬ DifferencesWeaklyFollow (baselineScore T.table) (bestDifference T.table) ∧
      ¬ DifferencesWeaklyFollow (candidateScore T.table) (bestDifference T.table)) :=
  ⟨⟨strictWitness, strictWitness_admitted, strictWitness_holds.2.2.1,
      strictWitness_holds.2.2.2.1⟩,
    ⟨reversedWitness, reversedWitness_admitted, reversedWitness_fails.2.2.1,
      reversedWitness_fails.2.2.2.1⟩⟩

/-- The strict and weak predicates differ on an admitted collection. -/
theorem strict_and_weak_differ :
    ∃ T : Figure1Tables, T.Admitted ∧
      ¬ DifferencesFollow (baselineScore T.table) (bestDifference T.table) ∧
      ¬ DifferencesFollow (candidateScore T.table) (bestDifference T.table) ∧
      DifferencesWeaklyFollow (baselineScore T.table) (bestDifference T.table) ∧
      DifferencesWeaklyFollow (candidateScore T.table) (bestDifference T.table) :=
  ⟨tiedWitness, tiedWitness_admitted, tiedWitness_separates.1, tiedWitness_separates.2.1,
    tiedWitness_separates.2.2.1, tiedWitness_separates.2.2.2.1⟩

/-- The single comparison to which both predicates reduce is not determined: complete
admitted collections realize the cosine difference strictly below, equal to and
strictly above the step-drop difference. -/
theorem cosine_step_difference_undetermined :
    (∃ T : Figure1Tables, T.Admitted ∧ bestDifference T.table 2 < bestDifference T.table 1) ∧
    (∃ T : Figure1Tables, T.Admitted ∧ bestDifference T.table 2 = bestDifference T.table 1) ∧
    (∃ T : Figure1Tables, T.Admitted ∧ bestDifference T.table 1 < bestDifference T.table 2) := by
  refine ⟨⟨strictWitness, strictWitness_admitted, ?_⟩, ⟨tiedWitness, tiedWitness_admitted, ?_⟩,
    ⟨reversedWitness, reversedWitness_admitted, ?_⟩⟩
  · rw [strictWitness_table]
    decide +kernel
  · rw [tiedWitness_table]
    decide +kernel
  · rw [reversedWitness_table]
    decide +kernel

/-- The baseline order of step-drop and fixed is not determined between strict and
tied; the reversal is excluded by `admitted_report`. -/
theorem baseline_step_fixed_undetermined :
    (∃ T : Figure1Tables, T.Admitted ∧ baselineScore T.table 1 < baselineScore T.table 0) ∧
    (∃ T : Figure1Tables, T.Admitted ∧ baselineScore T.table 1 = baselineScore T.table 0) := by
  refine ⟨⟨strictWitness, strictWitness_admitted, ?_⟩,
    ⟨baselineTieWitness, baselineTieWitness_admitted, baselineTieWitness_holds.1⟩⟩
  rw [strictWitness_table]
  decide +kernel

end AdamW.ReportedScheduleComparisons
