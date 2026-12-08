import AdamW.ReportedScheduleComparisons

/-!
Focused checks of `ReportedScheduleComparisons`:

* the exact pair sets of the reused schedule report (`strictlyLowerPairs`,
  `equalScorePairs`, `exceptionPairs`, `reversedPairs`, `tiedDifferencePairs`) on
  the four witness collections under both score orders: no exception, a tied
  exception, a reversed exception, and a baseline score tie;
* the reading by absolute differences on the baseline-tie witness, whose fixed
  difference is positive, and the sign of the fixed difference among complete
  admitted collections;
* the intervals derived from the 528 node readings coincide with the existing
  aggregate readings `Paper.f1*Min`, which the main module does not use;
* the cells that can minimize an admitted table of each panel, exactly; under the
  fixed learning-rate schedule the Adam grid minimizer is unique;
* every node meaning is the `surface100` meaning of its panel; AdamW node meanings
  reject runs labelled with the coupled convention; an empty run list satisfies no
  node premise; the zero table is not admitted.

Witness collections are rational members of the uncertainty set of the readings,
not historical executions, and are not asserted to satisfy any `ReportedHolds`
premise.
-/

namespace AdamW.ReportedScheduleComparisonsChecks

open AdamW.Execution AdamW.Execution.Paper.Surfaces
open AdamW.ExperimentComparisons AdamW.ExperimentDesign AdamW.TerminalReports
open AdamW.ReportedScheduleComparisons

/-! ## Pair sets of the witnesses (schedule index 0 fixed, 1 step-drop, 2 cosine) -/

/-- Strict witness: both orders are strict and total, and no pair is an exception. -/
theorem strictWitness_pairs :
    strictlyLowerPairs (baselineScore strictWitness.table) = {(1, 0), (2, 0), (2, 1)} ∧
    strictlyLowerPairs (candidateScore strictWitness.table) = {(1, 0), (2, 0), (2, 1)} ∧
    exceptionPairs (baselineScore strictWitness.table) (bestDifference strictWitness.table) = ∅ ∧
    exceptionPairs (candidateScore strictWitness.table) (bestDifference strictWitness.table) =
      ∅ := by
  rw [strictWitness_table]
  decide +kernel

/-- Tie witness: the only exception, under both orders, is the cosine/step-drop pair,
and it is a tie of differences, not a reversal. -/
theorem tiedWitness_pairs :
    exceptionPairs (baselineScore tiedWitness.table) (bestDifference tiedWitness.table) =
      {(2, 1)} ∧
    tiedDifferencePairs (baselineScore tiedWitness.table) (bestDifference tiedWitness.table) =
      {(2, 1)} ∧
    reversedPairs (baselineScore tiedWitness.table) (bestDifference tiedWitness.table) = ∅ ∧
    exceptionPairs (candidateScore tiedWitness.table) (bestDifference tiedWitness.table) =
      {(2, 1)} ∧
    tiedDifferencePairs (candidateScore tiedWitness.table) (bestDifference tiedWitness.table) =
      {(2, 1)} ∧
    reversedPairs (candidateScore tiedWitness.table) (bestDifference tiedWitness.table) = ∅ := by
  rw [tiedWitness_table]
  decide +kernel

/-- Reversed witness: the only exception, under both orders, is the cosine/step-drop
pair, and it is a reversal. -/
theorem reversedWitness_pairs :
    exceptionPairs (baselineScore reversedWitness.table) (bestDifference reversedWitness.table) =
      {(2, 1)} ∧
    reversedPairs (baselineScore reversedWitness.table) (bestDifference reversedWitness.table) =
      {(2, 1)} ∧
    tiedDifferencePairs (baselineScore reversedWitness.table)
      (bestDifference reversedWitness.table) = ∅ ∧
    exceptionPairs (candidateScore reversedWitness.table)
      (bestDifference reversedWitness.table) = {(2, 1)} ∧
    reversedPairs (candidateScore reversedWitness.table) (bestDifference reversedWitness.table) =
      {(2, 1)} ∧
    tiedDifferencePairs (candidateScore reversedWitness.table)
      (bestDifference reversedWitness.table) = ∅ := by
  rw [reversedWitness_table]
  decide +kernel

/-- Baseline tie witness: the two score orders have different strict pairs; the tied
baseline pair is retained as an equal-score pair, and neither order has an
exception. -/
theorem baselineTieWitness_pairs :
    equalScorePairs (baselineScore baselineTieWitness.table) = {(0, 1), (1, 0)} ∧
    strictlyLowerPairs (baselineScore baselineTieWitness.table) = {(2, 0), (2, 1)} ∧
    equalScorePairs (candidateScore baselineTieWitness.table) = ∅ ∧
    strictlyLowerPairs (candidateScore baselineTieWitness.table) = {(1, 0), (2, 0), (2, 1)} ∧
    exceptionPairs (baselineScore baselineTieWitness.table)
      (bestDifference baselineTieWitness.table) = ∅ ∧
    exceptionPairs (candidateScore baselineTieWitness.table)
      (bestDifference baselineTieWitness.table) = ∅ := by
  rw [baselineTieWitness_table]
  decide +kernel

/-- On the baseline-tie witness the fixed difference is positive, so the existing
all-negative conversion `differencesFollow_iff_magnitudes` does not apply; the
magnitude reading nevertheless holds under both orders, as `magnitudes_reduce`
predicts. -/
theorem baselineTieWitness_magnitudes :
    0 < bestDifference baselineTieWitness.table 0 ∧
    (∀ σ τ, baselineScore baselineTieWitness.table σ < baselineScore baselineTieWitness.table τ →
      |bestDifference baselineTieWitness.table τ| < |bestDifference baselineTieWitness.table σ|) ∧
    (∀ σ τ, candidateScore baselineTieWitness.table σ <
        candidateScore baselineTieWitness.table τ →
      |bestDifference baselineTieWitness.table τ| <
        |bestDifference baselineTieWitness.table σ|) := by
  rw [baselineTieWitness_table]
  decide +kernel

/-- The sign of the fixed-schedule difference is not determined by complete admitted
collections; this is the complete-table counterpart of the existing
`Paper.figure1_fixed_undetermined`, not a new conclusion. -/
theorem fixed_difference_both_signs :
    (∃ T : Figure1Tables, T.Admitted ∧ bestDifference T.table 0 < 0) ∧
    (∃ T : Figure1Tables, T.Admitted ∧ 0 < bestDifference T.table 0) := by
  refine ⟨⟨strictWitness, strictWitness_admitted, ?_⟩,
    ⟨baselineTieWitness, baselineTieWitness_admitted, baselineTieWitness_holds.2.2.2⟩⟩
  rw [strictWitness_table]
  decide +kernel

/-! ## Agreement with the existing aggregate readings -/

/-- The six intervals derived from all node readings coincide with the existing
aggregate minimum readings. The aggregates are compared here only; they are not
premises of any theorem of the main module. -/
theorem derived_intervals_match_aggregates :
    Paper.f1AdamFixedMin.reading.lower = 91 / 16 ∧ Paper.f1AdamFixedMin.reading.upper = 47 / 8 ∧
    Paper.f1AdamStepMin.reading.lower = 87 / 16 ∧ Paper.f1AdamStepMin.reading.upper = 91 / 16 ∧
    Paper.f1AdamCosineMin.reading.lower = 19 / 4 ∧ Paper.f1AdamCosineMin.reading.upper = 5 ∧
    Paper.f1AdamwFixedMin.reading.lower = 23 / 4 ∧
    Paper.f1AdamwFixedMin.reading.upper = 95 / 16 ∧
    Paper.f1AdamwStepMin.reading.lower = 75 / 16 ∧
    Paper.f1AdamwStepMin.reading.upper = 79 / 16 ∧
    Paper.f1AdamwCosineMin.reading.lower = 15 / 4 ∧ Paper.f1AdamwCosineMin.reading.upper = 4 := by
  decide +kernel

/-! ## Cells that can minimize an admitted table -/

/-- Cells whose reading has lower endpoint at most `hi`. -/
def minimizerCells (readings : ReportedSurface.ReadingTable 11 8) (hi : ℚ) :
    Finset (Fin 11 × Fin 8) :=
  Finset.univ.filter fun c => (readings c.1 c.2).lower ≤ hi

/-- Every minimizer of an admitted table, every tie included, lies in `minimizerCells`. -/
theorem minimizers_subset {readings : ReportedSurface.ReadingTable 11 8} {lo hi : ℚ}
    (hP : PanelFloors readings lo hi) (score : PanelTable)
    (hread : ReportedSurface.Admitted readings score) :
    minimizers Finset.univ (cellValue score) ⊆ minimizerCells readings hi := by
  intro c hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.minimizer_lower_le score hread hc⟩

/-- Every cell of `minimizerCells` minimizes some admitted table (its lower endpoint
there, upper endpoints elsewhere), so `minimizerCells` is exactly the set of cells
the readings allow as minimizers. -/
theorem minimizerCells_possible {readings : ReportedSurface.ReadingTable 11 8} {lo hi : ℚ}
    (hP : PanelFloors readings lo hi) {c : Fin 11 × Fin 8}
    (hc : c ∈ minimizerCells readings hi) :
    ∃ score : PanelTable, ReportedSurface.Admitted readings score ∧
      c ∈ minimizers Finset.univ (cellValue score) := by
  have hlow : (readings c.1 c.2).lower ≤ hi := (Finset.mem_filter.mp hc).2
  refine ⟨fun a d => if (a, d) ∈ ({c} : Finset (Fin 11 × Fin 8)) then lowerTable readings a d
      else upperTable readings a d,
    ReportedSurface.admitted_piecewise (lowerTable_admitted readings)
      (upperTable_admitted readings) {c}, ?_⟩
  rw [mem_minimizers_iff]
  refine ⟨Finset.mem_univ c, fun x _ => ?_⟩
  have hcself : (c.1, c.2) ∈ ({c} : Finset (Fin 11 × Fin 8)) := Finset.mem_singleton.mpr rfl
  by_cases hx : (x.1, x.2) ∈ ({c} : Finset (Fin 11 × Fin 8))
  · have hxc : x = c := Finset.mem_singleton.mp hx
    subst hxc
    exact le_rfl
  · show (if (c.1, c.2) ∈ ({c} : Finset (Fin 11 × Fin 8)) then lowerTable readings c.1 c.2
        else upperTable readings c.1 c.2) ≤
      (if (x.1, x.2) ∈ ({c} : Finset (Fin 11 × Fin 8)) then lowerTable readings x.1 x.2
        else upperTable readings x.1 x.2)
    rw [if_pos hcself, if_neg hx]
    exact hlow.trans (hP.upper_floor x.1 x.2)

theorem adamFixed_minimizer_cells : minimizerCells F1AdamFixed.readings (47 / 8) = {(8, 0)} := by
  decide +kernel

theorem adamStep_minimizer_cells :
    minimizerCells F1AdamStep.readings (91 / 16) = {(7, 1), (7, 2), (8, 3)} := by
  decide +kernel

theorem adamCosine_minimizer_cells :
    minimizerCells F1AdamCosine.readings 5 =
      {(6, 1), (7, 1), (7, 2), (7, 3), (8, 2), (8, 3), (8, 4), (9, 6)} := by
  decide +kernel

theorem adamwFixed_minimizer_cells :
    minimizerCells F1AdamwFixed.readings (95 / 16) = {(6, 0), (7, 0)} := by
  decide +kernel

theorem adamwStep_minimizer_cells :
    minimizerCells F1AdamwStep.readings (79 / 16) = {(6, 4), (7, 5), (8, 5)} := by
  decide +kernel

theorem adamwCosine_minimizer_cells :
    minimizerCells F1AdamwCosine.readings 4 = {(6, 4), (6, 5), (7, 4), (7, 5), (8, 4)} := by
  decide +kernel

/-- With a fixed learning rate, every admitted Adam table has the unique minimizer at
learning-rate index 8 (1/2560) and decay index 0 (no L2 factor). -/
theorem adamFixed_unique_minimizer (score : PanelTable)
    (hread : ReportedSurface.Admitted F1AdamFixed.readings score) :
    minimizers Finset.univ (cellValue score) = {(8, 0)} := by
  have hsub := minimizers_subset adamFixed_floors score hread
  rw [adamFixed_minimizer_cells] at hsub
  obtain ⟨c, hc⟩ := (minimizers_nonempty_iff Finset.univ (cellValue score)).mpr cells_nonempty
  have hc8 : c = (8, 0) := Finset.mem_singleton.mp (hsub hc)
  subst hc8
  exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hc)

/-! ## Meanings stay attached; incompatible inputs are rejected -/

/-- Every node meaning is the `surface100` meaning of its panel: method, admitted
conventions, declared grid values, the schedule of its index and its node. -/
theorem meanings_are_surface100 (a : Fin 11) (d : Fin 8) :
    (F1AdamFixed.observation a d).meaning =
      Paper.surface100 .adam Paper.coupled (List.ofFn F1AdamFixed.learningRate)
        (List.ofFn F1AdamFixed.decay) (schedulePattern 0)
        (Paper.node (F1AdamFixed.learningRate a) (F1AdamFixed.decay d)) ∧
    (F1AdamStep.observation a d).meaning =
      Paper.surface100 .adam Paper.coupled (List.ofFn F1AdamStep.learningRate)
        (List.ofFn F1AdamStep.decay) (schedulePattern 1)
        (Paper.node (F1AdamStep.learningRate a) (F1AdamStep.decay d)) ∧
    (F1AdamCosine.observation a d).meaning =
      Paper.surface100 .adam Paper.coupled (List.ofFn F1AdamCosine.learningRate)
        (List.ofFn F1AdamCosine.decay) (schedulePattern 2)
        (Paper.node (F1AdamCosine.learningRate a) (F1AdamCosine.decay d)) ∧
    (F1AdamwFixed.observation a d).meaning =
      Paper.surface100 .adamw Paper.decoupled (List.ofFn F1AdamwFixed.learningRate)
        (List.ofFn F1AdamwFixed.decay) (schedulePattern 0)
        (Paper.node (F1AdamwFixed.learningRate a) (F1AdamwFixed.decay d)) ∧
    (F1AdamwStep.observation a d).meaning =
      Paper.surface100 .adamw Paper.decoupled (List.ofFn F1AdamwStep.learningRate)
        (List.ofFn F1AdamwStep.decay) (schedulePattern 1)
        (Paper.node (F1AdamwStep.learningRate a) (F1AdamwStep.decay d)) ∧
    (F1AdamwCosine.observation a d).meaning =
      Paper.surface100 .adamw Paper.decoupled (List.ofFn F1AdamwCosine.learningRate)
        (List.ofFn F1AdamwCosine.decay) (schedulePattern 2)
        (Paper.node (F1AdamwCosine.learningRate a) (F1AdamwCosine.decay d)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The shared fields of every `surface100` meaning: Top-1 error in percent, the
100-epoch horizon and endpoint budget, the declared schedule, and the unstated seed
convention. -/
theorem surface100_fields (m : Method) (c : Option (List CoefficientConvention))
    (rates decays : List ℚ) (p : SchedulePattern) (D : CellDomain) :
    (Paper.surface100 m c rates decays p D).metric = .top1 ∧
    (Paper.surface100 m c rates decays p D).unit = .percent ∧
    (Paper.surface100 m c rates decays p D).plan.horizon = some 100 ∧
    (Paper.surface100 m c rates decays p D).plan.endpointBudget = some 100 ∧
    (Paper.surface100 m c rates decays p D).conditions.schedule = some p ∧
    (Paper.surface100 m c rates decays p D).seeds = .unstated :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Runs containing an experiment labelled with the coupled L2 convention have no
quantity for any AdamW node, so they cannot be the designated runs of an AdamW panel. -/
theorem adamw_nodes_reject_coupled {n classes k r d' : ℕ} {unit : BudgetUnit}
    {s : EvaluationSet n classes} {design : Design unit k} {grid : ParameterGrid r d'}
    (runs : List (RunLabel × Experiment s design grid)) {p : RunLabel × Experiment s design grid}
    (hp : p ∈ runs) (hl : p.2.coefficientConvention = .l2) (a : Fin 11) (d : Fin 8) :
    (F1AdamwFixed.observation a d).meaning.quantity runs = none ∧
    (F1AdamwStep.observation a d).meaning.quantity runs = none ∧
    (F1AdamwCosine.observation a d).meaning.quantity runs = none := by
  have hn : ∀ μ : MeasurementMeaning, μ.conventions = Paper.decoupled → μ.quantity runs = none := by
    intro μ hμ
    refine MeasurementMeaning.quantity_eq_none_of_run hp fun hf => ?_
    have h2 : p.2.coefficientConvention ∈ [CoefficientConvention.rawDecay, .normalizedDecay] :=
      hf.2 _ hμ
    rw [hl] at h2
    simp at h2
  exact ⟨hn _ rfl, hn _ rfl, hn _ rfl⟩

/-- An empty run list satisfies no node premise: the unstated seed convention still
requires at least one run. -/
theorem empty_runs_rejected {n classes k r d' : ℕ} {unit : BudgetUnit}
    {s : EvaluationSet n classes} {design : Design unit k} {grid : ParameterGrid r d'}
    (a : Fin 11) (d : Fin 8) :
    ¬ ReportedHolds (F1AdamFixed.observation a d)
      ([] : List (RunLabel × Experiment s design grid)) := by
  apply not_reportedHolds_of_quantity
  apply MeasurementMeaning.quantity_eq_none_of_seeds
  intro h
  exact (show ([] : List ℕ) ≠ [] ∧ ([] : List ℕ).Nodup from h).1 rfl

/-- The readings constrain the tables: the zero table is admitted by no panel's
readings (shown for two panels). -/
theorem zero_table_not_admitted :
    ¬ ReportedSurface.Admitted F1AdamFixed.readings (fun _ _ => 0) ∧
    ¬ ReportedSurface.Admitted F1AdamwCosine.readings (fun _ _ => 0) := by
  decide +kernel

end AdamW.ReportedScheduleComparisonsChecks
