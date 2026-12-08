import AdamW.ExperimentComparisons
import AdamW.PaperSurfaces.F2Sgd
import AdamW.PaperSurfaces.F2Sgdw

/-!
Finite consequences of the complete widened Figure 2 SGD and SGDW node
readings. Each numerical result is conditional on the reported observations
holding for one designated collection of runs per panel. The proofs use all
eleven declared rates and all eleven declared decay settings, including ties.
The SGDW result proves that no decay is an exact minimizer at every declared
rate. The finite results do not establish a statistical comparison or
qualitative separability.
-/

namespace AdamW.ReportedSurfaceFigure2

open AdamW.Execution AdamW.Execution.Paper.Surfaces
open AdamW.ExperimentComparisons

theorem decays_nonempty : (Finset.univ : Finset (Fin 11)).Nonempty :=
  ⟨0, Finset.mem_univ _⟩

/-- A complete table obtained from cellwise reported-observation premises.
Every entry remains associated with the quantity of its own node meaning. -/
private theorem table_of_reportedHolds
    (observation : Fin 11 → Fin 11 → ReportedObservation)
    (runs : DesignatedRuns)
    (h : ∀ a d, ReportedHolds (observation a d) runs.runs) :
    ∃ score : Fin 11 → Fin 11 → ℚ,
      ∀ a d, (observation a d).meaning.quantity runs.runs = some (score a d) ∧
        (observation a d).reading.Admits (score a d) := by
  classical
  refine ⟨fun a d => Classical.choose (h a d), ?_⟩
  intro a d
  exact Classical.choose_spec (h a d)

/-- A defined percent-valued node quantity is the factor-100 mean endpoint
error at the grid cell with the node's coordinate values. The grid may list
its coordinates in a different order from the reported panel. -/
theorem percent_node_quantity (runs : DesignatedRuns) (μ : MeasurementMeaning)
    (rate decay q : ℚ)
    (hdomain : μ.domain = AdamW.Execution.Paper.node rate decay)
    (hmetric : μ.metric = .top1) (hunit : μ.unit = .percent)
    (hq : μ.quantity runs.runs = some q) :
    ∃ (h : runs.design.plan.eligible.Nonempty)
      (c : Fin runs.rates × Fin runs.decays),
      runs.grid.learningRate c.1 = rate ∧
      runs.grid.decay c.2 = decay ∧
      q = (100 : ℚ) *
        (seedMean (runs.runs.map fun p =>
          (p.2.surface h).rate .top1 c.1 c.2)).getD 0 := by
  obtain ⟨h, c, hc, hscore⟩ := MeasurementMeaning.quantity_attained hq
  have hcoords : runs.grid.learningRate c.1 = rate ∧
      runs.grid.decay c.2 = decay := by
    rw [hdomain] at hc
    have hcell := (CellDomain.mem_cells _ runs.grid c).mp hc
    simpa [AdamW.Execution.Paper.node, CellDomain.holds] using hcell
  refine ⟨h, c, hcoords.1, hcoords.2, ?_⟩
  calc
    q = cellScore μ.metric μ.unit runs.runs h c := hscore.symm
    _ = (100 : ℚ) *
        (seedMean (runs.runs.map fun p =>
          (p.2.surface h).rate .top1 c.1 c.2)).getD 0 := by
      simp [cellScore, hmetric, hunit, ReportedUnit.scale]

/-- The reported source-rate and witness-rate indices denote the printed
learning-rate and decay values, rather than arbitrary table positions. -/
theorem declared_coordinates :
    F2Sgdw.learningRate 10 = (1 / 1024 : ℚ) ∧
    F2Sgdw.decay 4 = (1 / 4000 : ℚ) ∧
    F2Sgdw.learningRate 6 = (1 / 64 : ℚ) ∧
    F2Sgd.learningRate 10 = (1 / 1024 : ℚ) ∧
    F2Sgd.decay 10 = (2 / 125 : ℚ) ∧
    F2Sgd.learningRate 4 = (1 / 16 : ℚ) := by
  decide +kernel

/-- The source-rate SGDW reading for decay index 4 is strictly below the
lower reading endpoint of every other declared decay. -/
private theorem sgdw_source_separation :
    ∀ d : Fin 11, d ≠ 4 →
      (F2Sgdw.readings 10 4).upper < (F2Sgdw.readings 10 d).lower := by
  decide +kernel

/-- The source-rate SGD reading for decay index 10 is strictly below the
lower reading endpoint of every other declared decay. -/
private theorem sgd_source_separation :
    ∀ d : Fin 11, d ≠ 10 →
      (F2Sgd.readings 10 10).upper < (F2Sgd.readings 10 d).lower := by
  decide +kernel

/-- This closed finite check ranges over every declared SGDW rate and decay.
It is the interval arithmetic behind the uniform excess bound. -/
private theorem sgdw_uniform_interval :
    ∀ a d : Fin 11,
      (F2Sgdw.readings a 4).upper ≤
        (F2Sgdw.readings a d).lower + (7 / 16 : ℚ) := by
  intro a
  fin_cases a <;> decide +kernel

private theorem minimizers_singleton_of_strict (score : Fin 11 → ℚ)
    (chosen : Fin 11) (h : ∀ d, d ≠ chosen → score chosen < score d) :
    minimizers (Finset.univ : Finset (Fin 11)) score = {chosen} := by
  ext d
  constructor
  · intro hd
    by_contra hne
    have hne' : d ≠ chosen := by
      intro heq
      exact hne (Finset.mem_singleton.mpr heq)
    have hmin := ((mem_minimizers_iff _ _ _).mp hd).2 chosen (Finset.mem_univ _)
    exact (not_le_of_gt (h d hne')) hmin
  · intro hd
    have heq : d = chosen := Finset.mem_singleton.mp hd
    subst d
    apply (mem_minimizers_iff _ _ _).mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro j _
    by_cases hj : j = chosen
    · subst j
      exact le_rfl
    · exact (h j hj).le

private theorem excess_le_of_all (score : Fin 11 → ℚ) (chosen : Fin 11)
    (bound : ℚ) (h : ∀ d, score chosen ≤ score d + bound) :
    excessError (Finset.univ : Finset (Fin 11)) score decays_nonempty chosen ≤ bound := by
  obtain ⟨d, _, hd⟩ := minimum_attained
    (Finset.univ : Finset (Fin 11)) score decays_nonempty
  unfold excessError
  rw [← hd]
  linarith [h d]

/-- The SGDW decay at index 4 is the unique source-rate minimizer for every
score table admitted by the complete SGDW readings. -/
theorem sgdw_source_unique (score : Fin 11 → Fin 11 → ℚ)
    (hread : ∀ a d, (F2Sgdw.readings a d).Admits (score a d)) :
    minimizers (Finset.univ : Finset (Fin 11)) (score 10) = {4} := by
  apply minimizers_singleton_of_strict (score 10) 4
  intro d hd
  have hc := (hread 10 4).2
  have hd' := (hread 10 d).1
  exact lt_of_le_of_lt hc (lt_of_lt_of_le (sgdw_source_separation d hd) hd')

/-- The SGD decay at index 10 is the unique source-rate minimizer for every
score table admitted by the complete SGD readings. -/
theorem sgd_source_unique (score : Fin 11 → Fin 11 → ℚ)
    (hread : ∀ a d, (F2Sgd.readings a d).Admits (score a d)) :
    minimizers (Finset.univ : Finset (Fin 11)) (score 10) = {10} := by
  apply minimizers_singleton_of_strict (score 10) 10
  intro d hd
  have hc := (hread 10 10).2
  have hd' := (hread 10 d).1
  exact lt_of_le_of_lt hc (lt_of_lt_of_le (sgd_source_separation d hd) hd')

/-- Reusing SGDW decay index 4 incurs at most 7/16 percentage points of
slice excess at every one of the eleven declared rates. -/
theorem sgdw_reuse_upper (score : Fin 11 → Fin 11 → ℚ)
    (hread : ∀ a d, (F2Sgdw.readings a d).Admits (score a d)) :
    ∀ a, excessError (Finset.univ : Finset (Fin 11)) (score a)
      decays_nonempty 4 ≤ (7 / 16 : ℚ) := by
  intro a
  apply excess_le_of_all (score a) 4 (7 / 16)
  intro d
  have hc := (hread a 4).2
  have hd := (hread a d).1
  have hi := sgdw_uniform_interval a d
  linarith

private theorem sgdw_witness_interval :
    (1 / 16 : ℚ) ≤
      (F2Sgdw.readings 6 4).lower - (F2Sgdw.readings 6 5).upper := by
  decide +kernel

/-- At learning-rate index 6, SGDW decay index 4 incurs at least 1/16
percentage point of excess; index 5 supplies the comparison. -/
theorem sgdw_reuse_positive (score : Fin 11 → Fin 11 → ℚ)
    (hread : ∀ a d, (F2Sgdw.readings a d).Admits (score a d)) :
    (1 / 16 : ℚ) ≤ excessError (Finset.univ : Finset (Fin 11))
      (score 6) decays_nonempty 4 := by
  have hm := minimum_le (Finset.univ : Finset (Fin 11)) (score 6)
    decays_nonempty (Finset.mem_univ (5 : Fin 11))
  have hc := (hread 6 4).1
  have hd := (hread 6 5).2
  unfold excessError
  linarith [sgdw_witness_interval]

private theorem sgd_witness_interval :
    (47 / 16 : ℚ) ≤
      (F2Sgd.readings 4 10).lower - (F2Sgd.readings 4 6).upper := by
  decide +kernel

/-- At learning-rate index 4, reusing SGD decay index 10 incurs at least
47/16 percentage points of excess; index 6 supplies the comparison. -/
theorem sgd_reuse_lower (score : Fin 11 → Fin 11 → ℚ)
    (hread : ∀ a d, (F2Sgd.readings a d).Admits (score a d)) :
    (47 / 16 : ℚ) ≤ excessError (Finset.univ : Finset (Fin 11))
      (score 4) decays_nonempty 10 := by
  have hm := minimum_le (Finset.univ : Finset (Fin 11)) (score 4)
    decays_nonempty (Finset.mem_univ (6 : Fin 11))
  have hc := (hread 4 10).1
  have hd := (hread 4 6).2
  unfold excessError
  linarith [sgd_witness_interval]

/-- The exact common-minimizer condition fails on the admitted SGDW grid:
the unique source-rate choice has positive excess at another rate. -/
theorem sgdw_no_common_minimizer (score : Fin 11 → Fin 11 → ℚ)
    (hread : ∀ a d, (F2Sgdw.readings a d).Admits (score a d)) :
    ¬ ∃ d : Fin 11, ∀ a : Fin 11,
      d ∈ minimizers (Finset.univ : Finset (Fin 11)) (score a) := by
  rintro ⟨d, hd⟩
  have hsource : d = 4 := by
    have hmem : d ∈ ({4} : Finset (Fin 11)) := by
      rw [← sgdw_source_unique score hread]
      exact hd 10
    exact Finset.mem_singleton.mp hmem
  subst d
  have hzero : excessError (Finset.univ : Finset (Fin 11))
      (score 6) decays_nonempty 4 = 0 := by
    exact (excessError_eq_zero_iff _ _ _ (Finset.mem_univ (4 : Fin 11))).2 (hd 6)
  linarith [sgdw_reuse_positive score hread]

/-- The complete reported Figure 2 node observations imply the finite reuse
bounds and the absence of an exact common SGDW minimizer. Each score is the measured
`surface100` quantity on the corresponding panel's shared designated runs. -/
theorem reported_figure2_reuse (sgd sgdw : DesignatedRuns)
    (hsgd : ∀ a d, ReportedHolds (F2Sgd.observation a d) sgd.runs)
    (hsgdw : ∀ a d, ReportedHolds (F2Sgdw.observation a d) sgdw.runs) :
    ∃ sgdScore sgdwScore : Fin 11 → Fin 11 → ℚ,
      (∀ a d, (F2Sgd.observation a d).meaning.quantity sgd.runs =
          some (sgdScore a d) ∧
        (F2Sgd.observation a d).reading.Admits (sgdScore a d)) ∧
      (∀ a d, (F2Sgdw.observation a d).meaning.quantity sgdw.runs =
          some (sgdwScore a d) ∧
        (F2Sgdw.observation a d).reading.Admits (sgdwScore a d)) ∧
      minimizers (Finset.univ : Finset (Fin 11)) (sgdwScore 10) = {4} ∧
      minimizers (Finset.univ : Finset (Fin 11)) (sgdScore 10) = {10} ∧
      (∀ a, excessError (Finset.univ : Finset (Fin 11)) (sgdwScore a)
        decays_nonempty 4 ≤ (7 / 16 : ℚ)) ∧
      (1 / 16 : ℚ) ≤ excessError (Finset.univ : Finset (Fin 11))
        (sgdwScore 6) decays_nonempty 4 ∧
      (47 / 16 : ℚ) ≤ excessError (Finset.univ : Finset (Fin 11))
        (sgdScore 4) decays_nonempty 10 ∧
      (∀ a, excessError (Finset.univ : Finset (Fin 11)) (sgdwScore a)
        decays_nonempty 4 < excessError (Finset.univ : Finset (Fin 11))
          (sgdScore 4) decays_nonempty 10) ∧
      (¬ ∃ d : Fin 11, ∀ a : Fin 11,
        d ∈ minimizers (Finset.univ : Finset (Fin 11)) (sgdwScore a)) := by
  obtain ⟨sgdScore, hs⟩ := table_of_reportedHolds F2Sgd.observation sgd hsgd
  obtain ⟨sgdwScore, hw⟩ := table_of_reportedHolds F2Sgdw.observation sgdw hsgdw
  have hsread : ∀ a d, (F2Sgd.readings a d).Admits (sgdScore a d) := by
    intro a d
    exact (hs a d).2
  have hwread : ∀ a d, (F2Sgdw.readings a d).Admits (sgdwScore a d) := by
    intro a d
    exact (hw a d).2
  have hwu := sgdw_reuse_upper sgdwScore hwread
  have hsl := sgd_reuse_lower sgdScore hsread
  have hstrict : ∀ a, excessError (Finset.univ : Finset (Fin 11))
      (sgdwScore a) decays_nonempty 4 < excessError
        (Finset.univ : Finset (Fin 11)) (sgdScore 4) decays_nonempty 10 := by
    intro a
    linarith [hwu a]
  exact ⟨sgdScore, sgdwScore, hs, hw, sgdw_source_unique sgdwScore hwread,
    sgd_source_unique sgdScore hsread, hwu, sgdw_reuse_positive sgdwScore hwread,
    hsl, hstrict, sgdw_no_common_minimizer sgdwScore hwread⟩

end AdamW.ReportedSurfaceFigure2

