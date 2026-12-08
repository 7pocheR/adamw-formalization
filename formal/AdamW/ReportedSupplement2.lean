import AdamW.ExperimentComparisons
import AdamW.PaperSurfaces.S2Adam1800
import AdamW.PaperSurfaces.S3C100Raw

/-!
# Appendix D: standard Adam for 1800 epochs against AdamW for 100 epochs

TeX line 982 asks whether much longer runs (1800 epochs) of standard Adam (L2
regularization, fixed learning rate) make cosine annealing unnecessary. It
compares the 4 x 4 grid of SuppFigure 2 (`S2Adam1800`: Adam, coupled L2, fixed
rate, 1800 epochs, 26 2x96d ResNet) with SuppFigure 3, first row, middle column
(`S3C100Raw`: AdamW, raw decay, cosine pattern by TeX line 506, 100 epochs, 26
2x64d ResNet, 6 x 5 grid).

Terminal quantitative reading (census statement STMT-S2-AT-BEST-COMPARABLE,
objective OBJ-EXP-SUPP-ADAM1800): the signed difference of the two grid minima.
From the per-node reported-observation premises over one designated run
collection per panel, `reported_supplement2` constructs both complete score
tables, each entry the designated quantity of its own node meaning, and proves
with the existing finite minimum (`minimumValue`, `minimum`, `minimum_le`,
`minimum_attained`) that

* the minimum over all 16 S2 cells lies in `[141/32, 9/2]`;
* the minimum over all 30 S3 cells lies in `[61/16, 63/16]`;
* the S2 minimum minus the S3 minimum lies in `[15/32, 11/16]` percentage
  points; in particular it is positive.

The bounds are derived from the 46 node readings. The reported-input table's
precomputed minima and difference are not hypotheses. Its band-only narrower
readings are not used.

The two grids differ in method, coefficient convention, schedule, epoch budget,
network width and coordinate grid. Every one of these is retained in the compared
meanings (`ComparedSettings`, a conjunct of the result). The difference therefore
does not isolate the effect of the schedule, the decay rule, the architecture or
the tuning budget, and no criterion for "comparable" is introduced. It is a finite
comparison of conditional reported values, with no statistical or population claim
and no claim about untested settings (see the checks module for an admissible
extension that reverses the comparison).
-/

namespace AdamW.ReportedSupplement2

open AdamW.Execution AdamW.Execution.Paper.Surfaces
open AdamW.ExperimentComparisons

/-! ## Complete grids and the existing finite minimum -/

theorem s2Cells_nonempty : (Finset.univ : Finset (Fin 4 × Fin 4)).Nonempty :=
  ⟨(0, 0), Finset.mem_univ _⟩

theorem s3Cells_nonempty : (Finset.univ : Finset (Fin 6 × Fin 5)).Nonempty :=
  ⟨(0, 0), Finset.mem_univ _⟩

/-- On a nonempty domain the existing optional minimum is the existing minimum. -/
theorem minimumValue_eq_minimum {ι : Type*} (eligible : Finset ι) (score : ι → ℚ)
    (h : eligible.Nonempty) : minimumValue eligible score = some (minimum eligible score h) := by
  unfold minimumValue
  rw [dif_pos h]

/-- A common lower bound of every eligible score bounds the existing minimum. -/
theorem le_minimum_of_bound {ι : Type*} (eligible : Finset ι) (score : ι → ℚ)
    (h : eligible.Nonempty) {b : ℚ} (hb : ∀ i ∈ eligible, b ≤ score i) :
    b ≤ minimum eligible score h := by
  obtain ⟨i, hi, heq⟩ := minimum_attained eligible score h
  rw [← heq]
  exact hb i hi

/-- A complete score table from cellwise reported-observation premises over one
designated run collection: every entry is the designated quantity of its own node
meaning and is admitted by its own reading. -/
theorem table_of_reportedHolds {rates decays : ℕ}
    (observation : Fin rates → Fin decays → ReportedObservation) (runs : DesignatedRuns)
    (h : ∀ a d, ReportedHolds (observation a d) runs.runs) :
    ∃ score : Fin rates → Fin decays → ℚ,
      ∀ a d, (observation a d).meaning.quantity runs.runs = some (score a d) ∧
        (observation a d).reading.Admits (score a d) := by
  classical
  exact ⟨fun a d => Classical.choose (h a d), fun a d => Classical.choose_spec (h a d)⟩

/-! ## Interval facts of the complete readings (closed finite checks) -/

/-- Every S2 lower endpoint is at least 141/32. -/
theorem s2_lower_floor : ∀ a d : Fin 4, (141 / 32 : ℚ) ≤ (S2Adam1800.readings a d).lower := by
  decide +kernel

/-- Every S2 upper endpoint is at least 9/2. -/
theorem s2_upper_floor : ∀ a d : Fin 4, (9 / 2 : ℚ) ≤ (S2Adam1800.readings a d).upper := by
  decide +kernel

/-- The S2 node at learning rate 1e-4 and L2 factor 1e-4 attains both floors. -/
theorem s2_witness :
    S2Adam1800.learningRate 2 = (1 / 10000 : ℚ) ∧ S2Adam1800.decay 2 = (1 / 10000 : ℚ) ∧
      (S2Adam1800.readings 2 2).lower = 141 / 32 ∧ (S2Adam1800.readings 2 2).upper = 9 / 2 := by
  decide +kernel

/-- Every S3 lower endpoint is at least 61/16. -/
theorem s3_lower_floor :
    ∀ (a : Fin 6) (d : Fin 5), (61 / 16 : ℚ) ≤ (S3C100Raw.readings a d).lower := by
  decide +kernel

/-- Every S3 upper endpoint is at least 63/16. -/
theorem s3_upper_floor :
    ∀ (a : Fin 6) (d : Fin 5), (63 / 16 : ℚ) ≤ (S3C100Raw.readings a d).upper := by
  decide +kernel

/-- The S3 node at learning rate 1/16 * 0.01 and weight decay 1/4 * 0.001 attains
both floors. -/
theorem s3_witness :
    S3C100Raw.learningRate 3 = (1 / 1600 : ℚ) ∧ S3C100Raw.decay 2 = (1 / 4000 : ℚ) ∧
      (S3C100Raw.readings 3 2).lower = 61 / 16 ∧ (S3C100Raw.readings 3 2).upper = 63 / 16 := by
  decide +kernel

/-! ## Grid minima of every admitted table -/

/-- For every table admitted by the 16 S2 readings, the minimum over the complete
grid lies in `[141/32, 9/2]`. -/
theorem s2_minimum_bounds (score : Fin 4 → Fin 4 → ℚ)
    (hread : ∀ a d, (S2Adam1800.readings a d).Admits (score a d)) :
    (141 / 32 : ℚ) ≤ minimum Finset.univ (fun c : Fin 4 × Fin 4 => score c.1 c.2) s2Cells_nonempty ∧
      minimum Finset.univ (fun c : Fin 4 × Fin 4 => score c.1 c.2) s2Cells_nonempty ≤ 9 / 2 := by
  constructor
  · apply le_minimum_of_bound
    intro c _
    exact le_trans (s2_lower_floor c.1 c.2) (hread c.1 c.2).1
  · have hm : minimum Finset.univ (fun c : Fin 4 × Fin 4 => score c.1 c.2) s2Cells_nonempty ≤
        score 2 2 :=
      minimum_le Finset.univ (fun c : Fin 4 × Fin 4 => score c.1 c.2) s2Cells_nonempty
        (Finset.mem_univ ((2, 2) : Fin 4 × Fin 4))
    have hu : score 2 2 ≤ (S2Adam1800.readings 2 2).upper := (hread 2 2).2
    have hw : (S2Adam1800.readings 2 2).upper = 9 / 2 := s2_witness.2.2.2
    linarith

/-- For every table admitted by the 30 S3 readings, the minimum over the complete
grid lies in `[61/16, 63/16]`. -/
theorem s3_minimum_bounds (score : Fin 6 → Fin 5 → ℚ)
    (hread : ∀ a d, (S3C100Raw.readings a d).Admits (score a d)) :
    (61 / 16 : ℚ) ≤ minimum Finset.univ (fun c : Fin 6 × Fin 5 => score c.1 c.2) s3Cells_nonempty ∧
      minimum Finset.univ (fun c : Fin 6 × Fin 5 => score c.1 c.2) s3Cells_nonempty ≤ 63 / 16 := by
  constructor
  · apply le_minimum_of_bound
    intro c _
    exact le_trans (s3_lower_floor c.1 c.2) (hread c.1 c.2).1
  · have hm : minimum Finset.univ (fun c : Fin 6 × Fin 5 => score c.1 c.2) s3Cells_nonempty ≤
        score 3 2 :=
      minimum_le Finset.univ (fun c : Fin 6 × Fin 5 => score c.1 c.2) s3Cells_nonempty
        (Finset.mem_univ ((3, 2) : Fin 6 × Fin 5))
    have hu : score 3 2 ≤ (S3C100Raw.readings 3 2).upper := (hread 3 2).2
    have hw : (S3C100Raw.readings 3 2).upper = 63 / 16 := s3_witness.2.2.2
    linarith

/-- For every pair of admitted tables, the S2 grid minimum minus the S3 grid
minimum lies in `[15/32, 11/16]` percentage points. -/
theorem difference_bounds (s2 : Fin 4 → Fin 4 → ℚ) (s3 : Fin 6 → Fin 5 → ℚ)
    (h2 : ∀ a d, (S2Adam1800.readings a d).Admits (s2 a d))
    (h3 : ∀ a d, (S3C100Raw.readings a d).Admits (s3 a d)) :
    (15 / 32 : ℚ) ≤
        minimum Finset.univ (fun c : Fin 4 × Fin 4 => s2 c.1 c.2) s2Cells_nonempty -
          minimum Finset.univ (fun c : Fin 6 × Fin 5 => s3 c.1 c.2) s3Cells_nonempty ∧
      minimum Finset.univ (fun c : Fin 4 × Fin 4 => s2 c.1 c.2) s2Cells_nonempty -
          minimum Finset.univ (fun c : Fin 6 × Fin 5 => s3 c.1 c.2) s3Cells_nonempty ≤ 11 / 16 := by
  obtain ⟨l2, u2⟩ := s2_minimum_bounds s2 h2
  obtain ⟨l3, u3⟩ := s3_minimum_bounds s3 h3
  constructor <;> linarith

/-! ## The compared settings -/

/-- The declared settings of the two compared grids, retained in every compared
meaning whatever its selected cells: method, admitted coefficient conventions,
epoch horizon and endpoint budget, network depth, branches and width, schedule
pattern, and the complete declared coordinate values of each grid. -/
def ComparedSettings : Prop :=
  ∀ D E : CellDomain,
    (S2Adam1800.panelMeaning D).method = .adam ∧ (S3C100Raw.panelMeaning E).method = .adamw ∧
    (S2Adam1800.panelMeaning D).conventions = some [.l2] ∧
    (S3C100Raw.panelMeaning E).conventions = some [.rawDecay] ∧
    (S2Adam1800.panelMeaning D).plan.horizon = some 1800 ∧
    (S3C100Raw.panelMeaning E).plan.horizon = some 100 ∧
    (S2Adam1800.panelMeaning D).plan.endpointBudget = some 1800 ∧
    (S3C100Raw.panelMeaning E).plan.endpointBudget = some 100 ∧
    (S2Adam1800.panelMeaning D).conditions.depth = some 26 ∧
    (S3C100Raw.panelMeaning E).conditions.depth = some 26 ∧
    (S2Adam1800.panelMeaning D).conditions.residualBranches = some 2 ∧
    (S3C100Raw.panelMeaning E).conditions.residualBranches = some 2 ∧
    (S2Adam1800.panelMeaning D).conditions.firstBlockWidth = some 96 ∧
    (S3C100Raw.panelMeaning E).conditions.firstBlockWidth = some 64 ∧
    (S2Adam1800.panelMeaning D).conditions.schedule = some .fixed ∧
    (S3C100Raw.panelMeaning E).conditions.schedule = some .cosine ∧
    (S2Adam1800.panelMeaning D).learningRates = .values (List.ofFn S2Adam1800.learningRate) ∧
    (S2Adam1800.panelMeaning D).decays = .values (List.ofFn S2Adam1800.decay) ∧
    (S3C100Raw.panelMeaning E).learningRates = .values (List.ofFn S3C100Raw.learningRate) ∧
    (S3C100Raw.panelMeaning E).decays = .values (List.ofFn S3C100Raw.decay)

theorem comparedSettings : ComparedSettings := fun _ _ =>
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The terminal comparison -/

/-- STMT-S2-AT-BEST-COMPARABLE (TeX line 982), at its terminal quantitative
reading. The premises are the 16 S2 and the 30 S3 node observations over one
designated run collection per panel. The conclusion constructs both complete score
tables, each entry the designated quantity of its node meaning and admitted by its
reading, the two grid minima as the existing `minimumValue` over all cells, their
bounds, and the bounds of the signed difference S2 minus S3, together with the
retained differences of the two compared settings. It states no criterion for
"comparable", no causal attribution and nothing about untested settings. -/
theorem reported_supplement2 (adam1800 adamw100 : DesignatedRuns)
    (h2 : ∀ a d, ReportedHolds (S2Adam1800.observation a d) adam1800.runs)
    (h3 : ∀ a d, ReportedHolds (S3C100Raw.observation a d) adamw100.runs) :
    ComparedSettings ∧
    ∃ (s2 : Fin 4 → Fin 4 → ℚ) (s3 : Fin 6 → Fin 5 → ℚ) (m2 m3 : ℚ),
      (∀ a d, (S2Adam1800.observation a d).meaning.quantity adam1800.runs = some (s2 a d) ∧
        (S2Adam1800.readings a d).Admits (s2 a d)) ∧
      (∀ a d, (S3C100Raw.observation a d).meaning.quantity adamw100.runs = some (s3 a d) ∧
        (S3C100Raw.readings a d).Admits (s3 a d)) ∧
      minimumValue Finset.univ (fun c : Fin 4 × Fin 4 => s2 c.1 c.2) = some m2 ∧
      minimumValue Finset.univ (fun c : Fin 6 × Fin 5 => s3 c.1 c.2) = some m3 ∧
      141 / 32 ≤ m2 ∧ m2 ≤ 9 / 2 ∧ 61 / 16 ≤ m3 ∧ m3 ≤ 63 / 16 ∧
      15 / 32 ≤ m2 - m3 ∧ m2 - m3 ≤ 11 / 16 ∧ 0 < m2 - m3 := by
  obtain ⟨s2, hs2⟩ := table_of_reportedHolds S2Adam1800.observation adam1800 h2
  obtain ⟨s3, hs3⟩ := table_of_reportedHolds S3C100Raw.observation adamw100 h3
  have hr2 : ∀ a d, (S2Adam1800.readings a d).Admits (s2 a d) := fun a d => (hs2 a d).2
  have hr3 : ∀ a d, (S3C100Raw.readings a d).Admits (s3 a d) := fun a d => (hs3 a d).2
  obtain ⟨l2, u2⟩ := s2_minimum_bounds s2 hr2
  obtain ⟨l3, u3⟩ := s3_minimum_bounds s3 hr3
  refine ⟨comparedSettings, s2, s3,
    minimum Finset.univ (fun c : Fin 4 × Fin 4 => s2 c.1 c.2) s2Cells_nonempty,
    minimum Finset.univ (fun c : Fin 6 × Fin 5 => s3 c.1 c.2) s3Cells_nonempty,
    fun a d => ⟨(hs2 a d).1, hr2 a d⟩, fun a d => ⟨(hs3 a d).1, hr3 a d⟩,
    minimumValue_eq_minimum _ _ s2Cells_nonempty, minimumValue_eq_minimum _ _ s3Cells_nonempty,
    l2, u2, l3, u3, by linarith, by linarith, by linarith⟩

end AdamW.ReportedSupplement2
