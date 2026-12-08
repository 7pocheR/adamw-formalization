import AdamW.ReportedSurface
import AdamW.PaperSurfaces.F2Sgd
import AdamW.PaperSurfaces.F2Sgdw
import AdamW.PaperSurfaces.F2Adam
import AdamW.PaperSurfaces.F2Adamw

/-!
Complete all-rate fixed-decay excess thresholds for the four Figure 2 panels.
Each pair gives the least tolerance for possible and robust near-optimality,
in percentage points, in decay-index order. Every comparison uses all eleven
rates and all eleven decays, including the censored reading intervals. These
are deductions from conditional reported readings, not replicated values or
an interpretation of the paper's qualitative terminology.
-/

namespace AdamW.ReportedSurfaceFigure2Thresholds

open AdamW.ReportedSurface AdamW.Execution AdamW.Execution.Paper
open AdamW.Execution.Paper.Surfaces

private abbrev allRates : Finset (Fin 11) := Finset.univ

private theorem allRates_nonempty : allRates.Nonempty :=
  ⟨0, Finset.mem_univ _⟩

private theorem rat_pair_fst {a b : ℚ} (p : ℚ × ℚ)
    (h : (a, b) = p) : a = p.1 := by
  cases h
  rfl

private theorem rat_pair_snd {a b : ℚ} (p : ℚ × ℚ)
    (h : (a, b) = p) : b = p.2 := by
  cases h
  rfl

/-- SGD: possible and robust maximum-excess thresholds, by decay index. -/
def sgdProfile : Fin 11 → ℚ × ℚ :=
  ![(5/2, 767/8), (5/2, 767/8), (5/2, 767/8), (5/2, 767/8),
    (19/8, 1531/16), (19/8, 1531/16), (41/16, 767/8),
    (41/16, 96), (47/16, 385/4), (47/16, 385/4), (47/16, 385/4)]

/-- SGDW: possible and robust maximum-excess thresholds, by decay index. -/
def sgdwProfile : Fin 11 → ℚ × ℚ :=
  ![(45/16, 769/8), (39/16, 1533/16), (19/8, 383/4),
    (13/16, 1507/16), (1/16, 7/16), (7/8, 1507/16),
    (25/16, 1519/16), (11/4, 1537/16),
    (23/8, 385/4), (23/8, 385/4), (23/8, 385/4)]

/-- Adam: possible and robust maximum-excess thresholds, by decay index. -/
def adamProfile : Fin 11 → ℚ × ℚ :=
  ![(11/8, 1515/16), (11/8, 1515/16), (11/8, 1515/16),
    (11/8, 1515/16), (7/4, 1521/16), (7/4, 1521/16),
    (7/4, 1521/16), (15/8, 381/4), (15/8, 381/4),
    (15/8, 381/4), (15/8, 381/4)]

/-- AdamW: possible and robust maximum-excess thresholds, by decay index. -/
def adamwProfile : Fin 11 → ℚ × ℚ :=
  ![(17/8, 1527/16), (17/8, 1527/16), (25/16, 745/8),
    (11/16, 745/8), (0, 745/8), (21/16, 745/8),
    (19/8, 1533/16), (23/8, 385/4), (23/8, 385/4),
    (23/8, 385/4), (23/8, 385/4)]

/-- Exact finite identity using the complete SGD reading table. -/
theorem sgd_profile_exact (d : Fin 11) :
    (maxPossibleThreshold F2Sgd.readings allRates allRates_nonempty d,
      maxRobustThreshold F2Sgd.readings allRates allRates_nonempty d) =
        sgdProfile d := by
  fin_cases d <;> decide +kernel

/-- Exact finite identity using the complete SGDW reading table. -/
theorem sgdw_profile_exact (d : Fin 11) :
    (maxPossibleThreshold F2Sgdw.readings allRates allRates_nonempty d,
      maxRobustThreshold F2Sgdw.readings allRates allRates_nonempty d) =
        sgdwProfile d := by
  fin_cases d <;> decide +kernel

/-- Exact finite identity using the complete Adam reading table. -/
theorem adam_profile_exact (d : Fin 11) :
    (maxPossibleThreshold F2Adam.readings allRates allRates_nonempty d,
      maxRobustThreshold F2Adam.readings allRates allRates_nonempty d) =
        adamProfile d := by
  fin_cases d <;> decide +kernel

/-- Exact finite identity using the complete AdamW reading table. -/
theorem adamw_profile_exact (d : Fin 11) :
    (maxPossibleThreshold F2Adamw.readings allRates allRates_nonempty d,
      maxRobustThreshold F2Adamw.readings allRates allRates_nonempty d) =
        adamwProfile d := by
  fin_cases d <;> decide +kernel

/-- Conditional result for one panel: the quantities are those of its designated
node meanings, each admitted by that node's own reading. The threshold tests
hold at every rational tolerance, and the measured maximum excess is bounded
by the two exact thresholds. -/
def PanelResult (quantities : Fin 11 → Fin 11 → Option ℚ)
    (table : ReadingTable 11 11) (profile : Fin 11 → ℚ × ℚ) : Prop :=
  ∃ score : ScoreTable 11 11,
    (∀ a d, quantities a d = some (score a d) ∧ (table a d).Admits (score a d)) ∧
    (∀ ε d, d ∈ possibleCommon table allRates ε ↔ (profile d).1 ≤ ε) ∧
    (∀ ε d, d ∈ robustCommon table allRates ε ↔ (profile d).2 ≤ ε) ∧
    (∀ d, (profile d).1 ≤ maxExcess score allRates allRates_nonempty d ∧
      maxExcess score allRates allRates_nonempty d ≤ (profile d).2)

/-- A shared bridge from per-node reported observations to the existing exact
all-tolerance and excess theorems. The two equality premises must be proved for
each panel: neither a table/observation association nor a quantity/meaning
association is inferred from a label. -/
theorem panel_result_of_reportedHolds (runs : DesignatedRuns)
    (observation : Fin 11 → Fin 11 → ReportedObservation)
    (quantities : Fin 11 → Fin 11 → Option ℚ)
    (table : ReadingTable 11 11) (profile : Fin 11 → ℚ × ℚ)
    (hquantity : ∀ a d, (observation a d).meaning.quantity runs.runs = quantities a d)
    (hreading : ∀ a d, (observation a d).reading = table a d)
    (hprofile : ∀ d,
      (maxPossibleThreshold table allRates allRates_nonempty d,
        maxRobustThreshold table allRates allRates_nonempty d) = profile d)
    (hholds : ∀ a d, ReportedHolds (observation a d) runs.runs) :
    PanelResult quantities table profile := by
  classical
  let score : ScoreTable 11 11 := fun a d => Classical.choose (hholds a d)
  have hcells : ∀ a d, quantities a d = some (score a d) ∧
      (table a d).Admits (score a d) := by
    intro a d
    obtain ⟨hq, hr⟩ := Classical.choose_spec (hholds a d)
    exact ⟨(hquantity a d).symm.trans hq, (hreading a d) ▸ hr⟩
  have hadm : Admitted table score := fun a d => (hcells a d).2
  refine ⟨score, hcells, ?_, ?_, ?_⟩
  · intro ε d
    have hp : maxPossibleThreshold table allRates allRates_nonempty d =
        (profile d).1 := rat_pair_fst (profile d) (hprofile d)
    rw [mem_possibleCommon_iff_max table allRates allRates_nonempty ε d, hp]
  · intro ε d
    have hr : maxRobustThreshold table allRates allRates_nonempty d =
        (profile d).2 := rat_pair_snd (profile d) (hprofile d)
    rw [mem_robustCommon_iff_max table allRates allRates_nonempty ε d, hr]
  · intro d
    have hp : maxPossibleThreshold table allRates allRates_nonempty d =
        (profile d).1 := rat_pair_fst (profile d) (hprofile d)
    have hr : maxRobustThreshold table allRates allRates_nonempty d =
        (profile d).2 := rat_pair_snd (profile d) (hprofile d)
    constructor
    · rw [← hp]
      exact maxPossibleThreshold_le_maxExcess hadm allRates allRates_nonempty d
    · rw [← hr]
      exact maxExcess_le_maxRobustThreshold hadm allRates allRates_nonempty d

/-- The SGD measurements are the percent Top-1 node quantities specified by
the SGD panel, on its designated runs, at the table's exact intervals. -/
theorem sgd_reported (runs : DesignatedRuns)
    (h : ∀ a d, ReportedHolds (F2Sgd.observation a d) runs.runs) :
    PanelResult (fun a d =>
      (surface100 .sgd coupled (List.ofFn F2Sgd.learningRate)
        (List.ofFn F2Sgd.decay) .cosine
        (node (F2Sgd.learningRate a) (F2Sgd.decay d))).quantity runs.runs)
      F2Sgd.readings sgdProfile := by
  exact panel_result_of_reportedHolds runs F2Sgd.observation _ F2Sgd.readings
    sgdProfile (by intro a d; rfl) (by intro a d; rfl) sgd_profile_exact h

/-- The corresponding SGDW measurements on the SGDW panel's designated runs. -/
theorem sgdw_reported (runs : DesignatedRuns)
    (h : ∀ a d, ReportedHolds (F2Sgdw.observation a d) runs.runs) :
    PanelResult (fun a d =>
      (surface100 .sgdw decoupled (List.ofFn F2Sgdw.learningRate)
        (List.ofFn F2Sgdw.decay) .cosine
        (node (F2Sgdw.learningRate a) (F2Sgdw.decay d))).quantity runs.runs)
      F2Sgdw.readings sgdwProfile := by
  exact panel_result_of_reportedHolds runs F2Sgdw.observation _ F2Sgdw.readings
    sgdwProfile (by intro a d; rfl) (by intro a d; rfl) sgdw_profile_exact h

/-- The corresponding Adam measurements on the Adam panel's designated runs. -/
theorem adam_reported (runs : DesignatedRuns)
    (h : ∀ a d, ReportedHolds (F2Adam.observation a d) runs.runs) :
    PanelResult (fun a d =>
      (surface100 .adam coupled (List.ofFn F2Adam.learningRate)
        (List.ofFn F2Adam.decay) .cosine
        (node (F2Adam.learningRate a) (F2Adam.decay d))).quantity runs.runs)
      F2Adam.readings adamProfile := by
  exact panel_result_of_reportedHolds runs F2Adam.observation _ F2Adam.readings
    adamProfile (by intro a d; rfl) (by intro a d; rfl) adam_profile_exact h

/-- The corresponding AdamW measurements on the AdamW panel's designated runs. -/
theorem adamw_reported (runs : DesignatedRuns)
    (h : ∀ a d, ReportedHolds (F2Adamw.observation a d) runs.runs) :
    PanelResult (fun a d =>
      (surface100 .adamw decoupled (List.ofFn F2Adamw.learningRate)
        (List.ofFn F2Adamw.decay) .cosine
        (node (F2Adamw.learningRate a) (F2Adamw.decay d))).quantity runs.runs)
      F2Adamw.readings adamwProfile := by
  exact panel_result_of_reportedHolds runs F2Adamw.observation _ F2Adamw.readings
    adamwProfile (by intro a d; rfl) (by intro a d; rfl) adamw_profile_exact h

/-- SGDW decay index 4 is 1/4000 across all eleven learning rates. This choice
has maximum excess at most 7/16 percentage points, whereas every fixed SGD
choice has maximum excess at least 19/8. The strict comparison concerns excess
within each panel, not test-error dominance, qualitative separability, or
learning-rate/decay independence. -/
theorem sgdw_index4_vs_every_sgd (sgdwScore sgdScore : ScoreTable 11 11)
    (hsgdw : Admitted F2Sgdw.readings sgdwScore)
    (hsgd : Admitted F2Sgd.readings sgdScore) :
    maxExcess sgdwScore allRates allRates_nonempty 4 ≤ (7/16 : ℚ) ∧
      (∀ d, (19/8 : ℚ) ≤ maxExcess sgdScore allRates allRates_nonempty d) ∧
      (∀ d, maxExcess sgdwScore allRates allRates_nonempty 4 <
        maxExcess sgdScore allRates allRates_nonempty d) := by
  have hsgdwProfile : sgdwProfile 4 = ((1/16 : ℚ), (7/16 : ℚ)) := by
    decide +kernel
  have hsgdLower : ∀ d : Fin 11, (19/8 : ℚ) ≤ (sgdProfile d).1 := by
    intro d
    fin_cases d <;> decide +kernel
  have hupper : maxExcess sgdwScore allRates allRates_nonempty 4 ≤ (7/16 : ℚ) := by
    have h := maxExcess_le_maxRobustThreshold hsgdw allRates allRates_nonempty 4
    have hp : maxRobustThreshold F2Sgdw.readings allRates allRates_nonempty 4 =
        (sgdwProfile 4).2 := rat_pair_snd (sgdwProfile 4) (sgdw_profile_exact 4)
    rw [hp, hsgdwProfile] at h
    exact h
  have hlower : ∀ d, (19/8 : ℚ) ≤ maxExcess sgdScore allRates allRates_nonempty d := by
    intro d
    have h := maxPossibleThreshold_le_maxExcess hsgd allRates allRates_nonempty d
    have hp : maxPossibleThreshold F2Sgd.readings allRates allRates_nonempty d =
        (sgdProfile d).1 := rat_pair_fst (sgdProfile d) (sgd_profile_exact d)
    rw [hp] at h
    exact (hsgdLower d).trans h
  refine ⟨hupper, hlower, ?_⟩
  intro d
  exact lt_of_le_of_lt hupper (lt_of_lt_of_le (by norm_num) (hlower d))

/-- Each Adam decay has strictly positive possible maximum excess on this
complete admitted surface. -/
theorem adam_possible_threshold_positive (d : Fin 11) :
    0 < maxPossibleThreshold F2Adam.readings allRates allRates_nonempty d := by
  have hp : maxPossibleThreshold F2Adam.readings allRates allRates_nonempty d =
      (adamProfile d).1 := rat_pair_fst (adamProfile d) (adam_profile_exact d)
  rw [hp]
  fin_cases d <;> decide +kernel

/-- AdamW decay index 4 can have zero maximum excess in an admitted score
table, yet its robust threshold is 745/8 because all censored cells remain. -/
theorem adamw_index4_thresholds :
    maxPossibleThreshold F2Adamw.readings allRates allRates_nonempty 4 = 0 ∧
      maxRobustThreshold F2Adamw.readings allRates allRates_nonempty 4 =
        (745/8 : ℚ) := by
  have hp := adamw_profile_exact 4
  have hv : adamwProfile 4 = ((0 : ℚ), (745/8 : ℚ)) := by decide +kernel
  rw [hv] at hp
  exact ⟨rat_pair_fst ((0 : ℚ), (745/8 : ℚ)) hp,
    rat_pair_snd ((0 : ℚ), (745/8 : ℚ)) hp⟩

/-- The two endpoints above are attained by abstract admitted tables. This
asserts no historical realization by a designated run. -/
theorem adamw_index4_admitted_endpoints :
    Admitted F2Adamw.readings (favoring F2Adamw.readings 4) ∧
      Admitted F2Adamw.readings (disfavoring F2Adamw.readings 4) ∧
      maxExcess (favoring F2Adamw.readings 4) allRates allRates_nonempty 4 = 0 ∧
      maxExcess (disfavoring F2Adamw.readings 4) allRates allRates_nonempty 4 =
        (745/8 : ℚ) := by
  obtain ⟨hp, hr⟩ := adamw_index4_thresholds
  exact ⟨admitted_favoring F2Adamw.readings 4,
    admitted_disfavoring F2Adamw.readings 4,
    (maxExcess_favoring F2Adamw.readings allRates allRates_nonempty 4).trans hp,
    (maxExcess_disfavoring F2Adamw.readings allRates allRates_nonempty 4).trans hr⟩

end AdamW.ReportedSurfaceFigure2Thresholds
