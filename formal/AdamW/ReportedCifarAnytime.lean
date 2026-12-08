import AdamW.ReportedFigure4Comparisons
import AdamW.TerminalReports

/-!
# CIFAR-10 Figure 4: terminal and finite anytime deductions

Errors are displayed Top-1 percentages. The common nominal epoch-1500 query is
the endpoint of the restart curves and an interior point of the ordinary
curves. The separately named comparison with epoch 1800 has unequal budgets.

Finite curves retain arbitrary eligible samples, including the indicated
markers. Bounds on every eligible sample in specified budget regions are
independent reading premises. Neither a desired crossing nor monotonic error
is a premise. Historical checkpoint coverage, aggregation and execution are
not supplied by this representation. See `reported-cifar-anytime.md` and
`figure4-cifar-anytime-20261025.json` for geometry and interpretation.
-/

namespace AdamW.ReportedCifarAnytime

open Execution ExperimentComparisons

inductive Series where
  | adam | adamw | sgdw | adamwr | sgdwr
  deriving DecidableEq, Repr

def source (s : Series) : PaperLocation where
  paper := "arXiv:1711.05101v3"
  file := "restarts.pdf"
  sha256 := "1b0860c1ca72fe0ffec0421150c16051e2b26817f486cc0d9409cd83ebec0444"
  item := "Figure 4 left, CIFAR-10 Top-1 test error, nominal epoch 1500: " ++
    match s with
    | .adam => "Adam, magenta star"
    | .adamw => "AdamW, blue square"
    | .sgdw => "SGDW, green triangle"
    | .adamwr => "AdamWR, black circle"
    | .sgdwr => "SGDWR, red diamond"

def errorUnit : ReportedUnit := .percent
def budgetUnit : BudgetUnit := .epochs
def commonBudget : ℚ := 1500

def horizon : Series → ℚ
  | .adamwr | .sgdwr => 1500
  | _ => 1800

def terminalLower : Series → ℚ
  | .adam => 15 / 4
  | .adamw => 69 / 20
  | .sgdw => 13 / 4
  | .adamwr => 16 / 5
  | .sgdwr => 29 / 10

def terminalUpper : Series → ℚ
  | .adam => 39 / 10
  | .adamw => 18 / 5
  | .sgdw => 17 / 5
  | .adamwr => 67 / 20
  | .sgdwr => 61 / 20

def terminalReading (s : Series) : Reading :=
  .figure (terminalLower s) (terminalUpper s)
    (by cases s <;> norm_num [terminalLower, terminalUpper])
    "Manual ordinate enclosures at the common nominal 1500-epoch abscissa; percent."

/-- Direct displayed aggregates; no invented predictions or seed records.
Alignment at a common abscissa is an explicit interpretation premise. Its
calibrated budget is uncertain; overlapping independent intervals alone would
not establish the shared abscissa. -/
structure At1500 where
  budget : ℚ
  budget_admitted : 1480 ≤ budget ∧ budget ≤ 1510
  error : Series → ℚ
  admitted : ∀ s, (terminalReading s).Admits (error s)

theorem terminal_bounds (a : At1500) (s : Series) :
    terminalLower s ≤ a.error s ∧ a.error s ≤ terminalUpper s :=
  a.admitted s

/-- Candidate minus baseline, in percentage points. -/
theorem terminal_difference (a : At1500) (candidate baseline : Series) :
    terminalLower candidate - terminalUpper baseline ≤
        a.error candidate - a.error baseline ∧
      a.error candidate - a.error baseline ≤
        terminalUpper candidate - terminalLower baseline := by
  have hc := terminal_bounds a candidate
  have hb := terminal_bounds a baseline
  constructor <;> linarith [hc.1, hc.2, hb.1, hb.2]

theorem adamwr_minus_sgdwr_at1500 (a : At1500) :
    3 / 20 ≤ a.error .adamwr - a.error .sgdwr ∧
      a.error .adamwr - a.error .sgdwr ≤ 9 / 20 := by
  have h := terminal_difference a .adamwr .sgdwr
  norm_num [terminalLower, terminalUpper] at h
  constructor <;> linarith [h.1, h.2]

theorem adamwr_minus_adamw_at1500 (a : At1500) :
    -2 / 5 ≤ a.error .adamwr - a.error .adamw ∧
      a.error .adamwr - a.error .adamw ≤ -1 / 10 := by
  have h := terminal_difference a .adamwr .adamw
  norm_num [terminalLower, terminalUpper] at h
  constructor <;> linarith [h.1, h.2]

theorem adamwr_minus_adam_at1500 (a : At1500) :
    -7 / 10 ≤ a.error .adamwr - a.error .adam ∧
      a.error .adamwr - a.error .adam ≤ -2 / 5 := by
  have h := terminal_difference a .adamwr .adam
  norm_num [terminalLower, terminalUpper] at h
  constructor <;> linarith [h.1, h.2]

theorem sgdwr_minus_sgdw_at1500 (a : At1500) :
    -1 / 2 ≤ a.error .sgdwr - a.error .sgdw ∧
      a.error .sgdwr - a.error .sgdw ≤ -1 / 5 := by
  have h := terminal_difference a .sgdwr .sgdw
  norm_num [terminalLower, terminalUpper] at h
  constructor <;> linarith [h.1, h.2]

/-- Fraction of the Adam-to-SGDWR gap removed by AdamWR at the same budget.
This is an arithmetic fraction, not a definition of qualitative comparability. -/
def gapReduction (a : At1500) : ℚ :=
  (a.error .adam - a.error .adamwr) / (a.error .adam - a.error .sgdwr)

theorem gapReduction_bounds (a : At1500) :
    0 < a.error .adam - a.error .sgdwr ∧
      8 / 17 ≤ gapReduction a ∧ gapReduction a ≤ 14 / 17 := by
  have ha := terminal_bounds a .adam
  have hr := terminal_bounds a .adamwr
  have hs := terminal_bounds a .sgdwr
  simp only [terminalLower, terminalUpper] at ha hr hs
  have hp : 0 < a.error .adam - a.error .sgdwr := by linarith [ha.1, hs.2]
  refine ⟨hp, ?_, ?_⟩
  · apply (le_div_iff₀ hp).mpr
    linarith [ha.1, hr.2, hs.1]
  · apply (div_le_iff₀ hp).mpr
    linarith [ha.2, hr.1, hs.2]

/-- Explicitly different endpoints: AdamWR at nominal 1500 minus AdamW at 1800.
The second input keeps the existing designated-quantity meaning and its
additional aggregation/selection conditions. No same-run association follows. -/
theorem restart1500_minus_adamw1800 (a : At1500) (w : DesignatedRuns)
    (hw : ReportedHolds Execution.Paper.f4LeftAdamwEnd w.runs) :
    ∃ q : ℚ, Execution.Paper.f4LeftAdamwEnd.meaning.quantity w.runs = some q ∧
      603 / 10000 ≤ a.error .adamwr - q ∧
      a.error .adamwr - q ≤ 2391 / 10000 := by
  obtain ⟨q, hq, hl, hu⟩ := Execution.Paper.holds_figure hw rfl
  have hr := terminal_bounds a .adamwr
  simp only [terminalLower, terminalUpper] at hr
  exact ⟨q, hq, by linarith [hr.1], by linarith [hr.2]⟩

abbrev Marker := Fin 3
abbrev Query := Fin 4

def markerBudgetLower : Marker → ℚ := ![90, 290, 690]
def markerBudgetUpper : Marker → ℚ := ![110, 310, 710]
def baselineMarkerLower : Marker → ℚ := ![27 / 5, 5, 23 / 5]
def baselineMarkerUpper : Marker → ℚ := ![13 / 2, 28 / 5, 5]
def restartMarkerLower : Marker → ℚ := ![79 / 20, 33 / 10, 3]
def restartMarkerUpper : Marker → ℚ := ![41 / 10, 7 / 2, 16 / 5]

/-- Queries, not asserted historical evaluation times. -/
def deadline : Query → ℚ := ![110, 310, 710, 1050]
def retainedMarker : Query → Marker := ![0, 1, 2, 2]

/-- Error enclosures for *every* eligible sample in [0, deadline j]. These
constants are independent of the later target and comparison. -/
def baselinePrefixLower : Query → ℚ := ![27 / 5, 5, 23 / 5, 21 / 5]
def restartPrefixLower : Query → ℚ := ![19 / 5, 31 / 10, 29 / 10, 29 / 10]

/-- A finite ordered collection of displayed ordinates, with declared
eligibility. It is not a reconstruction of historical evaluations. -/
structure DisplayedCurve (k : ℕ) where
  plan : CheckpointPlan .epochs k
  error : Fin k → ℚ
  error_range : ∀ i ∈ plan.eligible, 0 ≤ error i ∧ error i ≤ 100

def available {k : ℕ} (c : DisplayedCurve k) (t : ℚ) : Finset (Fin k) :=
  c.plan.eligible.filter fun i => c.plan.budget i ≤ t

def best {k : ℕ} (c : DisplayedCurve k) (t : ℚ) : Option ℚ :=
  minimumValue (available c t) c.error

def first {k : ℕ} (c : DisplayedCurve k) (target : ℚ) : Option (Fin k) :=
  TerminalReports.firstAtMost c.plan.eligible c.error target

theorem best_none_iff {k : ℕ} (c : DisplayedCurve k) (t : ℚ) :
    best c t = none ↔ available c t = ∅ :=
  minimumValue_eq_none_iff _ _

theorem first_none_iff {k : ℕ} (c : DisplayedCurve k) (q : ℚ) :
    first c q = none ↔ ∀ i ∈ c.plan.eligible, q < c.error i :=
  TerminalReports.firstAtMost_eq_none_iff _ _ _

theorem best_bounds_of_enclosure {k : ℕ} (c : DisplayedCurve k)
    (t lower upper : ℚ) (w : Fin k)
    (hw : w ∈ c.plan.eligible) (ht : c.plan.budget w ≤ t)
    (hu : c.error w ≤ upper)
    (hl : ∀ i ∈ c.plan.eligible, c.plan.budget i ≤ t → lower ≤ c.error i) :
    ∃ v, best c t = some v ∧ lower ≤ v ∧ v ≤ upper := by
  have hmem : w ∈ available c t := Finset.mem_filter.mpr ⟨hw, ht⟩
  have hn : (available c t).Nonempty := ⟨w, hmem⟩
  obtain ⟨i, hi, heq⟩ := minimum_attained (available c t) c.error hn
  refine ⟨minimum (available c t) c.error hn, ?_, ?_, ?_⟩
  · simp [best, minimumValue, hn]
  · rw [← heq]
    exact hl i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  · exact (minimum_le (available c t) c.error hn hmem).trans hu

/-- A qualifying sample makes the finite first query defined. -/
theorem first_exists_of_sample {k : ℕ} (c : DisplayedCurve k) (q : ℚ)
    (w : Fin k) (hw : w ∈ c.plan.eligible) (hq : c.error w ≤ q) :
    ∃ i, first c q = some i := by
  apply (firstIndex_exists_iff (TerminalReports.atMost c.plan.eligible c.error q)).mpr
  exact ⟨w, Finset.mem_filter.mpr ⟨hw, hq⟩⟩

/-- Independent geometric inputs sufficient for the consumed finite queries.
The two curves can have different sample counts, budgets and eligibility masks.
Every indicated marker remains available after later restarts. -/
structure CurveAssignment (kw kr : ℕ) where
  terminal : At1500
  baseline : DisplayedCurve kw
  restart : DisplayedCurve kr
  baseline_horizon : ∀ i ∈ baseline.plan.eligible, baseline.plan.budget i ≤ 1800
  restart_horizon : ∀ i ∈ restart.plan.eligible, restart.plan.budget i ≤ terminal.budget
  baselineAt1500 : Fin kw
  restartAt1500 : Fin kr
  baseline_terminal_eligible : baselineAt1500 ∈ baseline.plan.eligible
  restart_terminal_eligible : restartAt1500 ∈ restart.plan.eligible
  baseline_terminal_budget : baseline.plan.budget baselineAt1500 = terminal.budget
  restart_terminal_budget : restart.plan.budget restartAt1500 = terminal.budget
  baseline_terminal_error : baseline.error baselineAt1500 = terminal.error .adamw
  restart_terminal_error : restart.error restartAt1500 = terminal.error .adamwr
  baselineMarker : Marker → Fin kw
  restartMarker : Marker → Fin kr
  baseline_marker_eligible : ∀ j, baselineMarker j ∈ baseline.plan.eligible
  restart_marker_eligible : ∀ j, restartMarker j ∈ restart.plan.eligible
  baseline_marker_budget : ∀ j,
    markerBudgetLower j ≤ baseline.plan.budget (baselineMarker j) ∧
      baseline.plan.budget (baselineMarker j) ≤ markerBudgetUpper j
  restart_marker_budget : ∀ j,
    markerBudgetLower j ≤ restart.plan.budget (restartMarker j) ∧
      restart.plan.budget (restartMarker j) ≤ markerBudgetUpper j
  baseline_marker_error : ∀ j,
    baselineMarkerLower j ≤ baseline.error (baselineMarker j) ∧
      baseline.error (baselineMarker j) ≤ baselineMarkerUpper j
  restart_marker_error : ∀ j,
    restartMarkerLower j ≤ restart.error (restartMarker j) ∧
      restart.error (restartMarker j) ≤ restartMarkerUpper j
  baseline_prefix : ∀ j i, i ∈ baseline.plan.eligible →
    baseline.plan.budget i ≤ deadline j → baselinePrefixLower j ≤ baseline.error i
  restart_prefix : ∀ j i, i ∈ restart.plan.eligible →
    restart.plan.budget i ≤ deadline j → restartPrefixLower j ≤ restart.error i
  restart_early : ∀ i, i ∈ restart.plan.eligible →
    restart.plan.budget i ≤ 50 → 5 ≤ restart.error i

variable {kw kr : ℕ}

theorem baseline_best_bounds (a : CurveAssignment kw kr) (j : Query) :
    ∃ v, best a.baseline (deadline j) = some v ∧
      baselinePrefixLower j ≤ v ∧ v ≤ baselineMarkerUpper (retainedMarker j) := by
  apply best_bounds_of_enclosure a.baseline (deadline j)
    (baselinePrefixLower j) (baselineMarkerUpper (retainedMarker j))
    (a.baselineMarker (retainedMarker j)) (a.baseline_marker_eligible _)
  · exact (a.baseline_marker_budget _).2.trans (by
      fin_cases j <;> decide +kernel)
  · exact (a.baseline_marker_error _).2
  · exact a.baseline_prefix j

theorem restart_best_bounds (a : CurveAssignment kw kr) (j : Query) :
    ∃ v, best a.restart (deadline j) = some v ∧
      restartPrefixLower j ≤ v ∧ v ≤ restartMarkerUpper (retainedMarker j) := by
  apply best_bounds_of_enclosure a.restart (deadline j)
    (restartPrefixLower j) (restartMarkerUpper (retainedMarker j))
    (a.restartMarker (retainedMarker j)) (a.restart_marker_eligible _)
  · exact (a.restart_marker_budget _).2.trans (by
      fin_cases j <;> decide +kernel)
  · exact (a.restart_marker_error _).2
  · exact a.restart_prefix j

def bestDifferenceLower : Query → ℚ := ![-27 / 10, -5 / 2, -21 / 10, -21 / 10]
def bestDifferenceUpper : Query → ℚ := ![-13 / 10, -3 / 2, -7 / 5, -1]

theorem anytime_comparison (a : CurveAssignment kw kr) (j : Query) :
    ∃ w r, best a.baseline (deadline j) = some w ∧
      best a.restart (deadline j) = some r ∧
      bestDifferenceLower j ≤ r - w ∧ r - w ≤ bestDifferenceUpper j ∧ r < w := by
  obtain ⟨w, hw, wl, wu⟩ := baseline_best_bounds a j
  obtain ⟨r, hr, rl, ru⟩ := restart_best_bounds a j
  have lo : bestDifferenceLower j =
      restartPrefixLower j - baselineMarkerUpper (retainedMarker j) := by
    fin_cases j <;> decide +kernel
  have hi : bestDifferenceUpper j =
      restartMarkerUpper (retainedMarker j) - baselinePrefixLower j := by
    fin_cases j <;> decide +kernel
  have neg : bestDifferenceUpper j < 0 := by fin_cases j <;> decide +kernel
  have upper : r - w ≤ bestDifferenceUpper j := by rw [hi]; linarith
  refine ⟨w, r, hw, hr, ?_, upper, ?_⟩
  · rw [lo]
    linarith
  · linarith

/-- The actual assigned first restart ordinate, not an interval midpoint. -/
def target (a : CurveAssignment kw kr) : ℚ := a.restart.error (a.restartMarker 0)

theorem target_bounds (a : CurveAssignment kw kr) :
    79 / 20 ≤ target a ∧ target a ≤ 41 / 10 := a.restart_marker_error 0

theorem baseline_first_bounds (a : CurveAssignment kw kr) :
    ∃ i, first a.baseline (target a) = some i ∧
      1050 < a.baseline.plan.budget i ∧ a.baseline.plan.budget i ≤ 1510 := by
  have tq := target_bounds a
  have he := (terminal_bounds a.terminal .adamw).2
  change a.terminal.error .adamw ≤ (18 / 5 : ℚ) at he
  have qualifies : a.baseline.error a.baselineAt1500 ≤ target a := by
    rw [a.baseline_terminal_error]
    linarith [tq.1]
  obtain ⟨i, hi⟩ := first_exists_of_sample a.baseline (target a)
    a.baselineAt1500 a.baseline_terminal_eligible qualifies
  have hc := (TerminalReports.firstAtMost_eq_some_iff _ _ _ _).mp hi
  refine ⟨i, hi, ?_, ?_⟩
  · by_contra hn
    have hp := a.baseline_prefix 3 i hc.1 (not_lt.mp hn)
    change (21 / 5 : ℚ) ≤ a.baseline.error i at hp
    linarith [hc.2.1, tq.2]
  · have hb := a.baseline.plan.budget_monotone
      (hc.2.2 a.baselineAt1500 a.baseline_terminal_eligible qualifies)
    rw [a.baseline_terminal_budget] at hb
    exact hb.trans a.terminal.budget_admitted.2

theorem restart_first_bounds (a : CurveAssignment kw kr) :
    ∃ i, first a.restart (target a) = some i ∧
      50 < a.restart.plan.budget i ∧ a.restart.plan.budget i ≤ 110 := by
  obtain ⟨i, hi⟩ := first_exists_of_sample a.restart (target a)
    (a.restartMarker 0) (a.restart_marker_eligible 0) le_rfl
  have hc := (TerminalReports.firstAtMost_eq_some_iff _ _ _ _).mp hi
  refine ⟨i, hi, ?_, ?_⟩
  · by_contra hn
    have hp := a.restart_early i hc.1 (not_lt.mp hn)
    have tq := (target_bounds a).2
    linarith [hc.2.1]
  · exact (a.restart.plan.budget_monotone
      (hc.2.2 (a.restartMarker 0) (a.restart_marker_eligible 0) le_rfl)).trans
        (a.restart_marker_budget 0).2

/-- First attainment over all declared eligible finite samples. This is not
the four-marker query of ReportedAnytimeMarkers (which is ImageNet). -/
def firstBudgetRatio (a : CurveAssignment kw kr) : Option ℚ := do
  let w ← first a.baseline (target a)
  let r ← first a.restart (target a)
  if 0 < a.restart.plan.budget r then
    some (a.baseline.plan.budget w / a.restart.plan.budget r)
  else none

theorem firstBudgetRatio_bounds (a : CurveAssignment kw kr) :
    ∃ q, firstBudgetRatio a = some q ∧ 105 / 11 < q ∧ q < 151 / 5 := by
  obtain ⟨w, hw, wl, wu⟩ := baseline_first_bounds a
  obtain ⟨r, hr, rl, ru⟩ := restart_first_bounds a
  have rp : 0 < a.restart.plan.budget r := by linarith
  refine ⟨a.baseline.plan.budget w / a.restart.plan.budget r, ?_, ?_, ?_⟩
  · simp [firstBudgetRatio, hw, hr, rp]
  · apply (lt_div_iff₀ rp).mpr
    linarith
  · apply (div_lt_iff₀ rp).mpr
    linarith

/-- Retaining a prefix solution does not require the later instantaneous
error to decrease. The third indicated solution is still available at 1050. -/
theorem third_restart_retained (a : CurveAssignment kw kr) :
    a.restartMarker 2 ∈ available a.restart 1050 := by
  apply Finset.mem_filter.mpr
  refine ⟨a.restart_marker_eligible 2, ?_⟩
  have hb := (a.restart_marker_budget 2).2
  change a.restart.plan.budget (a.restartMarker 2) ≤ 710 at hb
  linarith

/-- No restart observation at 1800 is licensed by this figure's domain. -/
theorem no_restart_at1800 (a : CurveAssignment kw kr) :
    ¬ ∃ i ∈ a.restart.plan.eligible, a.restart.plan.budget i = 1800 := by
  rintro ⟨i, hi, hb⟩
  have hh := a.restart_horizon i hi
  rw [hb] at hh
  have hu := a.terminal.budget_admitted.2
  linarith

end AdamW.ReportedCifarAnytime
