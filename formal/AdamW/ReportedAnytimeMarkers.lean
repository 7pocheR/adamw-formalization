import AdamW.ExecutionReported
import AdamW.TerminalReports

/-!
Conditional finite comparisons of the four indicated markers on each series of
Figure 4, right panel, arXiv:1711.05101v3. Errors are percentages, not fractions.
Assignments describe displayed ordinates, not authenticated historical runs.
See `adamw/docs/reported-anytime-markers.md` for the primitive reading assumptions.
-/

namespace AdamW.ReportedAnytimeMarkers

open Execution ExperimentComparisons

inductive Series where
  | adamw
  | adamwr
  deriving DecidableEq, Repr

instance : Fintype Series where
  elems := {.adamw, .adamwr}
  complete := by intro s; cases s <;> simp

abbrev Index := Fin 4

def eligible : Finset Index := Finset.univ

def itemId : Series → Index → String
  | .adamw => !["F4-R-ADAMW-0", "F4-R-ADAMW-1", "F4-R-ADAMW-2", "F4-R-ADAMW-3"]
  | .adamwr => !["F4-R-ADAMWR-0", "F4-R-ADAMWR-1", "F4-R-ADAMWR-2", "F4-R-ADAMWR-3"]

def source (s : Series) (i : Index) : PaperLocation where
  paper := "arXiv:1711.05101v3"
  file := "restartImageNet_zoom.pdf"
  sha256 := "4206e2f3fd94633e4a86290d83f0cf72b09725d7437528bc913a269e0c4b07f5"
  item := "Figure 4, right panel, ImageNet32x32, Top-5 error: " ++ itemId s i

def errorUnit : ReportedUnit := .percent
def budgetUnit : BudgetUnit := .epochs

def budgetLower : Index → ℚ := ![9, 29, 69, 149]
def budgetUpper : Index → ℚ := ![11, 31, 71, 151]

def errorLower : Series → Index → ℚ
  | .adamw => ![283 / 10, 249 / 10, 106 / 5, 79 / 5]
  | .adamwr => ![219 / 10, 88 / 5, 159 / 10, 77 / 5]

def errorUpper : Series → Index → ℚ
  | .adamw => ![29, 128 / 5, 109 / 5, 16]
  | .adamwr => ![223 / 10, 183 / 10, 82 / 5, 78 / 5]

def budgetReading (i : Index) : Reading :=
  .figure (budgetLower i) (budgetUpper i)
    (by fin_cases i <;> norm_num [budgetLower, budgetUpper])
    "Manual marker-center and axis boxes; independent epoch coordinate for each series/item."

def errorReading (s : Series) (i : Index) : Reading :=
  .figure (errorLower s i) (errorUpper s i)
    (by cases s <;> fin_cases i <;> norm_num [errorLower, errorUpper])
    "Displayed Top-5 error ordinate in percent; main-axis boxes for 0..2, inset for 3."

/-- Only interval membership is assumed. In particular, budgets of different
series are not identified, and no run/seed/configuration meaning is supplied. -/
structure Assignment where
  budget : Series → Index → ℚ
  error : Series → Index → ℚ
  budget_admitted : ∀ s i, (budgetReading i).Admits (budget s i)
  error_admitted : ∀ s i, (errorReading s i).Admits (error s i)

theorem budget_bounds (a : Assignment) (s : Series) (i : Index) :
    budgetLower i ≤ a.budget s i ∧ a.budget s i ≤ budgetUpper i :=
  a.budget_admitted s i

theorem error_bounds (a : Assignment) (s : Series) (i : Index) :
    errorLower s i ≤ a.error s i ∧ a.error s i ≤ errorUpper s i :=
  a.error_admitted s i

theorem budget_pos (a : Assignment) (s : Series) (i : Index) : 0 < a.budget s i := by
  have lower : 0 < budgetLower i := by fin_cases i <;> norm_num [budgetLower]
  exact lt_of_lt_of_le lower (budget_bounds a s i).1

theorem budget_strictMono (a : Assignment) (s : Series) : StrictMono (a.budget s) := by
  intro i j hij
  have separated : ∀ i j : Index, i < j → budgetUpper i < budgetLower j := by
    decide +kernel
  exact lt_of_le_of_lt (budget_bounds a s i).2
    (lt_of_lt_of_le (separated i j hij) (budget_bounds a s j).1)

theorem error_strictAnti (a : Assignment) (s : Series) : StrictAnti (a.error s) := by
  intro i j hij
  have separated : ∀ s : Series, ∀ i j : Index,
      i < j → errorUpper s j < errorLower s i := by decide +kernel
  exact lt_of_le_of_lt (error_bounds a s j).2
    (lt_of_lt_of_le (separated s i j hij) (error_bounds a s i).1)

def plan (a : Assignment) (s : Series) : CheckpointPlan .epochs 4 where
  budget := a.budget s
  budget_nonneg := fun i => (budget_pos a s i).le
  budget_monotone := (budget_strictMono a s).monotone
  eligible := eligible

/-- The assigned first AdamWR ordinate, not a separately chosen threshold. -/
def target (a : Assignment) : ℚ := a.error .adamwr 0

def first (a : Assignment) (s : Series) (q : ℚ) : Option Index :=
  TerminalReports.firstAtMost eligible (a.error s) q

theorem first_none_iff (a : Assignment) (s : Series) (q : ℚ) :
    first a s q = none ↔ ∀ i ∈ eligible, q < a.error s i :=
  TerminalReports.firstAtMost_eq_none_iff _ _ _

theorem target_equality (a : Assignment) : a.error .adamwr 0 = target a := rfl

theorem adamw_before_target (a : Assignment) (i : Index) (hi : i < 2) :
    target a < a.error .adamw i := by
  have separated : ∀ i : Index, i < 2 → errorUpper .adamwr 0 < errorLower .adamw i := by
    decide +kernel
  exact lt_of_le_of_lt (error_bounds a .adamwr 0).2
    (lt_of_lt_of_le (separated i hi) (error_bounds a .adamw i).1)

theorem adamw_two_below_target (a : Assignment) : a.error .adamw 2 < target a := by
  have hw := (error_bounds a .adamw 2).2
  have hr := (error_bounds a .adamwr 0).1
  change a.error .adamw 2 ≤ (109 / 5 : ℚ) at hw
  change (219 / 10 : ℚ) ≤ a.error .adamwr 0 at hr
  dsimp [target]
  linarith

theorem first_adamw (a : Assignment) : first a .adamw (target a) = some 2 := by
  apply (TerminalReports.firstAtMost_eq_some_iff _ _ _ _).mpr
  refine ⟨by simp [eligible], (adamw_two_below_target a).le, ?_⟩
  intro j _ hj
  by_contra hn
  exact (not_le.mpr (adamw_before_target a j (lt_of_not_ge hn))) hj

theorem first_adamwr (a : Assignment) : first a .adamwr (target a) = some 0 := by
  apply (TerminalReports.firstAtMost_eq_some_iff _ _ _ _).mpr
  exact ⟨by simp [eligible], le_rfl, fun j _ _ => Fin.zero_le j⟩

/-- An undefined crossing or nonpositive denominator is not replaced by zero. -/
def crossingRatio (a : Assignment) : Option ℚ := do
  let w ← first a .adamw (target a)
  let r ← first a .adamwr (target a)
  if 0 < a.budget .adamwr r then
    some (a.budget .adamw w / a.budget .adamwr r)
  else none

theorem crossingRatio_value (a : Assignment) :
    crossingRatio a = some (a.budget .adamw 2 / a.budget .adamwr 0) := by
  simp [crossingRatio, first_adamw, first_adamwr, budget_pos]

theorem crossingRatio_bounds (a : Assignment) :
    69 / 11 ≤ a.budget .adamw 2 / a.budget .adamwr 0 ∧
    a.budget .adamw 2 / a.budget .adamwr 0 ≤ 71 / 9 := by
  have hw := budget_bounds a .adamw 2
  have hr := budget_bounds a .adamwr 0
  change 69 ≤ a.budget .adamw 2 ∧ a.budget .adamw 2 ≤ 71 at hw
  change 9 ≤ a.budget .adamwr 0 ∧ a.budget .adamwr 0 ≤ 11 at hr
  constructor
  · apply (le_div_iff₀ (budget_pos a .adamwr 0)).mpr
    linarith [hw.1, hr.2]
  · apply (div_le_iff₀ (budget_pos a .adamwr 0)).mpr
    linarith [hw.2, hr.1]

theorem crossingRatio_result (a : Assignment) :
    ∃ q, crossingRatio a = some q ∧ 69 / 11 ≤ q ∧ q ≤ 71 / 9 :=
  ⟨_, crossingRatio_value a, crossingRatio_bounds a⟩

/-- These are comparison queries, not additional reported evaluations. -/
def deadline : Index → ℚ := ![11, 31, 71, 151]

def available (a : Assignment) (s : Series) (t : ℚ) : Finset Index :=
  eligible.filter fun i => a.budget s i ≤ t

def best (a : Assignment) (s : Series) (t : ℚ) : Option ℚ :=
  minimumValue (available a s t) (a.error s)

/-- AdamWR minus AdamW, in percentage points. -/
def bestDifference (a : Assignment) (t : ℚ) : Option ℚ := do
  let w ← best a .adamw t
  let r ← best a .adamwr t
  some (r - w)

theorem available_deadline_iff (a : Assignment) (s : Series) (j i : Index) :
    i ∈ available a s (deadline j) ↔ i ≤ j := by
  simp only [available, Finset.mem_filter, eligible, Finset.mem_univ, true_and]
  constructor
  · intro hi
    by_contra hn
    have separated : ∀ j i : Index, j < i → deadline j < budgetLower i := by
      decide +kernel
    exact (not_le.mpr (lt_of_lt_of_le (separated j i (lt_of_not_ge hn))
      (budget_bounds a s i).1)) hi
  · intro hij
    have upper : ∀ i j : Index, i ≤ j → budgetUpper i ≤ deadline j := by
      decide +kernel
    exact (budget_bounds a s i).2.trans (upper i j hij)

theorem best_deadline (a : Assignment) (s : Series) (j : Index) :
    best a s (deadline j) = some (a.error s j) := by
  apply (minimumValue_eq_some_iff _ _ _).mpr
  refine ⟨j, ⟨(available_deadline_iff a s j j).mpr le_rfl, ?_⟩, rfl⟩
  intro i hi
  exact (error_strictAnti a s).antitone ((available_deadline_iff a s j i).mp hi)

theorem best_none_iff (a : Assignment) (s : Series) (t : ℚ) :
    best a s t = none ↔ available a s t = ∅ :=
  minimumValue_eq_none_iff _ _

theorem bestDifference_deadline (a : Assignment) (j : Index) :
    bestDifference a (deadline j) = some (a.error .adamwr j - a.error .adamw j) := by
  simp [bestDifference, best_deadline]

def differenceLower : Index → ℚ := ![-71 / 10, -8, -59 / 10, -3 / 5]
def differenceUpper : Index → ℚ := ![-6, -33 / 5, -24 / 5, -1 / 5]

theorem difference_bounds (a : Assignment) (j : Index) :
    differenceLower j ≤ a.error .adamwr j - a.error .adamw j ∧
    a.error .adamwr j - a.error .adamw j ≤ differenceUpper j := by
  have hw := error_bounds a .adamw j
  have hr := error_bounds a .adamwr j
  have lo : differenceLower j = errorLower .adamwr j - errorUpper .adamw j := by
    fin_cases j <;> norm_num [differenceLower, errorLower, errorUpper]
  have hi : differenceUpper j = errorUpper .adamwr j - errorLower .adamw j := by
    fin_cases j <;> norm_num [differenceUpper, errorLower, errorUpper]
  rw [lo, hi]
  constructor <;> linarith [hw.1, hw.2, hr.1, hr.2]

theorem deadline_result (a : Assignment) (j : Index) :
    bestDifference a (deadline j) = some (a.error .adamwr j - a.error .adamw j) ∧
    differenceLower j ≤ a.error .adamwr j - a.error .adamw j ∧
    a.error .adamwr j - a.error .adamw j ≤ differenceUpper j :=
  ⟨bestDifference_deadline a j, difference_bounds a j⟩

theorem deadline_strict_improvement (a : Assignment) (j : Index) :
    a.error .adamwr j - a.error .adamw j < 0 := by
  have upper : differenceUpper j < 0 := by
    fin_cases j <;> norm_num [differenceUpper]
  exact lt_of_le_of_lt (difference_bounds a j).2 upper

end AdamW.ReportedAnytimeMarkers
