import AdamW.ReportedCifarAnytime
import AdamW.ReportedAnytimeMarkersChecks

/-! Finite consistency and limitation examples. None is a historical record. -/

namespace AdamW.ReportedCifarAnytime

open Execution ExperimentComparisons

variable {kw kr : ℕ}

def terminalWitnessError : Series → ℚ
  | .adam => 19 / 5
  | .adamw => 7 / 2
  | .sgdw => 33 / 10
  | .adamwr => 13 / 4
  | .sgdwr => 3

def terminalWitness : At1500 where
  budget := 1500
  budget_admitted := by norm_num
  error := terminalWitnessError
  admitted := by
    intro s
    cases s <;>
      norm_num [terminalReading, Reading.Admits, Reading.lower, Reading.upper,
        terminalLower, terminalUpper, terminalWitnessError]

def witnessBaselineBudget : Fin 7 → ℚ := ![50, 100, 300, 700, 1051, 1200, 1500]
def witnessRestartBudget : Fin 7 → ℚ := ![0, 50, 110, 200, 300, 700, 1500]

/-- The sole changed ordinate is unmeasured by the retained point readings. -/
def witnessBaselineError (early : Bool) : Fin 7 → ℚ :=
  ![6, 6, 53 / 10, 24 / 5, if early then 4 else 43 / 10, 4, 7 / 2]

def witnessRestartError : Fin 7 → ℚ := ![9, 6, 4, 6, 17 / 5, 31 / 10, 13 / 4]

def witnessBaseline (early : Bool) : DisplayedCurve 7 where
  plan := {
    budget := witnessBaselineBudget
    budget_nonneg := by decide +kernel
    budget_monotone := by decide +kernel
    eligible := Finset.univ }
  error := witnessBaselineError early
  error_range := by cases early <;> decide +kernel

def witnessRestart : DisplayedCurve 7 where
  plan := {
    budget := witnessRestartBudget
    budget_nonneg := by decide +kernel
    budget_monotone := by decide +kernel
    eligible := Finset.univ }
  error := witnessRestartError
  error_range := by decide +kernel

def witness (early : Bool) : CurveAssignment 7 7 where
  terminal := terminalWitness
  baseline := witnessBaseline early
  restart := witnessRestart
  baseline_horizon := by cases early <;> decide +kernel
  restart_horizon := by decide +kernel
  baselineAt1500 := 6
  restartAt1500 := 6
  baseline_terminal_eligible := by cases early <;> decide +kernel
  restart_terminal_eligible := by decide +kernel
  baseline_terminal_budget := rfl
  restart_terminal_budget := rfl
  baseline_terminal_error := rfl
  restart_terminal_error := rfl
  baselineMarker := ![1, 2, 3]
  restartMarker := ![2, 4, 5]
  baseline_marker_eligible := by cases early <;> decide +kernel
  restart_marker_eligible := by decide +kernel
  baseline_marker_budget := by cases early <;> decide +kernel
  restart_marker_budget := by decide +kernel
  baseline_marker_error := by cases early <;> decide +kernel
  restart_marker_error := by decide +kernel
  baseline_prefix := by cases early <;> decide +kernel
  restart_prefix := by decide +kernel
  restart_early := by decide +kernel

theorem assignment_consistent : Nonempty (CurveAssignment 7 7) := ⟨witness false⟩

theorem witness_first_baseline_early :
    first (witness true).baseline (target (witness true)) = some 4 := by
  apply (TerminalReports.firstAtMost_eq_some_iff _ _ _ _).mpr
  decide +kernel

theorem witness_first_baseline_late :
    first (witness false).baseline (target (witness false)) = some 5 := by
  apply (TerminalReports.firstAtMost_eq_some_iff _ _ _ _).mpr
  decide +kernel

theorem witness_first_restart (early : Bool) :
    first (witness early).restart (target (witness early)) = some 2 := by
  apply (TerminalReports.firstAtMost_eq_some_iff _ _ _ _).mpr
  cases early <;> decide +kernel

theorem ratio_early : firstBudgetRatio (witness true) = some (1051 / 110) := by
  simp only [firstBudgetRatio, witness_first_baseline_early, witness_first_restart]
  change (if 0 < (110 : ℚ) then some ((1051 : ℚ) / 110) else none) = some (1051 / 110)
  norm_num

theorem ratio_late : firstBudgetRatio (witness false) = some (120 / 11) := by
  simp only [firstBudgetRatio, witness_first_baseline_late, witness_first_restart]
  change (if 0 < (110 : ℚ) then some ((1200 : ℚ) / 110) else none) = some (120 / 11)
  norm_num

/-- All retained point readings, plans and terminal values are unchanged.
Only an additional eligible baseline ordinate differs. Both examples satisfy
the complete stated region enclosures, not merely the marked-point bounds. -/
theorem witnesses_preserve_readings :
    (witness true).terminal = (witness false).terminal ∧
    (witness true).baseline.plan = (witness false).baseline.plan ∧
    (witness true).restart = (witness false).restart ∧
    (∀ j : Marker,
      (witness true).baseline.error ((witness true).baselineMarker j) =
        (witness false).baseline.error ((witness false).baselineMarker j)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  decide +kernel

/-- The extracted enclosures alone do not determine whether the ratio is at
least ten. These examples are not asserted compatible with every unencoded
pixel of the original figure. -/
theorem tenfold_undetermined :
    firstBudgetRatio (witness true) = some (1051 / 110) ∧
    firstBudgetRatio (witness false) = some (120 / 11) ∧
    (1051 / 110 : ℚ) < 10 ∧ (10 : ℚ) < 120 / 11 :=
  ⟨ratio_early, ratio_late, by norm_num, by norm_num⟩

/-- A later instantaneous error can rise while an earlier solution remains
eligible and supplies the best available value. -/
example : witnessRestart.error 2 < witnessRestart.error 3 ∧
    best witnessRestart 310 = some (17 / 5) := by
  constructor
  · decide +kernel
  · apply (minimumValue_eq_some_iff _ _ _).mpr
    refine ⟨4, ?_, rfl⟩
    unfold IsMinimizer
    decide +kernel

example : best witnessRestart 1050 = some (31 / 10) := by
  apply (minimumValue_eq_some_iff _ _ _).mpr
  refine ⟨5, ?_, rfl⟩
  unfold IsMinimizer
  decide +kernel

example : best witnessRestart (-1) = none := by
  apply (best_none_iff _ _).mpr
  decide +kernel

example : first witnessRestart 0 = none := by
  apply (first_none_iff _ _).mpr
  decide +kernel

example (a : CurveAssignment kw kr) :
    ¬ ∃ i ∈ a.restart.plan.eligible, a.restart.plan.budget i = 1800 :=
  no_restart_at1800 a

/-- Opposite sides of one half are admitted by the terminal intervals. -/
def lowerGapWitness : At1500 where
  budget := 1500
  budget_admitted := by norm_num
  error := fun s => match s with
    | .adam => 15 / 4
    | .adamwr => 67 / 20
    | .sgdwr => 29 / 10
    | _ => terminalWitnessError s
  admitted := by
    intro s
    cases s <;>
      norm_num [terminalReading, Reading.Admits, Reading.lower, Reading.upper,
        terminalLower, terminalUpper, terminalWitnessError]

def upperGapWitness : At1500 where
  budget := 1500
  budget_admitted := by norm_num
  error := fun s => match s with
    | .adam => 39 / 10
    | .adamwr => 16 / 5
    | .sgdwr => 61 / 20
    | _ => terminalWitnessError s
  admitted := by
    intro s
    cases s <;>
      norm_num [terminalReading, Reading.Admits, Reading.lower, Reading.upper,
        terminalLower, terminalUpper, terminalWitnessError]

theorem half_gap_undetermined :
    gapReduction lowerGapWitness = 8 / 17 ∧
    gapReduction upperGapWitness = 14 / 17 ∧
    gapReduction lowerGapWitness < 1 / 2 ∧ 1 / 2 < gapReduction upperGapWitness := by
  norm_num [gapReduction, lowerGapWitness, upperGapWitness]

/-- Preserve the separate ImageNet marker query and its extension limitation. -/
example (a : AdamW.ReportedAnytimeMarkers.Assignment) :
    ∃ q, AdamW.ReportedAnytimeMarkers.crossingRatio a = some q ∧
      69 / 11 ≤ q ∧ q ≤ 71 / 9 :=
  AdamW.ReportedAnytimeMarkers.crossingRatio_result a

#check AdamW.ReportedAnytimeMarkers.extension_changes_first_budget
#check adamwr_minus_sgdwr_at1500
#check restart1500_minus_adamw1800
#check gapReduction_bounds
#check anytime_comparison
#check baseline_first_bounds
#check restart_first_bounds
#check firstBudgetRatio_bounds
#print axioms adamwr_minus_sgdwr_at1500
#print axioms restart1500_minus_adamw1800
#print axioms gapReduction_bounds
#print axioms anytime_comparison
#print axioms firstBudgetRatio_bounds
#print axioms assignment_consistent
#print axioms witnesses_preserve_readings
#print axioms tenfold_undetermined
#print axioms half_gap_undetermined

end AdamW.ReportedCifarAnytime
