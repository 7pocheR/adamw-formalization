import AdamW.ReportedAnytimeMarkers

/-! Exact witnesses and a finite extension example. No example is historical data. -/

namespace AdamW.ReportedAnytimeMarkers

open Execution ExperimentComparisons

def witnessBudget : Series → Index → ℚ := fun _ => ![10, 30, 70, 150]

def witnessError : Series → Index → ℚ
  | .adamw => ![573 / 20, 101 / 4, 43 / 2, 159 / 10]
  | .adamwr => ![221 / 10, 18, 81 / 5, 31 / 2]

/-- One point in the domain; shared budgets here are not imposed on assignments. -/
def witness : Assignment where
  budget := witnessBudget
  error := witnessError
  budget_admitted := by
    intro s i
    fin_cases i <;>
      norm_num [budgetReading, Reading.Admits, Reading.lower, Reading.upper,
        budgetLower, budgetUpper, witnessBudget]
  error_admitted := by
    intro s i
    cases s <;> fin_cases i <;>
      norm_num [errorReading, Reading.Admits, Reading.lower, Reading.upper,
        errorLower, errorUpper, witnessError]

theorem assignment_consistent : Nonempty Assignment := ⟨witness⟩

/-- An unequal-budget witness rules out an implicit cross-series equality constraint. -/
def independentWitness : Assignment where
  budget := fun s i => match s with
    | .adamw => budgetLower i
    | .adamwr => budgetUpper i
  error := witnessError
  budget_admitted := by
    intro s i
    cases s <;> fin_cases i <;>
      norm_num [budgetReading, Reading.Admits, Reading.lower, Reading.upper,
        budgetLower, budgetUpper]
  error_admitted := witness.error_admitted

example : independentWitness.budget .adamw 0 ≠ independentWitness.budget .adamwr 0 := by
  norm_num [independentWitness, budgetLower, budgetUpper]

example : crossingRatio witness = some 7 := by
  rw [crossingRatio_value]
  change some ((70 : ℚ) / 10) = some 7
  norm_num

example : crossingRatio independentWitness = some (69 / 11) := by
  rw [crossingRatio_value]
  rfl

example (a : Assignment) : first a .adamwr (a.error .adamwr 0) = some 0 :=
  first_adamwr a

example (a : Assignment) (s : Series) : first a s 0 = none := by
  apply (first_none_iff a s 0).mpr
  intro i _
  have h := (error_bounds a s i).1
  have positive : 0 < errorLower s i := by
    cases s <;> fin_cases i <;> norm_num [errorLower]
  exact lt_of_lt_of_le positive h

example (a : Assignment) (s : Series) :
    TerminalReports.firstAtMost (∅ : Finset Index) (a.error s) (target a) = none := by
  apply (TerminalReports.firstAtMost_eq_none_iff _ _ _).mpr
  simp

example (a : Assignment) (s : Series) : best a s 0 = none := by
  apply (best_none_iff a s 0).mpr
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  exact (not_le.mpr (budget_pos a s i)) (Finset.mem_filter.mp hi).2

example : errorUnit = .percent ∧ budgetUnit = .epochs := ⟨rfl, rfl⟩

example : ∀ s t : Series, ∀ i j : Index,
    itemId s i = itemId t j → s = t ∧ i = j := by decide +kernel

example (a : Assignment) :
    bestDifference a 11 = some (a.error .adamwr 0 - a.error .adamw 0) ∧
    -71 / 10 ≤ a.error .adamwr 0 - a.error .adamw 0 ∧
    a.error .adamwr 0 - a.error .adamw 0 ≤ -6 := deadline_result a 0

example (a : Assignment) :
    bestDifference a 31 = some (a.error .adamwr 1 - a.error .adamw 1) ∧
    -8 ≤ a.error .adamwr 1 - a.error .adamw 1 ∧
    a.error .adamwr 1 - a.error .adamw 1 ≤ -33 / 5 := deadline_result a 1

example (a : Assignment) :
    bestDifference a 71 = some (a.error .adamwr 2 - a.error .adamw 2) ∧
    -59 / 10 ≤ a.error .adamwr 2 - a.error .adamw 2 ∧
    a.error .adamwr 2 - a.error .adamw 2 ≤ -24 / 5 := deadline_result a 2

example (a : Assignment) :
    bestDifference a 151 = some (a.error .adamwr 3 - a.error .adamw 3) ∧
    -3 / 5 ≤ a.error .adamwr 3 - a.error .adamw 3 ∧
    a.error .adamwr 3 - a.error .adamw 3 ≤ -1 / 5 := deadline_result a 3

/-- A synthetic additional eligible baseline evaluation, earlier than all markers.
No compatibility with the other pixels or lines in the complete figure is asserted. -/
def extendedBudget : Fin 5 → ℚ := ![5, 10, 30, 70, 150]
def extendedError : Fin 5 → ℚ := ![20, 573 / 20, 101 / 4, 43 / 2, 159 / 10]

def extendedPlan : CheckpointPlan .epochs 5 where
  budget := extendedBudget
  budget_nonneg := by decide +kernel
  budget_monotone := by decide +kernel
  eligible := Finset.univ

theorem extension_preserves_baseline (i : Index) :
    extendedBudget i.succ = witness.budget .adamw i ∧
    extendedError i.succ = witness.error .adamw i := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

/-- The candidate series is unchanged, so together with the baseline embedding
all eight assigned budget/error pairs are preserved. -/
def retainedBudget (s : Series) (i : Index) : ℚ := match s with
  | .adamw => extendedBudget i.succ
  | .adamwr => witness.budget .adamwr i

def retainedError (s : Series) (i : Index) : ℚ := match s with
  | .adamw => extendedError i.succ
  | .adamwr => witness.error .adamwr i

theorem extension_preserves_all_eight (s : Series) (i : Index) :
    retainedBudget s i = witness.budget s i ∧ retainedError s i = witness.error s i := by
  cases s with
  | adamw => exact extension_preserves_baseline i
  | adamwr => exact ⟨rfl, rfl⟩

theorem extension_first :
    TerminalReports.firstAtMost extendedPlan.eligible extendedError (target witness) = some 0 := by
  apply (TerminalReports.firstAtMost_eq_some_iff _ _ _ _).mpr
  refine ⟨by simp [extendedPlan], ?_, fun j _ _ => Fin.zero_le j⟩
  norm_num [extendedError, target, witness, witnessError]

/-- The two finite possible evaluation histories have first-attainment budgets
70 and 5 despite agreeing on all retained readings. This is not a historical run. -/
theorem extension_changes_first_budget :
    first witness .adamw (target witness) = some 2 ∧
    TerminalReports.firstAtMost extendedPlan.eligible extendedError (target witness) = some 0 ∧
    witness.budget .adamw 2 = 70 ∧ extendedBudget 0 = 5 ∧
    extendedBudget 0 < witness.budget .adamw 2 := by
  refine ⟨first_adamw witness, extension_first, rfl, rfl, ?_⟩
  change (5 : ℚ) < 70
  norm_num

#check first_adamw
#check first_adamwr
#check crossingRatio_result
#check deadline_result
#check assignment_consistent
#check extension_preserves_all_eight
#check extension_changes_first_budget
#print axioms first_adamw
#print axioms first_adamwr
#print axioms crossingRatio_bounds
#print axioms deadline_result
#print axioms assignment_consistent
#print axioms extension_changes_first_budget

end AdamW.ReportedAnytimeMarkers
