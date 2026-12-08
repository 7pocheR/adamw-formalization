import AdamW.ReportedCifarGeometry
import AdamW.ReportedCifarAnytimeChecks

/-!
Concrete shared-calibration examples and separation from the interval-only
result. These are rational consistency examples, not historical measurements.
-/

namespace AdamW.ReportedCifarGeometry

open Execution ReportedCifarAnytime

inductive ExampleCase where
  | interior | lower | upper

def exampleRow : ExampleCase → Series → ℚ
  | .interior, .adam => 425
  | .lower, .adam => 428
  | .upper, .adam => 423
  | .interior, .adamwr => 480
  | .lower, .adamwr => 477
  | .upper, .adamwr => 484
  | .interior, .sgdwr => 510
  | .lower, .sgdwr => 514
  | .upper, .sgdwr => 507
  | _, .adamw => 456
  | _, .sgdw => 475

/-- One common abscissa 675, using horizontal axis endpoints 68 and 796.
The error conversion uses top row 11 at 8% and bottom row 605 at 2%:
`2 + (605 - row) / 99 = 803 / 99 - row / 99`.
All these axis coordinates lie inside the recorded axis boxes. -/
def exampleAt1500 (c : ExampleCase) : At1500 where
  budget := 136575 / 91
  budget_admitted := by norm_num
  error := fun s => 803 / 99 - (1 / 99) * exampleRow c s
  admitted := by
    intro s
    cases c <;> cases s <;>
      norm_num [terminalReading, Reading.Admits, Reading.lower, Reading.upper,
        terminalLower, terminalUpper, exampleRow]

def exampleGeometry (c : ExampleCase) : Geometry (exampleAt1500 c) where
  centre := fun s => (675, exampleRow c s)
  column := 675
  column_bounds := by norm_num
  common_abscissa := by intro s; rfl
  budgetIntercept := -15300 / 91
  budgetScale := 225 / 91
  budgetScale_pos := by norm_num
  budget_eq := by norm_num [exampleAt1500]
  intercept := 803 / 99
  scale := 1 / 99
  scale_pos := by norm_num
  error_eq := by intro s; rfl
  adam_rows := by cases c <;> norm_num [exampleRow]
  adamwr_rows := by cases c <;> norm_num [exampleRow]
  sgdwr_rows := by cases c <;> norm_num [exampleRow]

theorem geometry_consistent : Nonempty (Geometry (exampleAt1500 .interior)) :=
  ⟨exampleGeometry .interior⟩

theorem interior_fraction : gapReduction (exampleAt1500 .interior) = 11 / 17 := by
  norm_num [gapReduction, exampleAt1500, exampleRow]

theorem lower_bound_attained : gapReduction (exampleAt1500 .lower) = 49 / 86 := by
  norm_num [gapReduction, exampleAt1500, exampleRow]

theorem upper_bound_attained : gapReduction (exampleAt1500 .upper) = 61 / 84 := by
  norm_num [gapReduction, exampleAt1500, exampleRow]

theorem bounds_attained_with_geometry :
    (∃ a : At1500, Nonempty (Geometry a) ∧ gapReduction a = 49 / 86) ∧
      (∃ a : At1500, Nonempty (Geometry a) ∧ gapReduction a = 61 / 84) :=
  ⟨⟨exampleAt1500 .lower, ⟨exampleGeometry .lower⟩, lower_bound_attained⟩,
    ⟨exampleAt1500 .upper, ⟨exampleGeometry .upper⟩, upper_bound_attained⟩⟩

/-- The original interval-only examples remain valid but cannot be extended
to the additional common-calibration and row-box premises. -/
theorem original_examples_lack_geometry :
    ¬ Nonempty (Geometry lowerGapWitness) ∧
      ¬ Nonempty (Geometry upperGapWitness) := by
  constructor
  · rintro ⟨g⟩
    have h := gapReduction_more_than_half g
    have hold := half_gap_undetermined.2.2.1
    linarith
  · rintro ⟨g⟩
    have h := (gapReduction_bounds g).2.2
    have hold := half_gap_undetermined.2.1
    linarith

theorem intervals_do_not_supply_geometry :
    ¬ ∀ a : At1500, Nonempty (Geometry a) := by
  intro h
  exact original_examples_lack_geometry.1 (h lowerGapWitness)

/-- Reuse, without alteration, of the original non-entailment result. -/
example :
    gapReduction lowerGapWitness = 8 / 17 ∧
      gapReduction upperGapWitness = 14 / 17 ∧
      gapReduction lowerGapWitness < 1 / 2 ∧
      1 / 2 < gapReduction upperGapWitness :=
  half_gap_undetermined

example (c : ExampleCase) :
    (∀ s, (exampleGeometry c).budgetIntercept +
      (exampleGeometry c).budgetScale * ((exampleGeometry c).centre s).1 =
        (exampleAt1500 c).budget) ∧
      0 < (exampleAt1500 c).error .adam - (exampleAt1500 c).error .sgdwr ∧
      49 / 86 ≤ gapReduction (exampleAt1500 c) ∧
      gapReduction (exampleAt1500 c) ≤ 61 / 84 :=
  same_budget_gapReduction (exampleGeometry c)

#check same_budget
#check denominator_pos
#check calibration_cancels
#check endpoint_linear_bounds
#check same_budget_gapReduction
#check gapReduction_more_than_half
#check ReportedCifarAnytime.half_gap_undetermined
#print axioms same_budget
#print axioms denominator_pos
#print axioms calibration_cancels
#print axioms endpoint_linear_bounds
#print axioms same_budget_gapReduction
#print axioms gapReduction_more_than_half
#print axioms geometry_consistent
#print axioms bounds_attained_with_geometry
#print axioms original_examples_lack_geometry
#print axioms intervals_do_not_supply_geometry

end AdamW.ReportedCifarGeometry
