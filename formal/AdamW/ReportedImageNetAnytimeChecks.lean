import AdamW.ReportedImageNetAnytime

/-!
Mathematical consistency assignments and boundary checks for the conditional
Figure 4 result. These values are not reconstructed historical measurements,
replication outputs, or complete renderer witnesses.
-/

namespace AdamW.ReportedImageNetAnytime.Checks

open ExperimentComparisons TerminalReports

/-- Extend the 65 supplied witness rows by unrestricted, valid percentage rows. -/
def baselineWitnessRow (i : Epoch) : ℚ :=
  if hi : i.val < 65 then Data.baselineWitnessRow ⟨i.val, hi⟩ else 0

/-- The optional earlier attainment changes an unread candidate observation.
The two geometrically constrained candidate markers retain identical values. -/
def candidateWitnessRow (earlier : Bool) (i : Epoch) : ℚ :=
  if i = 9 ∨ (earlier = true ∧ i = 0) then Data.witnessTargetRow
  else if i = 29 then 517 else 0

def witness (earlier : Bool) : Display where
  calibration := ⟨84, 811, 11, 606⟩
  baseline i := 15 + 20 * (606 - baselineWitnessRow i) / 595
  candidate i := 15 + 20 * (606 - candidateWitnessRow earlier i) / 595
  baselineRow i := baselineWitnessRow i
  candidateRow i := candidateWitnessRow earlier i
  marker := ![9, 29, 69, 149]

theorem baselineWitnessRow_prefix (i : Fin 65) :
    baselineWitnessRow (prefixIndex i) = Data.baselineWitnessRow i := by
  simp [baselineWitnessRow, prefixIndex, i.isLt]

theorem witness_admitted (earlier : Bool) : Admitted (witness earlier) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Calibration.Admitted, witness]
  · intro j
    fin_cases j <;>
      norm_num [witness, Calibration.x, completedEpoch, Data.markerXLower, Data.markerXUpper]
  · intro i
    have hr := Data.witness_rows i
    constructor
    · change (baselineWitnessRow (prefixIndex i) : ℝ) ≤ (Data.baselineUpper i : ℝ)
      rw [baselineWitnessRow_prefix]
      exact_mod_cast hr.1
    · cases hl : Data.baselineLower i with
      | none =>
          have hi := (Data.lower_none_iff_clipped i).mp hl
          have hz := Data.witness_clipped_rows i hi
          change (baselineWitnessRow (prefixIndex i) : ℝ) ≤ 11
          rw [baselineWitnessRow_prefix, hz]
          norm_num
      | some lo =>
          have hlo : lo ≤ Data.baselineWitnessRow i := by simpa [hl] using hr.2
          change (lo : ℝ) ≤ (baselineWitnessRow (prefixIndex i) : ℝ)
          rw [baselineWitnessRow_prefix]
          exact_mod_cast hlo
  · norm_num [witness, candidateWitnessRow, Data.witnessTargetRow,
      Data.targetRowLower, Data.targetRowUpper]
  · norm_num [witness, candidateWitnessRow, Data.secondRowLower, Data.secondRowUpper,
      show (29 : Epoch) ≠ 9 from by decide, show (29 : Epoch) ≠ 0 from by decide]
  · intro i
    change ((15 + 20 * (606 - baselineWitnessRow i) / 595 : ℚ) : ℝ) =
      15 + 20 * (606 - (baselineWitnessRow i : ℝ)) / (606 - 11)
    push_cast
    norm_num
  · intro i
    change ((15 + 20 * (606 - candidateWitnessRow earlier i) / 595 : ℚ) : ℝ) =
      15 + 20 * (606 - (candidateWitnessRow earlier i : ℝ)) / (606 - 11)
    push_cast
    norm_num

/-- Every supplied numerical and geometric premise has a simultaneous model. -/
theorem admitted_nonempty : ∃ d : Display, Admitted d :=
  ⟨witness false, witness_admitted false⟩

theorem witness_target (earlier : Bool) : target (witness earlier) = 221 / 10 := by
  norm_num [target, witness, candidateWitnessRow, Data.witnessTargetRow]

/-- The source interval witness has first baseline attainment at epoch 63.
All 150 eligible observations, including the arbitrary later ones, are queried. -/
theorem witness_baseline_first (earlier : Bool) :
    firstAttainment (witness earlier).baseline (target (witness earlier)) = some 62 := by
  cases earlier <;> apply (firstAttainment_some_iff _ _ _).mpr <;> decide +kernel

theorem witness_candidate_first :
    firstAttainment (witness false).candidate (target (witness false)) = some 9 := by
  apply (firstAttainment_some_iff _ _ _).mpr
  decide +kernel

theorem earlier_witness_candidate_first :
    firstAttainment (witness true).candidate (target (witness true)) = some 0 := by
  apply (firstAttainment_some_iff _ _ _).mpr
  decide +kernel

/-- Earlier candidate attainment is compatible with all the same enclosures.
Consequently the designated-marker upper ratio bound is not a universal bound
on the ratio of the two first-attainment budgets. -/
theorem first_to_first_upper_bound_not_entailed :
    ∃ d : Display, Admitted d ∧
      firstBudget d.baseline (target d) = some 63 ∧
      firstBudget d.candidate (target d) = some 1 ∧
      ¬ ((63 : ℚ) / 1 ≤ 13 / 2) := by
  refine ⟨witness true, witness_admitted true, ?_, ?_, ?_⟩
  · simp [firstBudget, witness_baseline_first, budget, completedEpoch]
  · simp [firstBudget, earlier_witness_candidate_first, budget, completedEpoch]
  · norm_num

/-- The witness includes an increasing baseline error between epochs 25 and 26. -/
theorem nonmonotone_witness :
    (witness false).baseline 24 < (witness false).baseline 25 := by
  decide +kernel

/-- Target equality is sufficient; no strict-crossing convention is substituted. -/
theorem equality_attains : firstAttainment (fun _ => 1) 1 = some 0 := by
  apply (firstAttainment_some_iff _ _ _).mpr
  constructor
  · norm_num
  · intro j hj
    exact Fin.zero_le j

theorem absent_crossing : firstAttainment (fun _ => 1) 0 = none := by
  apply (firstAttainment_none_iff _ _).mpr
  intro i
  norm_num

theorem empty_availability : availableError (fun _ => 1) 0 = none := by
  rw [availableError_none_iff]
  norm_num

/-- Noninteger deadlines are covered by the universal result. -/
theorem noninteger_deadline :
    ∃ b c : ℚ,
      availableError (witness false).baseline (123 / 2) = some b ∧
      availableError (witness false).candidate (123 / 2) = some c ∧
      c ≤ target (witness false) ∧ c - b ≤ -(20 / 597) ∧ c < b :=
  all_deadlines_before62 (witness false) (witness_admitted false) (123 / 2)
    (by norm_num) (by norm_num)

#print axioms marker_integer_identification
#print axioms baseline_prefix_exclusion
#print axioms first_attainment_budget_comparison
#print axioms all_deadlines_before62
#print axioms selected_deadline_bounds
#print axioms reported_imagenet_anytime
#print axioms witness_admitted
#print axioms witness_baseline_first
#print axioms first_to_first_upper_bound_not_entailed
#print axioms absent_crossing
#print axioms empty_availability

end AdamW.ReportedImageNetAnytime.Checks
