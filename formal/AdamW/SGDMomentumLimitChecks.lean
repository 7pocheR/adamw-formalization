import AdamW.SGDMomentumLimit
import AdamW.ExperimentComparisons

/-!
Concrete instances for `AdamW.SGDMomentumLimit`. The two-step setting (prefix `c1`) is one
coordinate, initial parameter one, the zero supplied field, learning rate one, constant
multiplier one and momentum factor `1/2`. These are exact synthetic instances, not
empirical results or execution records.
-/

noncomputable section

namespace AdamW.SGDMomentumLimit.Checks

open ExperimentComparisons

/-! ## Two updates with momentum -/

/-- With `α = η = 1`, `β = 1/2` and coefficient `1/2` on both sides, the L2 parameter after
two updates is `0` and the decoupled one is `1/4`. -/
theorem c1_two_step :
    (paperSGDRun 1 (1 / 2) (1 / 2) (fun _ => 1) false zeroField (fun _ : Fin 1 => 1) 2).param 0
        = 0 ∧
      (paperSGDRun 1 (1 / 2) (1 / 2) (fun _ => 1) true zeroField (fun _ : Fin 1 => 1) 2).param 0
        = 1 / 4 := by
  constructor
  · rw [l2_zeroField_two]
    norm_num
  · rw [wd_zeroField_two]
    norm_num

/-- In the same setting the first update agrees for every initial parameter and field. -/
theorem c1_first_step_agrees (G : ℕ → Vec 1 → Vec 1) (θ : Vec 1) :
    (paperSGDRun 1 (1 / 2) (1 / 2) (fun _ => 1) false G θ 1).param =
      (paperSGDRun 1 (1 / 2) (1 / 2) (fun _ => 1) true G θ 1).param :=
  first_step_param_eq 1 (1 / 2) (1 / 2) (1 / 2) (fun _ => 1) (by norm_num) G θ

/-- ...and the second-step parameters differ by `-(1/4) * θ 0` for every field. -/
theorem c1_second_step_discrepancy (G : ℕ → Vec 1 → Vec 1) (θ : Vec 1) :
    (paperSGDRun 1 (1 / 2) (1 / 2) (fun _ => 1) false G θ 2).param 0 -
        (paperSGDRun 1 (1 / 2) (1 / 2) (fun _ => 1) true G θ 2).param 0 = -(1 / 4 * θ 0) := by
  have h : (paperSGDRun 1 (1 / 2) (1 / 2) (fun _ => 1) false G θ 2).param 0 -
      (paperSGDRun 1 (1 / 2) (1 / 2) (fun _ => 1) true G θ 2).param 0 =
        -(1 / 2 * (1 * (1 / 2)) * θ 0) :=
    second_step_param_sub 1 (1 / 2) (1 / 2) (1 / 2) (fun _ => 1) (by norm_num) G θ 0
  linear_combination h

/-- No coefficient reproduces every decoupled parameter trajectory in this setting. -/
theorem c1_no_universal_coefficient :
    ¬ ∃ μ : ℝ, ∀ (θ : Vec 1) (G : ℕ → Vec 1 → Vec 1) (t : ℕ),
      (paperSGDRun 1 (1 / 2) μ (fun _ => 1) false G θ t).param =
        (paperSGDRun 1 (1 / 2) (1 / 2) (fun _ => 1) true G θ t).param :=
  no_universal_l2_coefficient (by norm_num) 1 (1 / 2) (1 / 2) (fun _ => 1) (by norm_num)
    (by norm_num)

/-- The same conclusion read from the exact condition. -/
theorem c1_no_universal_coefficient_iff :
    ¬ ∃ μ : ℝ, ∀ (θ : Vec 1) (G : ℕ → Vec 1 → Vec 1) (t : ℕ),
      (paperSGDRun 1 (1 / 2) μ (fun _ => 1) false G θ t).param =
        (paperSGDRun 1 (1 / 2) (1 / 2) (fun _ => 1) true G θ t).param := by
  rw [universal_l2_coefficient_iff]
  norm_num

/-- Particular runs can agree in this setting for every coefficient. -/
theorem c1_zero_start_agrees (μ : ℝ) (t : ℕ) :
    (paperSGDRun 1 (1 / 2) μ (fun _ => 1) false zeroField (0 : Vec 1) t).param =
      (paperSGDRun 1 (1 / 2) (1 / 2) (fun _ => 1) true zeroField (0 : Vec 1) t).param :=
  zero_start_runs_agree 1 (1 / 2) μ (1 / 2) (fun _ => 1) t

/-! ## Matched-grid argmin failure with the existing minimizer definitions -/

/-- The decay grid of the two-step setting. With learning rate one the matched L2 grid is the same
set (`c1Grid_matched`). -/
def c1Grid : Finset ℚ := {1 / 2, 1}

theorem c1Grid_matched : c1Grid.image (fun c => c / 1) = c1Grid := by
  simp only [div_one, Finset.image_id']

/-- The criterion: the squared parameter after two updates of each run. -/
def c1L2Criterion (c : ℚ) : ℝ :=
  (paperSGDRun 1 (1 / 2) (c : ℝ) (fun _ => 1) false zeroField (fun _ : Fin 1 => 1) 2).param 0 ^ 2

def c1DecayCriterion (c : ℚ) : ℝ :=
  (paperSGDRun 1 (1 / 2) (c : ℝ) (fun _ => 1) true zeroField (fun _ : Fin 1 => 1) 2).param 0 ^ 2

/-- Exact rational values of these criteria, proved equal to them below. -/
def c1L2Score (c : ℚ) : ℚ := ((1 - c) ^ 2 - c / 2) ^ 2

def c1DecayScore (c : ℚ) : ℚ := ((1 - c) ^ 2) ^ 2

theorem c1L2Score_cast (c : ℚ) : ((c1L2Score c : ℚ) : ℝ) = c1L2Criterion c := by
  rw [c1L2Criterion, l2_zeroField_two]
  simp only [c1L2Score]
  push_cast
  ring

theorem c1DecayScore_cast (c : ℚ) : ((c1DecayScore c : ℚ) : ℝ) = c1DecayCriterion c := by
  rw [c1DecayCriterion, wd_zeroField_two]
  simp only [c1DecayScore]
  push_cast
  ring

/-- On a finite grid, the existing rational `IsMinimizer` of an exact rational record of a
real criterion is minimality of that real criterion. -/
theorem isMinimizer_iff_of_cast {ι : Type*} (G : Finset ι) (s : ι → ℚ) (r : ι → ℝ)
    (hr : ∀ i, ((s i : ℚ) : ℝ) = r i) (c : ι) :
    IsMinimizer G s c ↔ c ∈ G ∧ ∀ j ∈ G, r c ≤ r j := by
  unfold IsMinimizer
  simp only [← hr, Rat.cast_le]

theorem c1_decay_minimizer_iff (c : ℚ) : IsMinimizer c1Grid c1DecayScore c ↔ c = 1 := by
  constructor
  · rintro ⟨hc, hmin⟩
    have h := hmin 1 (by simp [c1Grid])
    simp only [c1Grid, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · norm_num [c1DecayScore] at h
    · rfl
  · rintro rfl
    refine ⟨by simp [c1Grid], fun j hj => ?_⟩
    simp only [c1Grid, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> norm_num [c1DecayScore]

theorem c1_l2_minimizer_iff (c : ℚ) : IsMinimizer c1Grid c1L2Score c ↔ c = 1 / 2 := by
  constructor
  · rintro ⟨hc, hmin⟩
    have h := hmin (1 / 2) (by simp [c1Grid])
    simp only [c1Grid, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · rfl
    · norm_num [c1L2Score] at h
  · rintro rfl
    refine ⟨by simp [c1Grid], fun j hj => ?_⟩
    simp only [c1Grid, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> norm_num [c1L2Score]

/-- The same minimizers stated with the real criteria of the actual runs. -/
theorem c1_decay_real_minimizer_iff (c : ℚ) :
    (c ∈ c1Grid ∧ ∀ j ∈ c1Grid, c1DecayCriterion c ≤ c1DecayCriterion j) ↔ c = 1 := by
  rw [← isMinimizer_iff_of_cast c1Grid c1DecayScore c1DecayCriterion c1DecayScore_cast c]
  exact c1_decay_minimizer_iff c

theorem c1_l2_real_minimizer_iff (c : ℚ) :
    (c ∈ c1Grid ∧ ∀ j ∈ c1Grid, c1L2Criterion c ≤ c1L2Criterion j) ↔ c = 1 / 2 := by
  rw [← isMinimizer_iff_of_cast c1Grid c1L2Score c1L2Criterion c1L2Score_cast c]
  exact c1_l2_minimizer_iff c

theorem c1_decay_minimizers : minimizers c1Grid c1DecayScore = {1} := by
  ext c
  rw [mem_minimizers_iff, c1_decay_minimizer_iff, Finset.mem_singleton]

theorem c1_l2_minimizers : minimizers c1Grid c1L2Score = {1 / 2} := by
  ext c
  rw [mem_minimizers_iff, c1_l2_minimizer_iff, Finset.mem_singleton]

/-- **Matched grid.** The unique optimal decay coefficient is `1`; its image
`1 / 1` lies in the matched L2 grid but is not an optimal L2 coefficient, which is `1/2`. -/
theorem c1_matched_grid_argmin_failure :
    minimizers c1Grid c1DecayScore = {1} ∧ minimizers c1Grid c1L2Score = {1 / 2} ∧
      (1 : ℚ) / 1 ∈ c1Grid ∧ (1 : ℚ) / 1 ∉ minimizers c1Grid c1L2Score := by
  refine ⟨c1_decay_minimizers, c1_l2_minimizers, by simp [c1Grid], ?_⟩
  rw [c1_l2_minimizers, Finset.mem_singleton]
  norm_num

/-! ## Edge cases -/

/-- At learning rate zero no coefficient works, even with zero momentum. -/
theorem zero_rate_no_universal_coefficient :
    ¬ ∃ μ : ℝ, ∀ (θ : Vec 1) (G : ℕ → Vec 1 → Vec 1) (t : ℕ),
      (paperSGDRun 0 0 μ (fun _ => 1) false G θ t).param =
        (paperSGDRun 0 0 (1 / 2) (fun _ => 1) true G θ t).param :=
  no_universal_l2_coefficient_of_zero_rate (by norm_num) 0 (1 / 2) (fun _ => 1) (by norm_num)

/-- A nonconstant schedule is not an obstruction at zero momentum. -/
theorem scheduled_zero_momentum_equivalence (G : ℕ → Vec 1 → Vec 1) (θ : Vec 1) (t : ℕ) :
    (paperSGDRun 2 0 (1 / 4) (fun k => 1 / ((k : ℝ) + 1)) false G θ t).param =
      (paperSGDRun 2 0 (1 / 2) (fun k => 1 / ((k : ℝ) + 1)) true G θ t).param :=
  zero_momentum_param_run_eq 2 (1 / 4) (1 / 2) _ (by norm_num) G θ t

/-- Zero momentum with nonzero learning rate: a universal coefficient exists. -/
theorem zero_momentum_coefficient_exists :
    ∃ μ : ℝ, ∀ (θ : Vec 1) (G : ℕ → Vec 1 → Vec 1) (t : ℕ),
      (paperSGDRun 1 0 μ (fun _ => 1) false G θ t).param =
        (paperSGDRun 1 0 (1 / 2) (fun _ => 1) true G θ t).param :=
  (universal_l2_coefficient_iff 1 0 (1 / 2) 1).mpr (Or.inr (Or.inr ⟨rfl, one_ne_zero⟩))

/-- Zero multiplier: both runs stay at the initial parameter. -/
theorem zero_multiplier_coefficient_exists :
    ∃ μ : ℝ, ∀ (θ : Vec 1) (G : ℕ → Vec 1 → Vec 1) (t : ℕ),
      (paperSGDRun 1 (1 / 2) μ (fun _ => 0) false G θ t).param =
        (paperSGDRun 1 (1 / 2) (1 / 2) (fun _ => 0) true G θ t).param :=
  (universal_l2_coefficient_iff 1 (1 / 2) (1 / 2) 0).mpr (Or.inr (Or.inl (by norm_num)))

/-- Zero decay coefficient: coefficient zero reproduces the decoupled run. -/
theorem zero_coefficient_exists :
    ∃ μ : ℝ, ∀ (θ : Vec 1) (G : ℕ → Vec 1 → Vec 1) (t : ℕ),
      (paperSGDRun 1 (1 / 2) μ (fun _ => 1) false G θ t).param =
        (paperSGDRun 1 (1 / 2) 0 (fun _ => 1) true G θ t).param :=
  (universal_l2_coefficient_iff 1 (1 / 2) 0 1).mpr (Or.inr (Or.inl (by norm_num)))

/-- Dimension zero: the universal statement holds trivially. -/
theorem zero_dimension_coefficient_exists :
    ∃ μ : ℝ, ∀ (θ : Vec 0) (G : ℕ → Vec 0 → Vec 0) (t : ℕ),
      (paperSGDRun 1 (1 / 2) μ (fun _ => 1) false G θ t).param =
        (paperSGDRun 1 (1 / 2) (1 / 2) (fun _ => 1) true G θ t).param :=
  (universal_l2_coefficient_iff 1 (1 / 2) (1 / 2) 1).mpr (Or.inl rfl)

end AdamW.SGDMomentumLimit.Checks
