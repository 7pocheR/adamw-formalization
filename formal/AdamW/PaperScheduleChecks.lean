import AdamW.PaperSchedule

/-! Concrete exact-real checks for `AdamW.PaperSchedule`: values of the printed
formulas, endpoint and monotonicity instances, and counterexamples to stronger
statements. These are mathematical values, not iteration, source or floating-point
observations. -/

noncomputable section

namespace AdamW
namespace PaperSchedule
namespace Checks

/-! ### Exact values of the shared multiplier -/

theorem cosineMultiplier_half : cosineMultiplier (1 / 2) = 1 / 2 := by
  unfold cosineMultiplier
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  norm_num

theorem cosineMultiplier_one_third : cosineMultiplier (1 / 3) = 3 / 4 := by
  unfold cosineMultiplier
  rw [show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  norm_num

theorem cosineMultiplier_two_thirds : cosineMultiplier (2 / 3) = 1 / 4 := by
  unfold cosineMultiplier
  rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  norm_num

theorem cosineMultiplier_two : cosineMultiplier 2 = 1 := by
  unfold cosineMultiplier
  rw [show Real.pi * 2 = 2 * Real.pi by ring, Real.cos_two_pi]
  norm_num

theorem cosineMultiplier_three : cosineMultiplier 3 = 0 := by
  unfold cosineMultiplier
  rw [show Real.pi * 3 = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  norm_num

theorem cosineMultiplier_neg_one : cosineMultiplier (-1) = 0 := by
  unfold cosineMultiplier
  rw [show Real.pi * -1 = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
  norm_num

/-! ### Appendix C example periods -/

/-- `T_{i=0} = 100`: Eq. (15) at `T_cur = 0, 50, 100`. These are values of the
formula; they do not say which iteration evaluates them or in what order. -/
theorem appendixC_first_period :
    cosineAnnealing 0 1 0 100 = 1 ∧ cosineAnnealing 0 1 50 100 = 1 / 2 ∧
      cosineAnnealing 0 1 100 100 = 0 := by
  refine ⟨cosineAnnealing_start 0 1 100, ?_, cosineAnnealing_end 0 1 100 (by norm_num)⟩
  rw [cosineAnnealing_zero_one, show (50 : ℝ) / 100 = 1 / 2 by norm_num,
    cosineMultiplier_half]

/-- `T_{i=1} = T_{i=0} T_mult = 100 * 2 = 200`. The first conjunct is plain arithmetic;
`appendixC_cycle_data` obtains the periods from the existing `ScheduleRun.cycleLength`. -/
theorem appendixC_second_period :
    (100 : ℝ) * 2 = 200 ∧ cosineAnnealing 0 1 0 200 = 1 ∧
      cosineAnnealing 0 1 100 200 = 1 / 2 ∧ cosineAnnealing 0 1 200 200 = 0 := by
  refine ⟨by norm_num, cosineAnnealing_start 0 1 200, ?_,
    cosineAnnealing_end 0 1 200 (by norm_num)⟩
  rw [cosineAnnealing_zero_one, show (100 : ℝ) / 200 = 1 / 2 by norm_num,
    cosineMultiplier_half]

/-! ### Interior values, general Eq. (14) and printed forms -/

theorem eq15_thirds :
    cosineAnnealing 0 1 1 3 = 3 / 4 ∧ cosineAnnealing 0 1 (3 / 2) 3 = 1 / 2 ∧
      cosineAnnealing 0 1 2 3 = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cosineAnnealing_zero_one, cosineMultiplier_one_third]
  · rw [cosineAnnealing_zero_one, show (3 / 2 : ℝ) / 3 = 1 / 2 by norm_num,
      cosineMultiplier_half]
  · rw [cosineAnnealing_zero_one, cosineMultiplier_two_thirds]

/-- General ranges `eta_min = 1/10`, `eta_max = 1`, at one third of a period three. -/
theorem general_eq14_example : cosineAnnealing (1 / 10) 1 1 3 = 31 / 40 := by
  unfold cosineAnnealing
  rw [cosineMultiplier_one_third]
  norm_num

theorem general_eq14_midpoint : cosineAnnealing (1 / 10) 1 (3 / 2) 3 = 11 / 20 := by
  rw [cosineAnnealing_half (1 / 10) 1 3 (by norm_num)]
  norm_num

theorem printed_eq14_example :
    (1 / 10 : ℝ) + 0.5 * (1 - 1 / 10) * (1 + Real.cos (Real.pi * 1 / 3)) = 31 / 40 :=
  (cosineAnnealing_eq_printed (1 / 10) 1 1 3).symm.trans general_eq14_example

theorem printed_eq15_example : (0.5 : ℝ) + 0.5 * Real.cos (Real.pi * 1 / 3) = 3 / 4 :=
  (cosineAnnealing_zero_one_eq_printed 1 3).symm.trans eq15_thirds.1

/-! ### Monotonicity instances -/

theorem eq15_strict_decrease_instance :
    cosineAnnealing 0 1 2 3 < cosineAnnealing 0 1 1 3 := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  exact cosineAnnealing_strictAntiOn 0 1 3 (by norm_num) (by norm_num) h1 h2 (by norm_num)

theorem eq15_decreasing_values :
    cosineAnnealing 0 1 3 3 < cosineAnnealing 0 1 2 3 ∧
      cosineAnnealing 0 1 2 3 < cosineAnnealing 0 1 1 3 ∧
      cosineAnnealing 0 1 1 3 < cosineAnnealing 0 1 0 3 := by
  rw [cosineAnnealing_end 0 1 3 (by norm_num), eq15_thirds.1, eq15_thirds.2.2,
    cosineAnnealing_start]
  norm_num

/-- Reversed ranges `eta_min = 1`, `eta_max = 0` increase from zero to one. -/
theorem reversed_ranges_increase :
    cosineAnnealing 1 0 0 3 = 0 ∧ cosineAnnealing 1 0 3 3 = 1 ∧
      cosineAnnealing 1 0 0 3 < cosineAnnealing 1 0 3 3 := by
  rw [cosineAnnealing_start, cosineAnnealing_end 1 0 3 (by norm_num)]
  norm_num

/-! ### Counterexamples to stronger statements -/

/-- The shared multiplier is not antitone on all real phases. -/
theorem cosineMultiplier_not_antitone : ¬ Antitone cosineMultiplier := by
  intro h
  have h12 := h (show (1 : ℝ) ≤ 2 by norm_num)
  rw [cosineMultiplier_two, cosineMultiplier_one] at h12
  norm_num at h12

/-- Antitonicity already fails when the phase domain extends past one. -/
theorem cosineMultiplier_not_antitoneOn_past_one :
    ¬ AntitoneOn cosineMultiplier (Set.Icc 0 2) := by
  intro h
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h12 := h h1 h2 (by norm_num)
  rw [cosineMultiplier_two, cosineMultiplier_one] at h12
  norm_num at h12

/-- It also fails below phase zero. -/
theorem cosineMultiplier_not_antitoneOn_below_zero :
    ¬ AntitoneOn cosineMultiplier (Set.Icc (-1) 1) := by
  intro h
  have hm : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h01 := h hm h0 (by norm_num)
  rw [cosineMultiplier_zero, cosineMultiplier_neg_one] at h01
  norm_num at h01

/-- In time units, Eq. (15) is not antitone over two periods. -/
theorem eq15_not_antitoneOn_two_periods :
    ¬ AntitoneOn (fun Tcur => cosineAnnealing 0 1 Tcur 1) (Set.Icc 0 2) := by
  intro h
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h12 : cosineAnnealing 0 1 2 1 ≤ cosineAnnealing 0 1 1 1 := h h1 h2 (by norm_num)
  rw [cosineAnnealing_end 0 1 1 one_ne_zero, cosineAnnealing_zero_one, div_one,
    cosineMultiplier_two] at h12
  norm_num at h12

/-- With reversed ranges the two endpoint values lie outside `[eta_min, eta_max] = [1, 0]`.
That interval is empty (`reversed_interval_empty`), so this only exhibits the empty conclusion;
the substantive reversed statement is `cosineAnnealing_bounds_of_le`. -/
theorem bounds_need_ordered_ranges :
    cosineAnnealing 1 0 0 1 < 1 ∧ 0 < cosineAnnealing 1 0 1 1 := by
  rw [cosineAnnealing_start, cosineAnnealing_end 1 0 1 one_ne_zero]
  norm_num

/-- With `T_i = 0` every `T_cur` gives `eta_max`; in particular `T_cur = T_i` does not
give `eta_min`, so `cosineAnnealing_end` needs `T_i ≠ 0`. -/
theorem end_needs_nonzero_period (Tcur : ℝ) :
    cosineAnnealing 0 1 0 0 = 1 ∧ cosineAnnealing 0 1 Tcur 0 = 1 := by
  refine ⟨cosineAnnealing_start 0 1 0, ?_⟩
  rw [cosineAnnealing_zero_one, div_zero, cosineMultiplier_zero]

/-- Equal ranges give a constant, so strict decrease needs `eta_min < eta_max`. -/
theorem strict_needs_distinct_ranges :
    ¬ StrictAntiOn (fun Tcur => cosineAnnealing 1 1 Tcur 1) (Set.Icc 0 1) := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h01 : cosineAnnealing 1 1 1 1 < cosineAnnealing 1 1 0 1 := h h0 h1 zero_lt_one
  rw [cosineAnnealing_start, cosineAnnealing_end 1 1 1 one_ne_zero] at h01
  exact lt_irrefl _ h01

/-- `cosineAnnealing_eq_etaMin_iff` needs distinct ranges and the phase interval: equal
ranges attain `eta_min` at `T_cur = 0 ≠ T_i`, and `T_cur = 3 T_i` attains it outside
`[0, T_i]`. -/
theorem etaMin_iff_hypotheses_needed :
    cosineAnnealing 1 1 0 1 = 1 ∧ cosineAnnealing 0 1 3 1 = 0 := by
  refine ⟨cosineAnnealing_start 1 1 1, ?_⟩
  rw [cosineAnnealing_zero_one, div_one, cosineMultiplier_three]

/-! ### Algorithm 2 at the phase endpoints -/

/-- With unit rate, zero betas, unit epsilon and unit decay, the step at `T_cur = T_i`
leaves the parameter unchanged, whereas the step at `T_cur = 0` moves it. -/
theorem algorithm2_endpoint_example :
    (adamWStep ⟨1, 0, 0, 1, 1⟩ (cosineAnnealing 0 1 1 1)
        (initialAdamState (fun _ : Fin 1 => 1)) (fun _ => 0)).param = (fun _ => 1) ∧
      (adamWStep ⟨1, 0, 0, 1, 1⟩ (cosineAnnealing 0 1 0 1)
        (initialAdamState (fun _ : Fin 1 => 1)) (fun _ => 0)).param ≠ (fun _ => 1) := by
  constructor
  · exact (adamWStep_at_phase_end ⟨1, 0, 0, 1, 1⟩ 1 one_ne_zero _ _).1
  · rw [cosineAnnealing_start]
    intro h
    have hi := congrFun h 0
    norm_num [adamWStep, adamStep, initialAdamState, firstMomentUpdate,
      secondMomentUpdate, adamDirection, biasCorrect] at hi

/-! ### Normalized weight decay -/

/-- Four batch passes halve the paper coefficient. -/
theorem four_passes_example : normalizedDecay 1 1 2 2 = 1 / 2 := by
  rw [normalizedDecay_eq_div_sqrt_passes]
  norm_num

/-- One batch pass with a fractional budget: two batches per epoch for half an epoch. -/
theorem fractional_one_pass_example (lamnorm : ℝ) :
    normalizedDecay lamnorm 2 4 (1 / 2) = lamnorm :=
  normalizedDecay_one_batch_pass lamnorm 2 4 (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The exact-quotient transfer with `N = B / b = 2`. -/
theorem exact_quotient_transfer_example (lamnorm : ℝ) :
    sourceNormalizedDecay lamnorm 2 (1 / 2) = lamnorm :=
  sourceNormalizedDecay_one_batch_pass lamnorm 2 4 (1 / 2) 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- One full-batch epoch in natural sizes: both coefficients are `lambda_norm`. -/
theorem full_batch_epoch_example (lamnorm : ℝ) :
    normalizedDecay lamnorm 50000 50000 1 = lamnorm ∧
      sourceNormalizedDecay lamnorm (ScheduleProperties.batchCount 50000 50000) 1 =
        lamnorm :=
  ⟨normalizedDecay_one_batch_pass lamnorm 50000 50000 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    batched_one_batch_pass lamnorm 1 50000 50000 (by norm_num) (by norm_num) (by norm_num)
      dvd_rfl (by norm_num)⟩

/-- The converse in `normalizedDecay_eq_self_iff` needs `lambda_norm ≠ 0`. -/
theorem zero_coefficient_counterexample :
    normalizedDecay 0 1 1 2 = 0 ∧ (1 : ℝ) * 2 / 1 ≠ 1 := by
  constructor
  · unfold normalizedDecay
    ring
  · norm_num

/-- `B = 1`, `b = 2`, `T = 2`: the paper formula counts one batch pass and gives
`lambda_norm`, but ceiling batching makes one batch per epoch, two calls in total, and
the source-form coefficient differs. -/
theorem ceiling_paper_only_counterexample :
    (1 : ℝ) * 2 / 2 = 1 ∧ normalizedDecay 1 2 1 2 = 1 ∧
      ScheduleProperties.batchCount 1 2 = 1 ∧
      sourceNormalizedDecay 1 (ScheduleProperties.batchCount 1 2) 2 ≠ 1 := by
  have hcount : ScheduleProperties.batchCount 1 2 = 1 := by
    norm_num [ScheduleProperties.batchCount]
  refine ⟨by norm_num, normalizedDecay_one_batch_pass 1 2 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), hcount, ?_⟩
  rw [hcount, Nat.cast_one]
  intro h
  have h2 := (sourceNormalizedDecay_eq_self_iff 1 1 2 one_ne_zero).mp h
  norm_num at h2

/-- `B = 1`, `b = 2`, `T = 1`: one loader call in total gives `lambda_norm` in source
form, while the paper formula counts half a batch pass. -/
theorem ceiling_source_only_counterexample :
    ScheduleProperties.batchCount 1 2 = 1 ∧
      sourceNormalizedDecay 1 (ScheduleProperties.batchCount 1 2) 1 = 1 ∧
      normalizedDecay 1 2 1 1 ≠ 1 := by
  have hcount : ScheduleProperties.batchCount 1 2 = 1 := by
    norm_num [ScheduleProperties.batchCount]
  refine ⟨hcount, ?_, ?_⟩
  · rw [hcount, Nat.cast_one]
    exact (sourceNormalizedDecay_eq_self_iff 1 1 1 one_ne_zero).mpr (by norm_num)
  · intro h
    have h2 := (normalizedDecay_eq_self_iff 1 2 1 1 one_ne_zero).mp h
    norm_num at h2

/-! ### Endpoint hypotheses, Appendix C periods, model bridge and per-step instances -/

/-- `cosineAnnealing_eq_etaMax_iff` needs the phase interval: `Tcur = 2` with `Ti = 1` gives
`eta_max` although `Tcur ≠ 0`. -/
theorem etaMax_iff_needs_phase_interval :
    cosineAnnealing 0 1 2 1 = 1 ∧ ¬ (∀ Tcur : ℝ, cosineAnnealing 0 1 Tcur 1 = 1 → Tcur = 0) := by
  have h2 : cosineAnnealing 0 1 2 1 = 1 := by
    rw [cosineAnnealing_zero_one, div_one, cosineMultiplier_two]
  refine ⟨h2, fun h => ?_⟩
  have h0 := h 2 h2
  norm_num at h0

/-- It also needs distinct ranges: with `eta_min = eta_max = 1`, the point `Tcur = Ti = 1` of
`[0, Ti]` gives `eta_max` although `Tcur ≠ 0`. -/
theorem etaMax_iff_needs_distinct_ranges :
    cosineAnnealing 1 1 1 1 = 1 ∧
      ¬ (∀ Tcur ∈ Set.Icc (0 : ℝ) 1, cosineAnnealing 1 1 Tcur 1 = 1 → Tcur = 0) := by
  have h1 : cosineAnnealing 1 1 1 1 = 1 := cosineAnnealing_end 1 1 1 one_ne_zero
  refine ⟨h1, fun h => ?_⟩
  have h0 := h 1 ⟨zero_le_one, le_rfl⟩ h1
  norm_num at h0

/-- `cosineAnnealing_eq_etaMin_iff` needs `0 < Ti`: with `Ti = 0` the point `Tcur = Ti = 0` lies
in `[0, Ti]` but gives `eta_max`, not `eta_min`. -/
theorem etaMin_iff_needs_positive_period :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 0 ∧ ¬ (cosineAnnealing 0 1 0 0 = 0 ↔ (0 : ℝ) = 0) := by
  refine ⟨⟨le_rfl, le_rfl⟩, fun h => ?_⟩
  have h0 := h.mpr rfl
  rw [cosineAnnealing_start] at h0
  norm_num at h0

/-- The reversed interval `[1, 0]` is empty, so the conclusion of `cosineAnnealing_bounds` cannot
hold for reversed ranges at any value. -/
theorem reversed_interval_empty :
    Set.Icc (1 : ℝ) 0 = ∅ ∧ ∀ x : ℝ, ¬ (1 ≤ x ∧ x ≤ 0) := by
  refine ⟨Set.Icc_eq_empty (by norm_num), fun x hx => ?_⟩
  linarith [hx.1, hx.2]

/-- Appendix C (tex 958-959: `T_{i=0} = 100`, `T_mult = 2`) through the existing
`ScheduleRun.cycleLength` and `ScheduleRun.boundary`: periods 100 and 200 and cumulative
boundaries 100, 300, 700 and 1500. No ordering at the boundaries is asserted. -/
theorem appendixC_cycle_data :
    ScheduleRun.cycleLength 100 2 0 = 100 ∧ ScheduleRun.cycleLength 100 2 1 = 200 ∧
      ScheduleRun.boundary 100 2 1 = 100 ∧ ScheduleRun.boundary 100 2 2 = 300 ∧
      ScheduleRun.boundary 100 2 3 = 700 ∧ ScheduleRun.boundary 100 2 4 = 1500 := by
  norm_num [ScheduleRun.boundary, ScheduleRun.cycleLength, Finset.sum_range_succ]

/-- Eq. (15) at the end of the first two Appendix C periods, with each period taken from
`ScheduleRun.cycleLength`. -/
theorem appendixC_period_ends :
    cosineAnnealing 0 1 (ScheduleRun.cycleLength 100 2 0) (ScheduleRun.cycleLength 100 2 0) = 0 ∧
      cosineAnnealing 0 1 (ScheduleRun.cycleLength 100 2 1)
        (ScheduleRun.cycleLength 100 2 1) = 0 :=
  ⟨cosineAnnealing_end 0 1 _ (by norm_num [ScheduleRun.cycleLength]),
    cosineAnnealing_end 0 1 _ (by norm_num [ScheduleRun.cycleLength])⟩

/-- The source-model bridge on the existing trace `N = 2`, `T0 = 2`, `m = 2`
(`ScheduleRun.trace_states`): model times `1/2`, `2`, `0` and `7/2` at calls 1, 4, 5 and 12. -/
theorem source_bridge_trace :
    ScheduleRun.returnedMultiplier 2 2 2 1 = cosineAnnealing 0 1 (1 / 2) 2 ∧
      ScheduleRun.returnedMultiplier 2 2 2 4 = cosineAnnealing 0 1 2 2 ∧
      ScheduleRun.returnedMultiplier 2 2 2 5 = cosineAnnealing 0 1 0 4 ∧
      ScheduleRun.returnedMultiplier 2 2 2 12 = cosineAnnealing 0 1 (7 / 2) 4 := by
  have h := source_time_boundaries 2 2 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h12 := later_cycle_eq15 2 2 2 1 7 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [ScheduleRun.cycleLength])
  refine ⟨by simpa using h.1, by simpa using h.2.1, ?_, ?_⟩
  · simpa [ScheduleRun.boundary, ScheduleRun.cycleLength, Finset.sum_range_succ] using h.2.2
  · simpa [ScheduleRun.boundary, ScheduleRun.cycleLength, Finset.sum_range_succ] using h12

/-- Dividing the source rate by `LR` needs `LR ≠ 0`: at `LR = 0` the totalized ratio is `0`,
while Eq. (15) at model time `0` is `1`. -/
theorem zero_rate_ratio_counterexample :
    ((1 / 2) * (0 : ℝ) * (1 + Real.cos (Real.pi * 0))) / 0 = 0 ∧
      cosineAnnealing 0 1 (0 * 1) 1 = 1 := by
  refine ⟨div_zero _, ?_⟩
  rw [zero_mul, cosineAnnealing_start]

/-- Ceiling batching also separates the two forms with `b ≤ B` once epochs are fractional:
`B = 3`, `b = 2`, `T = 2/3` is one paper pass, but two loader batches per epoch give
`N T = 4/3`. -/
theorem fractional_ceiling_counterexample :
    (3 : ℝ) * (2 / 3) / 2 = 1 ∧ normalizedDecay 1 2 3 (2 / 3) = 1 ∧
      ScheduleProperties.batchCount 3 2 = 2 ∧
      sourceNormalizedDecay 1 (ScheduleProperties.batchCount 3 2) (2 / 3) ≠ 1 := by
  have hcount : ScheduleProperties.batchCount 3 2 = 2 := by
    norm_num [ScheduleProperties.batchCount]
  refine ⟨by norm_num, normalizedDecay_one_batch_pass 1 2 3 (2 / 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), hcount, ?_⟩
  rw [hcount]
  intro h
  have h2 := (sourceNormalizedDecay_eq_self_iff 1 (2 : ℕ) (2 / 3) one_ne_zero).mp h
  norm_num at h2

/-- Nonvacuous instances of the per-step compositions: at `Tcur = Ti = 1` the AdamWR step keeps
the parameter, and without momentum the SGDWR step at `Tcur = 0`, where Eq. (15) is `1`, is
`sgdWD`. -/
theorem composition_instances :
    (adamWRStep ⟨1, 0, 0, 1, 1⟩ 1 1 1 1 1 (initialAdamState (fun _ : Fin 1 => 1))
        (fun _ => 0)).param = (fun _ => 1) ∧
      (sgdWRStep 1 0 1 1 1 1 0 1 ⟨fun _ : Fin 1 => 1, fun _ => 0⟩ (fun _ => 0)).param =
        sgdWD (cosineAnnealing 0 1 0 1 * 1) (cosineAnnealing 0 1 0 1 * normalizedDecay 1 1 1 1)
          (fun _ => 1) (fun _ => 0) ∧
      cosineAnnealing 0 1 0 1 = 1 :=
  ⟨adamWRStep_at_phase_end _ 1 1 1 1 one_ne_zero _ _,
    sgdWRStep_no_momentum 1 1 1 1 1 0 1 _ _, cosineAnnealing_start 0 1 1⟩

/-! ### One batch pass without positivity, nonpositive periods and the document's remarks -/

/-- The hypothesis-free one-batch-pass statement covers negative sizes with `B T = b`. -/
theorem negative_sizes_one_pass (lamnorm : ℝ) :
    (-1 : ℝ) * (-1) / 1 = 1 ∧ normalizedDecay lamnorm 1 (-1) (-1) = lamnorm :=
  ⟨by norm_num, normalizedDecay_of_passes_eq_one lamnorm 1 (-1) (-1) (by norm_num)⟩

/-- A concrete instance of `adamWRStep_one_batch_pass`: one full-batch epoch of `50000` points in
a period of one epoch. -/
theorem one_batch_pass_step_instance {n : ℕ} (c : AdamConfig) (lamnorm Tcur : ℝ)
    (s : AdamState n) (g : Vec n) :
    adamWRStep c lamnorm 50000 50000 Tcur 1 s g =
      adamWStep { c with regularization := lamnorm } (cosineAnnealing 0 1 Tcur 1) s g :=
  adamWRStep_one_batch_pass c lamnorm 50000 50000 Tcur 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) s g

/-- The step equality of `adamWRStep_one_batch_pass` does not express the coefficient equation:
at `Tcur = Ti = 2` with `b = B = 1` the two steps agree although `B Ti / b = 2` and the coefficient
differs from `lambda_norm`, because Eq. (15) is `0` there. -/
theorem step_equality_without_one_pass {n : ℕ} (c : AdamConfig) (s : AdamState n) (g : Vec n) :
    (1 : ℝ) * 2 / 1 ≠ 1 ∧ normalizedDecay 1 1 1 2 ≠ 1 ∧
      adamWRStep c 1 1 1 2 2 s g =
        adamWStep { c with regularization := 1 } (cosineAnnealing 0 1 2 2) s g := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro h
    have h2 := (normalizedDecay_eq_self_iff 1 1 1 2 one_ne_zero).mp h
    norm_num at h2
  · unfold adamWRStep
    rw [cosineAnnealing_end 0 1 2 two_ne_zero]
    simp [adamWStep, adamStep]

/-- With `Ti = 0` the composition is AdamW with multiplier `1` and decay `0`, for all sizes. -/
theorem zero_period_composition {n : ℕ} (c : AdamConfig) (lamnorm b B Tcur : ℝ)
    (s : AdamState n) (g : Vec n) :
    adamWRStep c lamnorm b B Tcur 0 s g = adamWStep { c with regularization := 0 } 1 s g := by
  have h1 : cosineAnnealing 0 1 Tcur 0 = 1 := by
    rw [cosineAnnealing_zero_one, div_zero, cosineMultiplier_zero]
  have h2 : normalizedDecay lamnorm b B 0 = 0 := by
    unfold normalizedDecay
    rw [mul_zero, div_zero, Real.sqrt_zero, mul_zero]
  unfold adamWRStep
  rw [h1, h2]

/-- With `Ti = -1` and unit sizes the composition is AdamW without decay at the multiplier of
period `1`. -/
theorem negative_period_composition {n : ℕ} (c : AdamConfig) (lamnorm Tcur : ℝ)
    (s : AdamState n) (g : Vec n) :
    adamWRStep c lamnorm 1 1 Tcur (-1) s g =
      adamWStep { c with regularization := 0 } (cosineAnnealing 0 1 Tcur 1) s g := by
  rw [adamWRStep_of_nonpos_period c lamnorm 1 1 Tcur (-1) zero_le_one zero_le_one (by norm_num),
    neg_neg]

/-- Document remark: the `eta_max` characterization also holds for `Ti ≤ 0`, where `[0, Ti]` is
`{0}` or empty. -/
theorem etaMax_iff_nonpositive_period (etaMin etaMax Tcur Ti : ℝ) (hTi : Ti ≤ 0)
    (hT : Tcur ∈ Set.Icc 0 Ti) :
    cosineAnnealing etaMin etaMax Tcur Ti = etaMax ↔ Tcur = 0 := by
  have h0 : Tcur = 0 := le_antisymm (hT.2.trans hTi) hT.1
  subst h0
  exact ⟨fun _ => rfl, fun _ => cosineAnnealing_start etaMin etaMax Ti⟩

/-- Document remark, paper side: natural `b ≤ B`, `T ≥ 1` and `B T = b` force a full batch and
one epoch. -/
theorem natural_one_pass_forces_full_batch (b B T : ℕ) (hb : 0 < b) (hbB : b ≤ B) (hT : 1 ≤ T)
    (h : B * T = b) : b = B ∧ T = 1 := by
  have hB : 0 < B := lt_of_lt_of_le hb hbB
  have hle : B * T ≤ B * 1 := by
    rw [h, mul_one]
    exact hbB
  have hge : B * 1 ≤ B * T := Nat.mul_le_mul_left B hT
  have hT1 : T = 1 := Nat.eq_of_mul_eq_mul_left hB (le_antisymm hle hge)
  subst hT1
  exact ⟨by rw [← h, mul_one], rfl⟩

/-- Document remark, source side: natural `b ≤ B`, `T ≥ 1` and one loader call in total
(`batchCount B b * T = 1`) also force a full batch and one epoch. -/
theorem natural_source_one_pass_forces_full_batch (b B T : ℕ) (hb : 0 < b) (hbB : b ≤ B)
    (hT : 1 ≤ T) (h : ScheduleProperties.batchCount B b * T = 1) : b = B ∧ T = 1 := by
  have hB : 0 < B := lt_of_lt_of_le hb hbB
  have hc : 0 < ScheduleProperties.batchCount B b := ScheduleProperties.batchCount_pos B b hB hb
  have hT1 : T = 1 := by nlinarith
  subst hT1
  have hc1 : ScheduleProperties.batchCount B b ≤ 1 := by omega
  have hBb : B ≤ b * 1 := (ScheduleProperties.batchCount_le_iff B b 1 hb).mp hc1
  exact ⟨by omega, rfl⟩

/-- The SGDWR specialization `Tnorm = Ti` is nonvacuous: without momentum at `Tcur = 0` it is
`sgdWD` with rate `alpha` and the normalized decay of the period. -/
theorem sgdWRStepCurrentPeriod_instance :
    (sgdWRStepCurrentPeriod 1 0 1 1 1 0 1 ⟨fun _ : Fin 1 => 1, fun _ => 0⟩ (fun _ => 0)).param =
      sgdWD (cosineAnnealing 0 1 0 1 * 1) (cosineAnnealing 0 1 0 1 * normalizedDecay 1 1 1 1)
        (fun _ => 1) (fun _ => 0) ∧
      normalizedDecay 1 1 1 1 = 1 :=
  ⟨sgdWRStep_no_momentum 1 1 1 1 1 0 1 _ _,
    normalizedDecay_one_batch_pass 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Checks
end PaperSchedule
end AdamW
