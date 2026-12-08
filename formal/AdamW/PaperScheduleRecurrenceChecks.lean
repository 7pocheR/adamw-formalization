import AdamW.PaperScheduleIteration
import AdamW.PaperScheduleChecks

/-! Concrete exact-real checks for `AdamW.PaperScheduleRecurrence` and
`AdamW.PaperScheduleIteration`: run indices and values of the Appendix C instance, failures of the
instance for the left-closed assignment and for wrong `T_mult` or `T_0`, hypotheses needed for run
existence and uniqueness, sample times under both sampling points, a short final batch, the source
model's mixed sampling, and iterated AdamWR and SGDWR steps. These are mathematical values, not
source or floating-point observations. -/

noncomputable section

namespace AdamW
namespace PaperSchedule
namespace RecurrenceChecks

/-! ### Appendix C in the epoch-indexed reading -/

theorem appendixC_inRun :
    InRun 100 2 0 100 ∧ InRun 100 2 1 101 ∧ InRun 100 2 1 300 ∧ InRun 100 2 3 1500 ∧
      InRun 100 2 4 1501 := by
  unfold InRun
  norm_num [boundary, period, Finset.sum_range_succ]

/-- Run indices: epoch 100 completes run 0, epoch 101 is in run 1, epoch 300 completes run 1,
epoch 1500 completes run 3 and epoch 1501 is in run 4. -/
theorem appendixC_runIndex :
    runIndex 100 2 100 = 0 ∧ runIndex 100 2 101 = 1 ∧ runIndex 100 2 300 = 1 ∧
      runIndex 100 2 1500 = 3 ∧ runIndex 100 2 1501 = 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := appendixC_inRun
  have hT : (0 : ℝ) < 100 := by norm_num
  have hm : (0 : ℝ) < 2 := by norm_num
  exact ⟨runIndex_eq_of_inRun 100 2 hT hm h0, runIndex_eq_of_inRun 100 2 hT hm h1,
    runIndex_eq_of_inRun 100 2 hT hm h2, runIndex_eq_of_inRun 100 2 hT hm h3,
    runIndex_eq_of_inRun 100 2 hT hm h4⟩

/-- `T_cur` is `100 = T_0` at epoch 100, `1` at epoch 101 and `200 = T_1` at epoch 300. -/
theorem appendixC_epochTcur :
    epochTcur 100 2 100 = 100 ∧ epochTcur 100 2 101 = 1 ∧ epochTcur 100 2 300 = 200 := by
  obtain ⟨h0, h1, h2, _, _⟩ := appendixC_inRun
  have hT : (0 : ℝ) < 100 := by norm_num
  have hm : (0 : ℝ) < 2 := by norm_num
  rw [epochTcur_of_inRun 100 2 hT hm h0, epochTcur_of_inRun 100 2 hT hm h1,
    epochTcur_of_inRun 100 2 hT hm h2]
  norm_num [boundary, period, Finset.sum_range_succ]

/-- The period is `T_0 = 100` at epoch 100 and `T_1 = 200` at epoch 101. -/
theorem appendixC_epochPeriod : epochPeriod 100 2 100 = 100 ∧ epochPeriod 100 2 101 = 200 := by
  obtain ⟨h0, h1, _, _, _⟩ := appendixC_inRun
  rw [epochPeriod_of_inRun 100 2 (by norm_num) (by norm_num) h0,
    epochPeriod_of_inRun 100 2 (by norm_num) (by norm_num) h1]
  norm_num [period]

/-- Midpoints of runs 0 and 1 (epochs 50 and 200) have Eq. (15) value `1/2`. -/
theorem appendixC_midpoints :
    epochSchedule 0 1 100 2 50 = 1 / 2 ∧ epochSchedule 0 1 100 2 200 = 1 / 2 := by
  have hT : (0 : ℝ) < 100 := by norm_num
  have hm : (0 : ℝ) < 2 := by norm_num
  have h50 : InRun 100 2 0 50 := by
    unfold InRun
    norm_num [boundary, period, Finset.sum_range_succ]
  have h200 : InRun 100 2 1 200 := by
    unfold InRun
    norm_num [boundary, period, Finset.sum_range_succ]
  rw [epochSchedule_of_inRun 0 1 100 2 hT hm h50, epochSchedule_of_inRun 0 1 100 2 hT hm h200,
    cosineAnnealing_zero_one, cosineAnnealing_zero_one,
    show ((50 : ℝ) - boundary 100 2 0) / period 100 2 0 = 1 / 2 by
      norm_num [boundary, period],
    show ((200 : ℝ) - boundary 100 2 1) / period 100 2 1 = 1 / 2 by
      norm_num [boundary, period, Finset.sum_range_succ]]
  exact ⟨Checks.cosineMultiplier_half, Checks.cosineMultiplier_half⟩

/-- General ranges (Eq. (14)): `etaMin = 1/10`, `etaMax = 1` give `1/10` at the end of run 1 and
`11/20` at the midpoint of run 0. -/
theorem general_ranges_instance :
    epochSchedule (1 / 10) 1 100 2 300 = 1 / 10 ∧ epochSchedule (1 / 10) 1 100 2 50 = 11 / 20 := by
  have hT : (0 : ℝ) < 100 := by norm_num
  have hm : (0 : ℝ) < 2 := by norm_num
  have hend := epochSchedule_boundary (1 / 10) 1 100 2 hT hm (show 0 < 2 by norm_num)
  rw [appendixC_boundaries.2.1] at hend
  have h50 : InRun 100 2 0 50 := by
    unfold InRun
    norm_num [boundary, period, Finset.sum_range_succ]
  refine ⟨hend, ?_⟩
  rw [epochSchedule_of_inRun (1 / 10) 1 100 2 hT hm h50,
    show (50 : ℝ) - boundary 100 2 0 = period 100 2 0 / 2 by norm_num [boundary, period],
    cosineAnnealing_half (1 / 10) 1 _ (period_pos 100 2 hT hm 0).ne']
  norm_num

/-- Just after the first restart the multiplier is close to, but below, `1`. -/
theorem appendixC_after_first_restart :
    0 < epochSchedule 0 1 100 2 101 ∧ epochSchedule 0 1 100 2 101 < 1 := by
  have hT : (0 : ℝ) < 100 := by norm_num
  have hm : (0 : ℝ) < 2 := by norm_num
  obtain ⟨_, h1, _, _, _⟩ := appendixC_inRun
  refine ⟨?_, epochSchedule_lt_etaMax 0 1 100 2 (by norm_num) hT hm h1⟩
  rw [epochSchedule_of_inRun 0 1 100 2 hT hm h1, cosineAnnealing_zero_one]
  apply ScheduleRun.cosineMultiplier_pos_of_phase_lt_one
  · norm_num [boundary, period, Finset.sum_range_succ]
  · norm_num [boundary, period, Finset.sum_range_succ]

/-! ### Discriminating checks: the Appendix C values fail for other readings and parameters -/

/-- The left-closed assignment puts epoch 100 in run 1 with `T_cur = 0` and value `1`. -/
theorem leftClosed_at_100 :
    runIndexLeftClosed 100 2 100 = 1 ∧ epochScheduleLeftClosed 0 1 100 2 100 = 1 := by
  have hT : (0 : ℝ) < 100 := by norm_num
  have hm : (0 : ℝ) < 2 := by norm_num
  have h : InRunLeftClosed 100 2 1 100 := by
    unfold InRunLeftClosed
    norm_num [boundary, period, Finset.sum_range_succ]
  refine ⟨runIndexLeftClosed_eq_of_inRun 100 2 hT hm h, ?_⟩
  have hb := epochScheduleLeftClosed_boundary 0 1 100 2 hT hm 1
  rw [appendixC_boundaries.1] at hb
  exact hb

theorem appendixC_fails_leftClosed :
    ¬ AppendixCValues (epochScheduleLeftClosed 0 1 100 2) (boundary 100 2) := by
  intro h
  have h100 := h.2.2.2.2.1
  rw [leftClosed_at_100.2] at h100
  norm_num at h100

/-- `T_mult = 3` moves the second restart to epoch 400, and epoch 300 then has value `1/4`. -/
theorem appendixC_fails_mult_three :
    ¬ AppendixCValues (epochSchedule 0 1 100 3) (boundary 100 3) ∧
      epochSchedule 0 1 100 3 300 = 1 / 4 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h2 := h.2.1
    norm_num [boundary, period, Finset.sum_range_succ] at h2
  · have hrun : InRun 100 3 1 300 := by
      unfold InRun
      norm_num [boundary, period, Finset.sum_range_succ]
    rw [epochSchedule_of_inRun 0 1 100 3 (by norm_num) (by norm_num) hrun, cosineAnnealing_zero_one,
      show ((300 : ℝ) - boundary 100 3 1) / period 100 3 1 = 2 / 3 by
        norm_num [boundary, period, Finset.sum_range_succ]]
    exact Checks.cosineMultiplier_two_thirds

/-- `T_0 = 50` moves the first restart to epoch 50. -/
theorem appendixC_fails_initial_fifty :
    ¬ AppendixCValues (epochSchedule 0 1 50 2) (boundary 50 2) := by
  intro h
  have h1 := h.1
  rw [boundary_one] at h1
  norm_num at h1

/-! ### Hypotheses of run existence and uniqueness -/

/-- With `T_0 = 1` and `T_mult = 1/2` the restart epochs stay below `2`, so epoch `2` is in no
run: existence for every positive epoch needs unbounded restart epochs. -/
theorem half_mult_no_run (i : ℕ) : ¬ InRun 1 (1 / 2) i 2 :=
  not_inRun_of_lt_one 1 (1 / 2) one_pos (by norm_num) (by norm_num) (by norm_num) i

/-- With `T_mult = -1` the periods alternate in sign and epoch `1/2` lies in runs 0 and 2:
uniqueness can fail when the periods change sign, while `0 < T0` and `0 < Tmult` suffice
(`inRun_unique`). -/
theorem negative_mult_two_runs : InRun 1 (-1) 0 (1 / 2) ∧ InRun 1 (-1) 2 (1 / 2) := by
  unfold InRun
  norm_num [boundary, period, Finset.sum_range_succ]

/-! ### Sample times under both sampling points -/

/-- Two iterations per epoch and a period of two epochs (`K = 4`): batch-end times
`1/2, 1, 3/2, 2` and batch-start times `0, 1/2, 1, 3/2`. -/
theorem uniform_sample_times :
    (sampledTcur SamplingPoint.batchEnd (uniformShare 2) 0 = 1 / 2 ∧
      sampledTcur SamplingPoint.batchEnd (uniformShare 2) 3 = 2) ∧
    (sampledTcur SamplingPoint.batchStart (uniformShare 2) 0 = 0 ∧
      sampledTcur SamplingPoint.batchStart (uniformShare 2) 3 = 3 / 2) := by
  simp only [sampledTcur_batchEnd, sampledTcur_batchStart, elapsed_uniformShare]
  norm_num

/-- In that run batch-end sampling uses `0` at the last iteration and batch-start sampling uses
`1` at the first iteration; neither uses both. -/
theorem uniform_tradeoff_instance :
    cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchEnd (uniformShare 2) 3) 2 = 0 ∧
      cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchStart (uniformShare 2) 0) 2 = 1 ∧
      cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchEnd (uniformShare 2) 0) 2 < 1 ∧
      0 < cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchStart (uniformShare 2) 3) 2 := by
  have hfill : elapsed (uniformShare 2) 4 = 2 := by
    rw [elapsed_uniformShare]
    norm_num
  have hE := batchEnd_multiplier (uniformShare 2) (uniformShare_pos 2 (by norm_num)) 4
    (by norm_num) 2 hfill
  have hS := batchStart_multiplier (uniformShare 2) (uniformShare_pos 2 (by norm_num)) 4 2 hfill
  exact ⟨hE.1, hS.1, hE.2 0 (by norm_num), hS.2 3 (by norm_num)⟩

/-- Positive shares are needed in `sampled_not_both_ends`: if the first iteration advances `T_cur`
by `0`, batch-end sampling evaluates both `T_cur = 0` and the epochs of the whole run. -/
theorem zero_share_evaluates_both_ends :
    (∃ k, k < 2 ∧
        sampledTcur SamplingPoint.batchEnd (fun j => if j = 0 then (0 : ℝ) else 1) k = 0) ∧
      (∃ k, k < 2 ∧
        sampledTcur SamplingPoint.batchEnd (fun j => if j = 0 then (0 : ℝ) else 1) k =
          elapsed (fun j => if j = 0 then (0 : ℝ) else 1) 2) := by
  refine ⟨⟨0, by norm_num, ?_⟩, ⟨1, by norm_num, rfl⟩⟩
  rw [sampledTcur_batchEnd, elapsed_succ, elapsed_zero]
  norm_num

/-! ### A short final batch -/

/-- Three points in batches of two: the second batch of each epoch is short. Sample-fraction
shares are `2/3` and `1/3`; the uniform share is `1/2`, so the batch-end time of the first
iteration is `2/3` in one convention and `1/2` in the other. -/
theorem short_final_batch :
    ScheduleProperties.batchCount 3 2 = 2 ∧ sampleShare 3 2 0 = 2 / 3 ∧ sampleShare 3 2 1 = 1 / 3 ∧
      sampledTcur SamplingPoint.batchEnd (sampleShare 3 2) 0 = 2 / 3 ∧
      sampledTcur SamplingPoint.batchEnd (uniformShare 2) 0 = 1 / 2 := by
  have hc : ScheduleProperties.batchCount 3 2 = 2 := by
    norm_num [ScheduleProperties.batchCount]
  have hl : ScheduleProperties.lastBatchSize 3 2 = 1 := by
    norm_num [ScheduleProperties.lastBatchSize, ScheduleProperties.batchCount]
  have h0 : sampleShare 3 2 0 = 2 / 3 := by
    unfold sampleShare
    rw [hc]
    norm_num
  have h1 : sampleShare 3 2 1 = 1 / 3 := by
    unfold sampleShare
    rw [hc, hl]
    norm_num
  refine ⟨hc, h0, h1, ?_, ?_⟩
  · rw [sampledTcur_batchEnd, elapsed_succ, elapsed_zero, h0, zero_add]
  · rw [sampledTcur_batchEnd, elapsed_uniformShare]
    norm_num

/-- The CIFAR-10 training set (`50000` points, batches of `128`) has `391` iterations per epoch;
the last batch has `80` points, so its sample-fraction share is `80/50000`, not `128/50000`. -/
theorem cifar10_sample_shares :
    sampleShare 50000 128 0 = 128 / 50000 ∧ sampleShare 50000 128 390 = 80 / 50000 := by
  obtain ⟨hc, hl, _⟩ := ScheduleProperties.cifar10_batching
  constructor
  · unfold sampleShare
    rw [hc]
    norm_num
  · unfold sampleShare
    rw [hc, hl]
    norm_num

/-- With CIFAR-10 batching, run 0 of Appendix C (`T_0 = 100` epochs) consists of `100 * 391`
iterations, and the sample-fraction shares fill it exactly although every epoch ends with a short
batch. -/
theorem appendixC_cifar10_run_zero_filled :
    elapsed (sampleShare 50000 128) (100 * 391) = period 100 2 0 := by
  have h := elapsed_sampleShare_epochs 50000 128 (by norm_num) (by norm_num) 100
  rw [ScheduleProperties.cifar10_batching.1] at h
  rw [h, period_zero]
  norm_num

/-! ### The source model's mixed sampling -/

/-- On the existing trace `N = 2`, `T0 = 2`, `m = 2`: call 1 is batch-end sampled in run 0, and
calls 5 and 12 are batch-start sampled in run 1. -/
theorem source_model_mixed_instance :
    ScheduleRun.returnedMultiplier 2 2 2 1 =
        cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchEnd (uniformShare 2) 0) 2 ∧
      ScheduleRun.returnedMultiplier 2 2 2 5 =
        cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchStart (uniformShare 2) 0) 4 ∧
      ScheduleRun.returnedMultiplier 2 2 2 12 =
        cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchStart (uniformShare 2) 7) 4 := by
  obtain ⟨hfirst, hlater⟩ := source_model_mixed_sampling 2 2 2 (by norm_num) (by norm_num)
    (by norm_num)
  have h1 := hfirst 0 (by norm_num)
  have h5 := hlater 1 0 (by norm_num) (by norm_num [ScheduleRun.cycleLength])
  have h12 := hlater 1 7 (by norm_num) (by norm_num [ScheduleRun.cycleLength])
  refine ⟨by simpa using h1, ?_, ?_⟩
  · simpa [ScheduleRun.boundary, ScheduleRun.cycleLength, Finset.sum_range_succ] using h5
  · simpa [ScheduleRun.boundary, ScheduleRun.cycleLength, Finset.sum_range_succ] using h12

/-- The model is not batch-start sampled in run 0: with `N = T0 = 1`, call 1 returns `0`, while
batch-start sampling gives `1` at the first iteration. -/
theorem source_model_not_batchStart_in_run_zero :
    ScheduleRun.returnedMultiplier 1 1 2 1 = 0 ∧
      cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchStart (uniformShare 1) 0) 1 = 1 := by
  refine ⟨by simpa using (ScheduleRun.first_cycle_end 1 1 2 (by norm_num) (by norm_num)).2, ?_⟩
  rw [sampledTcur_batchStart, elapsed_zero, cosineAnnealing_start]

/-- Nor batch-end sampled in later runs: with `N = T0 = 1` and `m = 2`, the last call of run 1
(call 3) returns a positive multiplier, while batch-end sampling gives `0` at the last iteration of
run 1. -/
theorem source_model_not_batchEnd_in_later_run :
    0 < ScheduleRun.returnedMultiplier 1 1 2 3 ∧
      cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchEnd (uniformShare 1) 1) 2 = 0 := by
  refine ⟨?_, ?_⟩
  · have h := ScheduleRun.later_cycle_end_multiplier_pos 1 1 2 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    simpa [ScheduleRun.boundary, ScheduleRun.cycleLength, Finset.sum_range_succ] using h
  · have hfill : elapsed (uniformShare 1) 2 = 2 := by
      rw [elapsed_uniformShare]
      norm_num
    exact (batchEnd_multiplier (uniformShare 1) (uniformShare_pos 1 (by norm_num)) 2
      (by norm_num) 2 hfill).1

/-! ### Iterated AdamWR and SGDWR -/

/-- With batch-end sampling, one iteration per epoch and a period of two epochs, the last
iteration of the run leaves the parameter unchanged. -/
theorem adamWRRun_last_step_instance (c : AdamConfig) (g : ℕ → Vec 1) (s : AdamState 1) :
    (adamWRRun c 1 2 1 SamplingPoint.batchEnd (uniformShare 1) 2 g 2 s).param =
      (adamWRRun c 1 2 1 SamplingPoint.batchEnd (uniformShare 1) 2 g 1 s).param := by
  have hfill : elapsed (uniformShare 1) 2 = 2 := by
    rw [elapsed_uniformShare]
    norm_num
  exact adamWRRun_batchEnd_last c 1 2 1 (uniformShare 1) 2 g 2 (by norm_num) hfill
    (by norm_num) s

/-- The sampling point changes the trajectory: with unit rate, zero betas, unit epsilon, zero
supplied vectors, `lambda_norm = 1`, `b = 2`, `B = 1` (one batch pass in the period `2`, so the
decay is `1`), the two-iteration run moves the parameter `1` to `1/2` with batch-end sampling and
to `0` with batch-start sampling. -/
theorem adamWRRun_sampling_matters :
    (adamWRRun ⟨1, 0, 0, 1, 0⟩ 1 2 1 SamplingPoint.batchEnd (uniformShare 1) 2 (fun _ => fun _ => 0)
        2 (initialAdamState (fun _ : Fin 1 => 1))).param 0 = 1 / 2 ∧
      (adamWRRun ⟨1, 0, 0, 1, 0⟩ 1 2 1 SamplingPoint.batchStart (uniformShare 1) 2
        (fun _ => fun _ => 0) 2 (initialAdamState (fun _ : Fin 1 => 1))).param 0 = 0 := by
  have hdecay : normalizedDecay 1 2 1 2 = 1 :=
    normalizedDecay_one_batch_pass 1 2 1 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hE0 : sampledTcur SamplingPoint.batchEnd (uniformShare 1) 0 = 1 := by
    rw [sampledTcur_batchEnd, elapsed_uniformShare]
    norm_num
  have hE1 : sampledTcur SamplingPoint.batchEnd (uniformShare 1) 1 = 2 := by
    rw [sampledTcur_batchEnd, elapsed_uniformShare]
    norm_num
  have hS0 : sampledTcur SamplingPoint.batchStart (uniformShare 1) 0 = 0 := by
    rw [sampledTcur_batchStart, elapsed_zero]
  have hS1 : sampledTcur SamplingPoint.batchStart (uniformShare 1) 1 = 1 := by
    rw [sampledTcur_batchStart, elapsed_uniformShare]
    norm_num
  have hm1 : cosineAnnealing 0 1 1 2 = 1 / 2 := by
    rw [cosineAnnealing_zero_one]
    exact Checks.cosineMultiplier_half
  have hm2 : cosineAnnealing 0 1 2 2 = 0 := cosineAnnealing_end 0 1 2 two_ne_zero
  have hm0 : cosineAnnealing 0 1 0 2 = 1 := cosineAnnealing_start 0 1 2
  constructor
  · rw [adamWRRun_succ, adamWRRun_succ, adamWRRun_zero, hE0, hE1]
    simp only [adamWRStep, hdecay, hm1, hm2]
    norm_num [adamWStep, adamStep, initialAdamState, firstMomentUpdate, secondMomentUpdate,
      adamDirection, biasCorrect]
  · rw [adamWRRun_succ, adamWRRun_succ, adamWRRun_zero, hS0, hS1]
    simp only [adamWRStep, hdecay, hm1, hm0]
    norm_num [adamWStep, adamStep, initialAdamState, firstMomentUpdate, secondMomentUpdate,
      adamDirection, biasCorrect]

/-- Appendix C with one iteration per epoch: run `i` has `100 * 2^i` iterations, and run 4 starts
after `1500 = S_4` iterations. -/
theorem appendixC_runStart :
    runStart (fun i => 100 * 2 ^ i) 4 = 1500 ∧
      (runStart (fun i => 100 * 2 ^ i) 4 : ℝ) = boundary 100 2 4 * (1 : ℕ) := by
  refine ⟨by norm_num [runStart, Finset.sum_range_succ], ?_⟩
  exact runStart_eq_boundary 100 2 1 (fun i => 100 * 2 ^ i)
    (fun j => by push_cast; unfold period; ring) 4

/-- Warm restarts in a two-run AdamWR schedule (`T_0 = 1`, `T_mult = 2`, one iteration per epoch,
batch-end sampling): run 0 is one iteration at `T_cur = T_0`, which leaves the parameter unchanged,
and after both runs the step counter has advanced by `1 + 2`. -/
theorem adamWRRuns_instance (c : AdamConfig) (g : ℕ → Vec 1) (s : AdamState 1) :
    (adamWRRuns c 1 2 1 SamplingPoint.batchEnd (uniformShare 1) (period 1 2) (fun i => 2 ^ i) g 1
        s).param = s.param ∧
      (adamWRRuns c 1 2 1 SamplingPoint.batchEnd (uniformShare 1) (period 1 2) (fun i => 2 ^ i) g 2
        s).step = s.step + 3 := by
  constructor
  · have hfill : elapsed (fun k => uniformShare 1 (runStart (fun i => 2 ^ i) 0 + k)) 1 =
        period 1 2 0 := by
      show elapsed (uniformShare 1) 1 = period 1 2 0
      rw [elapsed_uniformShare]
      norm_num [period]
    exact adamWRRun_batchEnd_last c 1 2 1 (fun k => uniformShare 1 (runStart (fun i => 2 ^ i) 0 + k))
      (period 1 2 0) (fun k => g (runStart (fun i => 2 ^ i) 0 + k)) 1 one_pos hfill
      (by norm_num [period]) s
  · rw [adamWRRuns_step]
    norm_num [runStart, Finset.sum_range_succ]

/-- A one-iteration SGDWR run with batch-end sampling (`T_i = 1`, one iteration per epoch): the
iteration evaluates `T_cur = 1` and applies only the momentum term. -/
theorem sgdWRRun_instance :
    (sgdWRRun 1 (1 / 2) 1 1 1 1 SamplingPoint.batchEnd (uniformShare 1) 1 (fun _ _ => 5) 1
        ⟨fun _ : Fin 1 => 1, fun _ => 1⟩).param 0 = 1 / 2 := by
  have hfill : elapsed (uniformShare 1) 1 = 1 := by
    rw [elapsed_uniformShare]
    norm_num
  rw [sgdWRRun_batchEnd_last 1 (1 / 2) 1 1 1 1 (uniformShare 1) 1 (fun _ _ => 5) 1 one_pos hfill
    one_ne_zero]
  norm_num [sgdWRRun_zero]

/-- The chained SGDWR runs with the normalization period equal to the current period: run 0 of the
schedule `T_0 = 1`, `T_mult = 2` is one iteration at `T_cur = T_0`, which applies only the
momentum term. -/
theorem sgdWRRuns_instance :
    (sgdWRRuns 1 (1 / 2) 1 1 1 (period 1 2) SamplingPoint.batchEnd (uniformShare 1) (period 1 2)
        (fun i => 2 ^ i) (fun _ _ => 5) 1 ⟨fun _ : Fin 1 => 1, fun _ => 1⟩).param 0 = 1 / 2 := by
  have hfill : elapsed (fun k => uniformShare 1 (runStart (fun i => 2 ^ i) 0 + k)) 1 =
      period 1 2 0 := by
    show elapsed (uniformShare 1) 1 = period 1 2 0
    rw [elapsed_uniformShare]
    norm_num [period]
  have h : (sgdWRRuns 1 (1 / 2) 1 1 1 (period 1 2) SamplingPoint.batchEnd (uniformShare 1)
      (period 1 2) (fun i => 2 ^ i) (fun _ _ => 5) 1 ⟨fun _ : Fin 1 => 1, fun _ => 1⟩).param =
      fun i => (fun _ : Fin 1 => (1 : ℝ)) i - 1 / 2 * (fun _ : Fin 1 => (1 : ℝ)) i :=
    sgdWRRun_batchEnd_last 1 (1 / 2) 1 1 1 (period 1 2 0)
      (fun k => uniformShare 1 (runStart (fun i => 2 ^ i) 0 + k)) (period 1 2 0)
      (fun k => (fun _ _ => (5 : ℝ)) (runStart (fun i => 2 ^ i) 0 + k)) 1 one_pos hfill
      (by norm_num [period]) ⟨fun _ : Fin 1 => 1, fun _ => 1⟩
  rw [h]
  norm_num

/-- In SGDWR the last batch-end iteration still applies the momentum term: with `beta = 1/2` and
momentum `1`, the parameter moves from `1` to `1/2` although Eq. (15) is `0` there. -/
theorem sgdWR_last_step_momentum :
    (sgdWRStep 1 (1 / 2) 1 1 1 1 1 1 ⟨fun _ : Fin 1 => 1, fun _ => 1⟩ (fun _ => 5)).param 0 =
      1 / 2 := by
  have h := (sgdWRStep_at_phase_end 1 (1 / 2) 1 1 1 1 1 one_ne_zero
    ⟨fun _ : Fin 1 => 1, fun _ => 1⟩ (fun _ => 5)).2
  rw [h]
  norm_num

/-- The batch-end multiplier of the last iteration of run 1 in Appendix C (one iteration per
epoch, 200 iterations) is the epoch-indexed schedule at epoch 300, which is `0`. -/
theorem appendixC_batchEnd_last_of_run_one :
    cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchEnd (uniformShare 1) 199) (period 100 2 1) =
      epochSchedule 0 1 100 2 300 ∧ epochSchedule 0 1 100 2 300 = 0 := by
  have hfill : elapsed (uniformShare 1) 200 = period 100 2 1 := by
    rw [elapsed_uniformShare]
    norm_num [period]
  have hconn := batchEnd_eq_epochSchedule 0 1 100 2 (by norm_num) (by norm_num) (uniformShare 1)
    (uniformShare_pos 1 (by norm_num)) 1 200 hfill (show 199 < 200 by norm_num)
  have htime : boundary 100 2 1 + sampledTcur SamplingPoint.batchEnd (uniformShare 1) 199 = 300 := by
    rw [boundary_one, sampledTcur_batchEnd, elapsed_uniformShare]
    norm_num
  rw [htime] at hconn
  exact ⟨hconn, appendixC_instance.1.2.2.2.2.2.1⟩

/-- Appendix C with one iteration per epoch (`K i = 100 * 2^i`): global iteration 99, the last of
run 0, is batch-end sampled at epoch 100, where the epoch-indexed schedule is `0`; global iteration
100, the first of run 1, is batch-start sampled at epoch 100, where the left-closed schedule is
`1`. -/
theorem appendixC_global_epochs :
    cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchEnd (uniformShare 1) 99) (period 100 2 0) =
        epochSchedule 0 1 100 2 100 ∧
      cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchStart (uniformShare 1) 0)
          (period 100 2 1) = epochScheduleLeftClosed 0 1 100 2 100 ∧
      epochSchedule 0 1 100 2 100 = 0 ∧ epochScheduleLeftClosed 0 1 100 2 100 = 1 := by
  have hE := batchEnd_global_epoch 0 1 100 2 (by norm_num) (by norm_num) 1 (by norm_num)
    (fun i => 100 * 2 ^ i) (fun j => by push_cast; unfold period; ring) 0 99 (by norm_num)
  have hS := batchStart_global_epoch 0 1 100 2 (by norm_num) (by norm_num) 1 (by norm_num)
    (fun i => 100 * 2 ^ i) (fun j => by push_cast; unfold period; ring) 1 0 (by norm_num)
  norm_num [runStart] at hE hS
  exact ⟨hE, hS, appendixC_instance.1.2.2.2.2.1, leftClosed_at_100.2⟩

end RecurrenceChecks
end PaperSchedule
end AdamW
