import AdamW.PaperScheduleRecurrence

/-! Iteration-level reading of the paper's schedule, in exact real arithmetic. Within a run,
`T_cur` accounts for the epochs performed since the last restart and is updated at each batch
iteration (TeX 933). The paper fixes neither the point of a batch interval at which `T_cur` is
evaluated nor the epoch share of a short final batch; both are explicit parameters here: a
`SamplingPoint` (the end or the start of the batch interval) and a share function giving the
epochs advanced by each iteration. Iterated AdamWR (TeX 948 with footnote 2, TeX 881) and SGDWR
(TeX 950) are built from the per-step compositions `adamWRStep` and `sgdWRStep`. Source execution,
floating-point behavior and empirical effect are not addressed. -/

noncomputable section

namespace AdamW
namespace PaperSchedule

/-! ### Sampling point and epoch shares -/

/-- The point of a batch interval at which `T_cur` is evaluated: its end, after the iteration's
share of an epoch has been counted, or its start. -/
inductive SamplingPoint where
  | batchEnd
  | batchStart

/-- Epochs performed after the first `k` iterations of a run whose iteration `j` advances `T_cur`
by `share j` epochs. -/
def elapsed (share : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, share j

/-- `T_cur` used at iteration `k` (counted from `0`) of a run. -/
def sampledTcur : SamplingPoint → (ℕ → ℝ) → ℕ → ℝ
  | .batchEnd, share, k => elapsed share (k + 1)
  | .batchStart, share, k => elapsed share k

theorem sampledTcur_batchEnd (share : ℕ → ℝ) (k : ℕ) :
    sampledTcur SamplingPoint.batchEnd share k = elapsed share (k + 1) := rfl

theorem sampledTcur_batchStart (share : ℕ → ℝ) (k : ℕ) :
    sampledTcur SamplingPoint.batchStart share k = elapsed share k := rfl

theorem elapsed_zero (share : ℕ → ℝ) : elapsed share 0 = 0 :=
  Finset.sum_range_zero _

theorem elapsed_succ (share : ℕ → ℝ) (k : ℕ) :
    elapsed share (k + 1) = elapsed share k + share k :=
  Finset.sum_range_succ _ _

/-- With positive shares the elapsed epochs strictly increase. -/
theorem elapsed_strictMono (share : ℕ → ℝ) (hpos : ∀ k, 0 < share k) :
    StrictMono (elapsed share) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [elapsed_succ]
  linarith [hpos k]

/-- Each of the `N` iterations of an epoch advances `T_cur` by `1 / N` epoch. -/
def uniformShare (N : ℕ) : ℕ → ℝ := fun _ => 1 / (N : ℝ)

theorem uniformShare_pos (N : ℕ) (hN : 0 < N) (k : ℕ) : 0 < uniformShare N k :=
  one_div_pos.mpr (Nat.cast_pos.mpr hN)

theorem elapsed_uniformShare (N k : ℕ) : elapsed (uniformShare N) k = (k : ℝ) / N := by
  simp only [elapsed, uniformShare, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one_div]

/-- Sample-fraction share: an epoch of `B` training points read in batches of `b` has
`batchCount B b` iterations, and each iteration advances `T_cur` by its number of points divided
by `B`. The possibly short final batch of each epoch advances it by `lastBatchSize B b / B`.
Iterations are counted from the start of an epoch (in `adamWRRuns`, from the start of training),
so `k % batchCount B b` is the position of iteration `k` within its epoch. -/
def sampleShare (B b : ℕ) (k : ℕ) : ℝ :=
  if k % ScheduleProperties.batchCount B b + 1 = ScheduleProperties.batchCount B b then
    (ScheduleProperties.lastBatchSize B b : ℝ) / B
  else (b : ℝ) / B

/-- The sample-fraction shares of one epoch add up to one epoch. -/
theorem sampleShare_epoch (B b : ℕ) (hB : 0 < B) (hb : 0 < b) :
    elapsed (sampleShare B b) (ScheduleProperties.batchCount B b) = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, ScheduleProperties.batchCount B b = m + 1 :=
    ⟨ScheduleProperties.batchCount B b - 1,
      (Nat.sub_add_cancel (ScheduleProperties.batchCount_pos B b hB hb)).symm⟩
  have hfull : ∀ k ∈ Finset.range m, sampleShare B b k = (b : ℝ) / B := by
    intro k hk
    have hk' : k < m := Finset.mem_range.mp hk
    have hc : ¬ (k % ScheduleProperties.batchCount B b + 1 = ScheduleProperties.batchCount B b) := by
      rw [hm, Nat.mod_eq_of_lt (show k < m + 1 by omega)]
      omega
    unfold sampleShare
    rw [ite_eq_right hc]
  have hlast : sampleShare B b m = (ScheduleProperties.lastBatchSize B b : ℝ) / B := by
    have hc : m % ScheduleProperties.batchCount B b + 1 = ScheduleProperties.batchCount B b := by
      rw [hm, Nat.mod_eq_of_lt (show m < m + 1 by omega)]
    unfold sampleShare
    rw [ite_eq_left hc]
  have hlt : b * m < B := by
    by_contra hcon
    have hle := (ScheduleProperties.batchCount_le_iff B b m hb).mpr (not_lt.mp hcon)
    omega
  have hsize : (ScheduleProperties.lastBatchSize B b : ℝ) = (B : ℝ) - b * m := by
    unfold ScheduleProperties.lastBatchSize
    rw [hm, Nat.add_sub_cancel, Nat.cast_sub hlt.le, Nat.cast_mul]
  have hBR : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  unfold elapsed
  rw [hm, Finset.sum_range_succ, Finset.sum_congr rfl hfull, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, hlast, hsize, mul_div_assoc', ← add_div, div_eq_one_iff_eq hBR]
  ring

/-- The sample-fraction share repeats with every epoch of `batchCount B b` iterations. -/
theorem sampleShare_periodic (B b m k : ℕ) :
    sampleShare B b (m * ScheduleProperties.batchCount B b + k) = sampleShare B b k := by
  unfold sampleShare
  rw [Nat.add_comm (m * ScheduleProperties.batchCount B b) k, Nat.add_mul_mod_self_right]

/-- After `m` whole epochs of iterations the sample-fraction shares have advanced `T_cur` by
exactly `m` epochs, short final batches included. -/
theorem elapsed_sampleShare_epochs (B b : ℕ) (hB : 0 < B) (hb : 0 < b) (m : ℕ) :
    elapsed (sampleShare B b) (m * ScheduleProperties.batchCount B b) = m := by
  induction m with
  | zero => rw [Nat.zero_mul, elapsed_zero, Nat.cast_zero]
  | succ m ih =>
      have h1 := sampleShare_epoch B b hB hb
      unfold elapsed at ih h1 ⊢
      rw [add_mul, one_mul, Finset.sum_range_add, ih]
      have hper : ∀ x ∈ Finset.range (ScheduleProperties.batchCount B b),
          sampleShare B b (m * ScheduleProperties.batchCount B b + x) = sampleShare B b x :=
        fun x _ => sampleShare_periodic B b m x
      rw [Finset.sum_congr rfl hper, h1, Nat.cast_succ]

/-- Without a short final batch (`b ∣ B`) the sample-fraction share is the uniform share with
`N = batchCount B b` iterations per epoch. -/
theorem sampleShare_of_dvd (B b : ℕ) (hB : 0 < B) (hb : 0 < b) (hdvd : b ∣ B) :
    sampleShare B b = uniformShare (ScheduleProperties.batchCount B b) := by
  funext k
  have hlast : ScheduleProperties.lastBatchSize B b = b :=
    (ScheduleProperties.lastBatchSize_eq_batchSize_iff_dvd B b hB hb).mpr hdvd
  have hcount : (ScheduleProperties.batchCount B b : ℝ) = (B : ℝ) / b :=
    (ScheduleProperties.batchCount_eq_quotient_iff_dvd B b hb).mpr hdvd
  simp only [sampleShare, uniformShare, hlast, ite_self, hcount, one_div_div]

/-! ### Neither sampling point evaluates both endpoints of a run -/

/-- In a run whose iterations all advance `T_cur`, batch-end sampling never evaluates `T_cur = 0`,
and batch-start sampling never evaluates `T_cur` equal to the epochs of the whole run. So no run
evaluates both endpoints, under either sampling point. -/
theorem sampled_not_both_ends (p : SamplingPoint) (share : ℕ → ℝ) (hpos : ∀ k, 0 < share k)
    (K : ℕ) :
    ¬ ((∃ k, k < K ∧ sampledTcur p share k = 0) ∧
      (∃ k, k < K ∧ sampledTcur p share k = elapsed share K)) := by
  have hmono := elapsed_strictMono share hpos
  rintro ⟨⟨j, _, h0⟩, ⟨k, hk, h1⟩⟩
  cases p with
  | batchEnd =>
      rw [sampledTcur_batchEnd] at h0
      have hlt := hmono (show 0 < j + 1 by omega)
      rw [elapsed_zero] at hlt
      linarith
  | batchStart =>
      rw [sampledTcur_batchStart] at h1
      have hlt := hmono hk
      linarith

/-- A run of exactly `K = T_i N` iterations with `N` iterations per epoch cannot evaluate both
`T_cur = 0` and `T_cur = T_i`, under either sampling point. -/
theorem uniform_not_both_ends (p : SamplingPoint) (N K : ℕ) (hN : 0 < N) (Ti : ℝ)
    (hK : (K : ℝ) = Ti * N) :
    ¬ ((∃ k, k < K ∧ sampledTcur p (uniformShare N) k = 0) ∧
      (∃ k, k < K ∧ sampledTcur p (uniformShare N) k = Ti)) := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hTi : Ti = elapsed (uniformShare N) K := by
    rw [elapsed_uniformShare, hK, mul_div_cancel_right₀ _ hNR]
  rw [hTi]
  exact sampled_not_both_ends p (uniformShare N) (uniformShare_pos N hN) K

/-- The same for any sample times advancing by `1 / N` from an arbitrary offset: if `x0 + j₁ / N`
is `0`, then no `x0 + j₂ / N` with `j₂ < K` is `K / N`. -/
theorem progression_not_both_ends (N K : ℕ) (hN : 0 < N) (x0 : ℝ) {j₁ j₂ : ℕ} (hj₂ : j₂ < K)
    (hstart : x0 + j₁ / N = 0) (hend : x0 + j₂ / N = K / N) : False := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hj₂R : (j₂ : ℝ) < K := by exact_mod_cast hj₂
  have hj₁R : (0 : ℝ) ≤ j₁ := Nat.cast_nonneg _
  have hdiff : ((j₂ : ℝ) - j₁) / N = K / N := by
    rw [sub_div]
    linarith
  have hk : (j₂ : ℝ) - j₁ = K := (div_left_inj' hNR.ne').mp hdiff
  linarith

/-- Batch-end sampling in a run filled by its iterations (`elapsed share K = Ti`): the last
iteration uses Eq. (15) at `T_cur = Ti`, which is `0`, and every iteration uses a value below `1`. -/
theorem batchEnd_multiplier (share : ℕ → ℝ) (hpos : ∀ k, 0 < share k) (K : ℕ) (hK : 0 < K)
    (Ti : ℝ) (hfill : elapsed share K = Ti) :
    cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchEnd share (K - 1)) Ti = 0 ∧
      ∀ k, k < K → cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchEnd share k) Ti < 1 := by
  have hmono := elapsed_strictMono share hpos
  have hTi : 0 < Ti := by
    have h := hmono hK
    rw [elapsed_zero] at h
    linarith
  refine ⟨?_, fun k hk => ?_⟩
  · rw [sampledTcur_batchEnd, Nat.sub_add_cancel (show 1 ≤ K by omega), hfill]
    exact cosineAnnealing_end 0 1 Ti hTi.ne'
  · rw [sampledTcur_batchEnd]
    have h0 : 0 < elapsed share (k + 1) := by
      have h := hmono (show 0 < k + 1 by omega)
      rwa [elapsed_zero] at h
    have h1 : elapsed share (k + 1) ≤ Ti := by
      rw [← hfill]
      exact hmono.monotone (show k + 1 ≤ K by omega)
    have hlt : cosineAnnealing 0 1 (elapsed share (k + 1)) Ti < cosineAnnealing 0 1 0 Ti :=
      cosineAnnealing_strictAntiOn 0 1 Ti zero_lt_one hTi ⟨le_rfl, hTi.le⟩ ⟨h0.le, h1⟩ h0
    rw [cosineAnnealing_start] at hlt
    exact hlt

/-- Batch-start sampling in a run filled by its iterations: the first iteration uses Eq. (15) at
`T_cur = 0`, which is `1`, and every iteration uses a positive value. -/
theorem batchStart_multiplier (share : ℕ → ℝ) (hpos : ∀ k, 0 < share k) (K : ℕ) (Ti : ℝ)
    (hfill : elapsed share K = Ti) :
    cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchStart share 0) Ti = 1 ∧
      ∀ k, k < K → 0 < cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchStart share k) Ti := by
  have hmono := elapsed_strictMono share hpos
  refine ⟨?_, fun k hk => ?_⟩
  · rw [sampledTcur_batchStart, elapsed_zero]
    exact cosineAnnealing_start 0 1 Ti
  · rw [sampledTcur_batchStart]
    have h0 : 0 ≤ elapsed share k := by
      have h := hmono.monotone (Nat.zero_le k)
      rwa [elapsed_zero] at h
    have h1 : elapsed share k < Ti := by
      rw [← hfill]
      exact hmono hk
    have hTi : 0 < Ti := lt_of_le_of_lt h0 h1
    rw [cosineAnnealing_zero_one]
    exact ScheduleRun.cosineMultiplier_pos_of_phase_lt_one _ (div_nonneg h0 hTi.le)
      ((div_lt_one hTi).mpr h1)

/-! ### The two sampling points and the two epoch assignments -/

/-- Batch-end sampling of run `i` evaluates the epoch-indexed schedule of Appendix C
(`epochSchedule`) at the end of each batch interval, when the iterations fill the period. -/
theorem batchEnd_eq_epochSchedule (etaMin etaMax T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult)
    (share : ℕ → ℝ) (hpos : ∀ k, 0 < share k) (i K : ℕ)
    (hfill : elapsed share K = period T0 Tmult i) {k : ℕ} (hk : k < K) :
    cosineAnnealing etaMin etaMax (sampledTcur SamplingPoint.batchEnd share k) (period T0 Tmult i) =
      epochSchedule etaMin etaMax T0 Tmult
        (boundary T0 Tmult i + sampledTcur SamplingPoint.batchEnd share k) := by
  have hmono := elapsed_strictMono share hpos
  have h0 : 0 < elapsed share (k + 1) := by
    have h := hmono (show 0 < k + 1 by omega)
    rwa [elapsed_zero] at h
  have h1 : elapsed share (k + 1) ≤ period T0 Tmult i := by
    rw [← hfill]
    exact hmono.monotone (show k + 1 ≤ K by omega)
  have hs := boundary_succ T0 Tmult i
  have hrun : InRun T0 Tmult i (boundary T0 Tmult i + sampledTcur SamplingPoint.batchEnd share k) := by
    rw [sampledTcur_batchEnd]
    exact ⟨by linarith, by linarith⟩
  rw [epochSchedule_of_inRun etaMin etaMax T0 Tmult hT hm hrun, add_sub_cancel_left]

/-- Batch-start sampling of run `i` evaluates the left-closed epoch schedule at the start of each
batch interval, when the iterations fill the period. -/
theorem batchStart_eq_epochScheduleLeftClosed (etaMin etaMax T0 Tmult : ℝ) (hT : 0 < T0)
    (hm : 0 < Tmult) (share : ℕ → ℝ) (hpos : ∀ k, 0 < share k) (i K : ℕ)
    (hfill : elapsed share K = period T0 Tmult i) {k : ℕ} (hk : k < K) :
    cosineAnnealing etaMin etaMax (sampledTcur SamplingPoint.batchStart share k) (period T0 Tmult i) =
      epochScheduleLeftClosed etaMin etaMax T0 Tmult
        (boundary T0 Tmult i + sampledTcur SamplingPoint.batchStart share k) := by
  have hmono := elapsed_strictMono share hpos
  have h0 : 0 ≤ elapsed share k := by
    have h := hmono.monotone (Nat.zero_le k)
    rwa [elapsed_zero] at h
  have h1 : elapsed share k < period T0 Tmult i := by
    rw [← hfill]
    exact hmono hk
  have hs := boundary_succ T0 Tmult i
  have hrun : InRunLeftClosed T0 Tmult i
      (boundary T0 Tmult i + sampledTcur SamplingPoint.batchStart share k) := by
    rw [sampledTcur_batchStart]
    exact ⟨by linarith, by linarith⟩
  rw [epochScheduleLeftClosed_of_inRun etaMin etaMax T0 Tmult hT hm hrun, add_sub_cancel_left]

/-! ### The exact-real source model samples at the batch end in run 0 and at the batch start
in later runs -/

/-- The exact-real model `ScheduleRun` (with `N` iterations per epoch, natural `T0` and `m`) uses
batch-end sampling in run `0` (`first_cycle_eq15`) and batch-start sampling in every later run
(`later_cycle_eq15`). -/
theorem source_model_mixed_sampling (N T0 m : ℕ) (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) :
    (∀ k, k < T0 * N →
      ScheduleRun.returnedMultiplier N T0 m (k + 1) =
        cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchEnd (uniformShare N) k) T0) ∧
    (∀ i k, 0 < i → k < ScheduleRun.cycleLength T0 m i * N →
      ScheduleRun.returnedMultiplier N T0 m (ScheduleRun.boundary T0 m i * N + 1 + k) =
        cosineAnnealing 0 1 (sampledTcur SamplingPoint.batchStart (uniformShare N) k)
          (ScheduleRun.cycleLength T0 m i)) := by
  refine ⟨fun k hk => ?_, fun i k hi hk => ?_⟩
  · rw [first_cycle_eq15 N T0 m (k + 1) hN hT (by omega) (by omega), sampledTcur_batchEnd,
      elapsed_uniformShare]
  · rw [later_cycle_eq15 N T0 m i k hN hT hm hi hk, sampledTcur_batchStart, elapsed_uniformShare]

/-! ### Iterated AdamWR and SGDWR -/

/-- AdamWR over the first `k` iterations of one run (TeX 948 with footnote 2, TeX 881): iteration
`j` is the per-step composition `adamWRStep` with `T_cur = sampledTcur p share j`, the run's
period `Ti`, the decay recomputed from normalized weight decay with `T = Ti`, and the supplied
vector `g j`. -/
def adamWRRun {n : ℕ} (c : AdamConfig) (lamnorm b B : ℝ) (p : SamplingPoint) (share : ℕ → ℝ)
    (Ti : ℝ) (g : ℕ → Vec n) : ℕ → AdamState n → AdamState n
  | 0, s => s
  | k + 1, s => adamWRStep c lamnorm b B (sampledTcur p share k) Ti
      (adamWRRun c lamnorm b B p share Ti g k s) (g k)

theorem adamWRRun_zero {n : ℕ} (c : AdamConfig) (lamnorm b B : ℝ) (p : SamplingPoint)
    (share : ℕ → ℝ) (Ti : ℝ) (g : ℕ → Vec n) (s : AdamState n) :
    adamWRRun c lamnorm b B p share Ti g 0 s = s := rfl

/-- The per-step composition `adamWRStep` is the step of the run. -/
theorem adamWRRun_succ {n : ℕ} (c : AdamConfig) (lamnorm b B : ℝ) (p : SamplingPoint)
    (share : ℕ → ℝ) (Ti : ℝ) (g : ℕ → Vec n) (k : ℕ) (s : AdamState n) :
    adamWRRun c lamnorm b B p share Ti g (k + 1) s =
      adamWRStep c lamnorm b B (sampledTcur p share k) Ti
        (adamWRRun c lamnorm b B p share Ti g k s) (g k) := rfl

/-- Every iteration advances Algorithm 2's step counter `t` by one. -/
theorem adamWRRun_step {n : ℕ} (c : AdamConfig) (lamnorm b B : ℝ) (p : SamplingPoint)
    (share : ℕ → ℝ) (Ti : ℝ) (g : ℕ → Vec n) (k : ℕ) (s : AdamState n) :
    (adamWRRun c lamnorm b B p share Ti g k s).step = s.step + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [adamWRRun_succ]
      show (adamWRRun c lamnorm b B p share Ti g k s).step + 1 = s.step + (k + 1)
      rw [ih]
      omega

/-- With batch-end sampling in a run filled by its iterations, the last iteration evaluates
`T_cur = Ti` and leaves the parameter unchanged (Eq. (15) is `0` there). -/
theorem adamWRRun_batchEnd_last {n : ℕ} (c : AdamConfig) (lamnorm b B : ℝ) (share : ℕ → ℝ)
    (Ti : ℝ) (g : ℕ → Vec n) (K : ℕ) (hK : 0 < K) (hfill : elapsed share K = Ti) (hTi : Ti ≠ 0)
    (s : AdamState n) :
    (adamWRRun c lamnorm b B SamplingPoint.batchEnd share Ti g K s).param =
      (adamWRRun c lamnorm b B SamplingPoint.batchEnd share Ti g (K - 1) s).param := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [adamWRRun_succ, sampledTcur_batchEnd, hfill, Nat.add_sub_cancel]
  exact adamWRStep_at_phase_end c lamnorm b B Ti hTi _ _

/-- Normalized decay with the period `T_i` of the paper's recurrence:
`lambda_norm sqrt(b / (B T_0)) / sqrt(T_mult^i)`. -/
theorem normalizedDecay_period (lamnorm b B T0 Tmult : ℝ) (hb : 0 < b) (hB : 0 < B)
    (hT : 0 < T0) (hm : 0 < Tmult) (i : ℕ) :
    normalizedDecay lamnorm b B (period T0 Tmult i) =
      normalizedDecay lamnorm b B T0 / Real.sqrt (Tmult ^ i) :=
  ScheduleProperties.normalizedDecay_scale lamnorm b B T0 (Tmult ^ i) hb hB hT (pow_pos hm i)

/-- At a restart the recomputed decay is divided by `sqrt T_mult`. -/
theorem normalizedDecay_period_succ (lamnorm b B T0 Tmult : ℝ) (hb : 0 < b) (hB : 0 < B)
    (hT : 0 < T0) (hm : 0 < Tmult) (i : ℕ) :
    normalizedDecay lamnorm b B (period T0 Tmult (i + 1)) =
      normalizedDecay lamnorm b B (period T0 Tmult i) / Real.sqrt Tmult := by
  rw [period_succ]
  exact ScheduleProperties.normalizedDecay_scale lamnorm b B _ Tmult hb hB
    (period_pos T0 Tmult hT hm i) hm

/-- Iterations performed before run `i` when run `j` has `K j` iterations. -/
def runStart (K : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, K j

/-- Iterated AdamWR over consecutive runs: run `j` has `K j` iterations and period `Tper j`; the
shares and supplied vectors are indexed by the global iteration, and `T_cur` restarts at the first
iteration of every run. With `Tper = period T0 Tmult` the periods follow `T_{i+1} = T_i T_mult`. -/
def adamWRRuns {n : ℕ} (c : AdamConfig) (lamnorm b B : ℝ) (p : SamplingPoint) (share : ℕ → ℝ)
    (Tper : ℕ → ℝ) (K : ℕ → ℕ) (g : ℕ → Vec n) : ℕ → AdamState n → AdamState n
  | 0, s => s
  | i + 1, s => adamWRRun c lamnorm b B p (fun k => share (runStart K i + k)) (Tper i)
      (fun k => g (runStart K i + k)) (K i) (adamWRRuns c lamnorm b B p share Tper K g i s)

theorem runStart_succ (K : ℕ → ℕ) (i : ℕ) : runStart K (i + 1) = runStart K i + K i :=
  Finset.sum_range_succ _ _

/-- With `K j = T_j N` iterations in run `j`, run `i` starts after `S_i N` iterations. -/
theorem runStart_eq_boundary (T0 Tmult : ℝ) (N : ℕ) (K : ℕ → ℕ)
    (hK : ∀ j, (K j : ℝ) = period T0 Tmult j * N) (i : ℕ) :
    (runStart K i : ℝ) = boundary T0 Tmult i * N := by
  induction i with
  | zero => simp [runStart, boundary_zero]
  | succ i ih =>
      rw [runStart_succ, Nat.cast_add, ih, hK i, boundary_succ]
      ring

/-- With `N` iterations per epoch and `K j = T_j N` iterations in run `j`, batch-end sampling at
iteration `k < K i` of run `i`, global iteration `t = runStart K i + k`, evaluates the epoch-indexed
schedule of Appendix C at the epoch `(t + 1) / N`. -/
theorem batchEnd_global_epoch (etaMin etaMax T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult)
    (N : ℕ) (hN : 0 < N) (K : ℕ → ℕ) (hK : ∀ j, (K j : ℝ) = period T0 Tmult j * N) (i k : ℕ)
    (hk : k < K i) :
    cosineAnnealing etaMin etaMax (sampledTcur SamplingPoint.batchEnd (uniformShare N) k)
        (period T0 Tmult i) =
      epochSchedule etaMin etaMax T0 Tmult (((runStart K i + k + 1 : ℕ) : ℝ) / N) := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfill : elapsed (uniformShare N) (K i) = period T0 Tmult i := by
    rw [elapsed_uniformShare, hK i, mul_div_cancel_right₀ _ hNR]
  rw [batchEnd_eq_epochSchedule etaMin etaMax T0 Tmult hT hm (uniformShare N)
    (uniformShare_pos N hN) i (K i) hfill hk]
  congr 1
  rw [sampledTcur_batchEnd, elapsed_uniformShare]
  push_cast
  rw [runStart_eq_boundary T0 Tmult N K hK i, eq_div_iff hNR, add_mul, div_mul_cancel₀ _ hNR]
  ring

/-- Correspondingly, batch-start sampling evaluates the left-closed epoch schedule at the epoch
`t / N`. -/
theorem batchStart_global_epoch (etaMin etaMax T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult)
    (N : ℕ) (hN : 0 < N) (K : ℕ → ℕ) (hK : ∀ j, (K j : ℝ) = period T0 Tmult j * N) (i k : ℕ)
    (hk : k < K i) :
    cosineAnnealing etaMin etaMax (sampledTcur SamplingPoint.batchStart (uniformShare N) k)
        (period T0 Tmult i) =
      epochScheduleLeftClosed etaMin etaMax T0 Tmult (((runStart K i + k : ℕ) : ℝ) / N) := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfill : elapsed (uniformShare N) (K i) = period T0 Tmult i := by
    rw [elapsed_uniformShare, hK i, mul_div_cancel_right₀ _ hNR]
  rw [batchStart_eq_epochScheduleLeftClosed etaMin etaMax T0 Tmult hT hm (uniformShare N)
    (uniformShare_pos N hN) i (K i) hfill hk]
  congr 1
  rw [sampledTcur_batchStart, elapsed_uniformShare]
  push_cast
  rw [runStart_eq_boundary T0 Tmult N K hK i, eq_div_iff hNR, add_mul, div_mul_cancel₀ _ hNR]

theorem adamWRRuns_zero {n : ℕ} (c : AdamConfig) (lamnorm b B : ℝ) (p : SamplingPoint)
    (share : ℕ → ℝ) (Tper : ℕ → ℝ) (K : ℕ → ℕ) (g : ℕ → Vec n) (s : AdamState n) :
    adamWRRuns c lamnorm b B p share Tper K g 0 s = s := rfl

/-- Run `i + 1` starts from the state reached after the `K i` iterations of run `i`. -/
theorem adamWRRuns_succ {n : ℕ} (c : AdamConfig) (lamnorm b B : ℝ) (p : SamplingPoint)
    (share : ℕ → ℝ) (Tper : ℕ → ℝ) (K : ℕ → ℕ) (g : ℕ → Vec n) (i : ℕ) (s : AdamState n) :
    adamWRRuns c lamnorm b B p share Tper K g (i + 1) s =
      adamWRRun c lamnorm b B p (fun k => share (runStart K i + k)) (Tper i)
        (fun k => g (runStart K i + k)) (K i) (adamWRRuns c lamnorm b B p share Tper K g i s) :=
  rfl

/-- Warm restarts: the restart does not reset the Adam state. Its moments are carried over
(`adamWRRuns_succ`; TeX 925 uses the old parameter as the initial solution and retains previously
acquired information such as momentum), and Algorithm 2's step counter, used in the bias
correction, has advanced by the `runStart K i` iterations of the earlier runs: AdamWR is
Algorithm 2 with a schedule multiplier (TeX 948), and Algorithm 2 initializes its single counter
`t` once and increases it at every iteration (TeX 291, 293). -/
theorem adamWRRuns_step {n : ℕ} (c : AdamConfig) (lamnorm b B : ℝ) (p : SamplingPoint)
    (share : ℕ → ℝ) (Tper : ℕ → ℝ) (K : ℕ → ℕ) (g : ℕ → Vec n) (i : ℕ) (s : AdamState n) :
    (adamWRRuns c lamnorm b B p share Tper K g i s).step = s.step + runStart K i := by
  induction i with
  | zero => simp [adamWRRuns_zero, runStart]
  | succ i ih =>
      rw [adamWRRuns_succ, adamWRRun_step, ih, runStart_succ]
      omega

/-- SGDWR over the first `k` iterations of one run (TeX 950): iteration `j` is `sgdWRStep` with
`T_cur = sampledTcur p share j`, the run's period `Ti` and the normalization period `Tnorm`. -/
def sgdWRRun {n : ℕ} (α β lamnorm b B Tnorm : ℝ) (p : SamplingPoint) (share : ℕ → ℝ) (Ti : ℝ)
    (g : ℕ → Vec n) : ℕ → MomentumState n → MomentumState n
  | 0, s => s
  | k + 1, s => sgdWRStep α β lamnorm b B Tnorm (sampledTcur p share k) Ti
      (sgdWRRun α β lamnorm b B Tnorm p share Ti g k s) (g k)

theorem sgdWRRun_zero {n : ℕ} (α β lamnorm b B Tnorm : ℝ) (p : SamplingPoint)
    (share : ℕ → ℝ) (Ti : ℝ) (g : ℕ → Vec n) (s : MomentumState n) :
    sgdWRRun α β lamnorm b B Tnorm p share Ti g 0 s = s := rfl

/-- The per-step composition `sgdWRStep` is the step of the run. -/
theorem sgdWRRun_succ {n : ℕ} (α β lamnorm b B Tnorm : ℝ) (p : SamplingPoint)
    (share : ℕ → ℝ) (Ti : ℝ) (g : ℕ → Vec n) (k : ℕ) (s : MomentumState n) :
    sgdWRRun α β lamnorm b B Tnorm p share Ti g (k + 1) s =
      sgdWRStep α β lamnorm b B Tnorm (sampledTcur p share k) Ti
        (sgdWRRun α β lamnorm b B Tnorm p share Ti g k s) (g k) := rfl

/-- With the normalization period equal to the run's period, the step of the run is the named
specialization `sgdWRStepCurrentPeriod`. -/
theorem sgdWRRun_currentPeriod_succ {n : ℕ} (α β lamnorm b B : ℝ) (p : SamplingPoint)
    (share : ℕ → ℝ) (Ti : ℝ) (g : ℕ → Vec n) (k : ℕ) (s : MomentumState n) :
    sgdWRRun α β lamnorm b B Ti p share Ti g (k + 1) s =
      sgdWRStepCurrentPeriod α β lamnorm b B (sampledTcur p share k) Ti
        (sgdWRRun α β lamnorm b B Ti p share Ti g k s) (g k) := rfl

/-- At `T_cur = Ti` the SGDWR step neither uses the supplied vector nor decays, but the momentum
term still moves the parameter: `m <- beta m` and `theta <- theta - beta m`. -/
theorem sgdWRStep_at_phase_end {n : ℕ} (α β lamnorm b B Tnorm Ti : ℝ) (hTi : Ti ≠ 0)
    (s : MomentumState n) (g : Vec n) :
    (sgdWRStep α β lamnorm b B Tnorm Ti Ti s g).momentum = (fun i => β * s.momentum i) ∧
      (sgdWRStep α β lamnorm b B Tnorm Ti Ti s g).param =
        (fun i => s.param i - β * s.momentum i) := by
  obtain ⟨h1, h2⟩ := sgdWRStep_eq α β lamnorm b B Tnorm Ti Ti s g
  rw [cosineAnnealing_end 0 1 Ti hTi] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1]
    funext i
    ring
  · rw [h2]
    funext i
    ring

/-- With batch-end sampling in a run filled by its iterations, the last SGDWR iteration applies
only the momentum term. -/
theorem sgdWRRun_batchEnd_last {n : ℕ} (α β lamnorm b B Tnorm : ℝ) (share : ℕ → ℝ) (Ti : ℝ)
    (g : ℕ → Vec n) (K : ℕ) (hK : 0 < K) (hfill : elapsed share K = Ti) (hTi : Ti ≠ 0)
    (s : MomentumState n) :
    (sgdWRRun α β lamnorm b B Tnorm SamplingPoint.batchEnd share Ti g K s).param =
      fun i => (sgdWRRun α β lamnorm b B Tnorm SamplingPoint.batchEnd share Ti g (K - 1) s).param i -
        β * (sgdWRRun α β lamnorm b B Tnorm SamplingPoint.batchEnd share Ti g (K - 1) s).momentum i := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [sgdWRRun_succ, sampledTcur_batchEnd, hfill, Nat.add_sub_cancel]
  exact (sgdWRStep_at_phase_end α β lamnorm b B Tnorm Ti hTi _ _).2

/-- Iterated SGDWR over consecutive runs, with normalization periods `Tnorm j` explicit. The
current-period reading `T = T_i` (footnote 2 carried over from AdamWR; see
`sgdWRStepCurrentPeriod`) is `Tnorm = Tper`. -/
def sgdWRRuns {n : ℕ} (α β lamnorm b B : ℝ) (Tnorm : ℕ → ℝ) (p : SamplingPoint)
    (share : ℕ → ℝ) (Tper : ℕ → ℝ) (K : ℕ → ℕ) (g : ℕ → Vec n) :
    ℕ → MomentumState n → MomentumState n
  | 0, s => s
  | i + 1, s => sgdWRRun α β lamnorm b B (Tnorm i) p (fun k => share (runStart K i + k)) (Tper i)
      (fun k => g (runStart K i + k)) (K i) (sgdWRRuns α β lamnorm b B Tnorm p share Tper K g i s)

theorem sgdWRRuns_zero {n : ℕ} (α β lamnorm b B : ℝ) (Tnorm : ℕ → ℝ) (p : SamplingPoint)
    (share : ℕ → ℝ) (Tper : ℕ → ℝ) (K : ℕ → ℕ) (g : ℕ → Vec n) (s : MomentumState n) :
    sgdWRRuns α β lamnorm b B Tnorm p share Tper K g 0 s = s := rfl

/-- Run `i + 1` starts from the parameter and momentum reached after the `K i` iterations of run
`i`: the momentum is carried across the restart. -/
theorem sgdWRRuns_succ {n : ℕ} (α β lamnorm b B : ℝ) (Tnorm : ℕ → ℝ) (p : SamplingPoint)
    (share : ℕ → ℝ) (Tper : ℕ → ℝ) (K : ℕ → ℕ) (g : ℕ → Vec n) (i : ℕ) (s : MomentumState n) :
    sgdWRRuns α β lamnorm b B Tnorm p share Tper K g (i + 1) s =
      sgdWRRun α β lamnorm b B (Tnorm i) p (fun k => share (runStart K i + k)) (Tper i)
        (fun k => g (runStart K i + k)) (K i) (sgdWRRuns α β lamnorm b B Tnorm p share Tper K g i s) :=
  rfl

end PaperSchedule
end AdamW
