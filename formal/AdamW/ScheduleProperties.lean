import AdamW.Optimizer
import Mathlib.Algebra.Order.Floor.Div

/-! Exact-real consequences of the shared normalization and schedule definitions.
These results do not establish correspondence with Lua or floating-point execution. -/

noncomputable section

namespace AdamW
namespace ScheduleProperties

/-- The batch count with a possibly short final batch, in exact integer arithmetic. -/
def batchCount (samples batchSize : ℕ) : ℕ :=
  (samples + batchSize - 1) / batchSize

theorem batchCount_le_iff (B b k : ℕ) (hb : 0 < b) :
    batchCount B b ≤ k ↔ B ≤ b * k := by
  exact ceilDiv_le_iff_le_mul hb

/-- This ceiling is applied to exact real division, not rounded binary64 division. -/
theorem batchCount_eq_ceil (B b : ℕ) (hb : 0 < b) :
    batchCount B b = ⌈(B : ℝ) / (b : ℝ)⌉₊ := by
  apply eq_of_forall_ge_iff
  intro k
  rw [batchCount_le_iff B b k hb, Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hb)]
  simpa [mul_comm] using (Nat.cast_le (α := ℝ) (m := B) (n := b * k)).symm

theorem batchCount_pos (B b : ℕ) (hB : 0 < B) (hb : 0 < b) :
    0 < batchCount B b := by
  rw [batchCount_eq_ceil B b hb, Nat.ceil_pos]
  exact div_pos (by exact_mod_cast hB) (by exact_mod_cast hb)

theorem batchCount_bounds (B b : ℕ) (hb : 0 < b) :
    (B : ℝ) / b ≤ (batchCount B b : ℝ) ∧
      (batchCount B b : ℝ) < (B : ℝ) / b + 1 := by
  rw [batchCount_eq_ceil B b hb]
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

theorem batchCount_eq_quotient_iff_dvd (B b : ℕ) (hb : 0 < b) :
    (batchCount B b : ℝ) = (B : ℝ) / b ↔ b ∣ B := by
  constructor
  · intro h
    have he : B = b * batchCount B b := by
      have := (eq_div_iff (by exact_mod_cast (ne_of_gt hb) : (b : ℝ) ≠ 0)).mp h
      exact_mod_cast (by nlinarith [this] : (B : ℝ) = b * batchCount B b)
    exact ⟨batchCount B b, he⟩
  · rintro ⟨k, rfl⟩
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hb
    simp [batchCount_eq_ceil _ b hb, Nat.cast_mul, mul_div_cancel_left₀ _ hbR]

theorem batchCount_eq_div_add_one (B b : ℕ) (hb : 0 < b) (hshort : ¬ b ∣ B) :
    batchCount B b = B / b + 1 := by
  have hr : 0 < B % b := Nat.pos_of_ne_zero (by
    intro h
    exact hshort (Nat.dvd_of_mod_eq_zero h))
  have hrb := Nat.mod_lt B hb
  have he := Nat.mod_add_div B b
  apply le_antisymm
  · rw [batchCount_le_iff B b (B / b + 1) hb]
    nlinarith
  · have hc := (batchCount_le_iff B b (batchCount B b) hb).mp le_rfl
    by_contra h
    have hh : batchCount B b ≤ B / b := by omega
    have hm := Nat.mul_le_mul_left b hh
    omega

/-- The number of samples in the final, nonempty batch. -/
def lastBatchSize (B b : ℕ) : ℕ := B - b * (batchCount B b - 1)

theorem lastBatchSize_bounds (B b : ℕ) (hB : 0 < B) (hb : 0 < b) :
    0 < lastBatchSize B b ∧ lastBatchSize B b ≤ b := by
  have hp := batchCount_pos B b hB hb
  have hc := (batchCount_le_iff B b (batchCount B b) hb).mp le_rfl
  have hm : b * (batchCount B b - 1) < B := by
    by_contra h
    have hn := (batchCount_le_iff B b (batchCount B b - 1) hb).mpr (by omega)
    omega
  have he : b * (batchCount B b - 1) + b = b * batchCount B b := by
    simpa [Nat.mul_add] using congrArg (b * ·)
      (Nat.sub_add_cancel (by omega : 1 ≤ batchCount B b))
  dsimp [lastBatchSize]
  omega

theorem lastBatchSize_of_not_dvd (B b : ℕ) (hb : 0 < b) (hshort : ¬ b ∣ B) :
    lastBatchSize B b = B % b := by
  rw [lastBatchSize, batchCount_eq_div_add_one B b hb hshort]
  have he := Nat.mod_add_div B b
  simp only [Nat.add_sub_cancel]
  omega

theorem lastBatchSize_eq_batchSize_iff_dvd (B b : ℕ) (hB : 0 < B) (hb : 0 < b) :
    lastBatchSize B b = b ↔ b ∣ B := by
  constructor
  · intro he
    by_contra hshort
    rw [lastBatchSize_of_not_dvd B b hb hshort] at he
    have := Nat.mod_lt B hb
    omega
  · intro hdvd
    have hc := (batchCount_eq_quotient_iff_dvd B b hb).mpr hdvd
    have he : B = b * batchCount B b := by
      have := (eq_div_iff (by exact_mod_cast (ne_of_gt hb) : (b : ℝ) ≠ 0)).mp hc
      exact_mod_cast (by nlinarith [this] : (B : ℝ) = b * batchCount B b)
    have hp := batchCount_pos B b hB hb
    have hm : b * (batchCount B b - 1) + b = b * batchCount B b := by
      simpa [Nat.mul_add] using congrArg (b * ·)
        (Nat.sub_add_cancel (by omega : 1 ≤ batchCount B b))
    dsimp [lastBatchSize]
    omega

theorem lastBatchSize_lt_batchSize_iff_not_dvd (B b : ℕ) (hB : 0 < B) (hb : 0 < b) :
    lastBatchSize B b < b ↔ ¬ b ∣ B := by
  have hbound := (lastBatchSize_bounds B b hB hb).2
  have he := lastBatchSize_eq_batchSize_iff_dvd B b hB hb
  omega

theorem normalizedDecay_eq_source (lam b B T N : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hT : 0 < T) (hN : N = B / b) :
    normalizedDecay lam b B T = sourceNormalizedDecay lam N T := by
  subst N
  have hr : b / (B * T) = 1 / ((B / b) * T) := by field_simp
  unfold normalizedDecay sourceNormalizedDecay
  rw [hr, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  ring

theorem sourceNormalizedDecay_pos (lam N T : ℝ)
    (hlam : 0 < lam) (hN : 0 < N) (hT : 0 < T) :
    0 < sourceNormalizedDecay lam N T :=
  div_pos hlam (Real.sqrt_pos.mpr (mul_pos hN hT))

theorem normalizedDecay_pos (lam b B T : ℝ)
    (hlam : 0 < lam) (hb : 0 < b) (hB : 0 < B) (hT : 0 < T) :
    0 < normalizedDecay lam b B T :=
  mul_pos hlam (Real.sqrt_pos.mpr (div_pos hb (mul_pos hB hT)))

theorem normalizedDecay_ne_zero (lam b B T : ℝ)
    (hlam : lam ≠ 0) (hb : 0 < b) (hB : 0 < B) (hT : 0 < T) :
    normalizedDecay lam b B T ≠ 0 :=
  mul_ne_zero hlam (ne_of_gt (Real.sqrt_pos.mpr (div_pos hb (mul_pos hB hT))))

theorem sourceNormalizedDecay_eq_iff (lam N M T : ℝ)
    (hlam : lam ≠ 0) (hN : 0 < N) (hM : 0 < M) (hT : 0 < T) :
    sourceNormalizedDecay lam N T = sourceNormalizedDecay lam M T ↔ N = M := by
  unfold sourceNormalizedDecay
  constructor
  · intro h
    have hs : Real.sqrt (N * T) = Real.sqrt (M * T) := by
      have hc := (div_eq_div_iff
        (ne_of_gt (Real.sqrt_pos.mpr (mul_pos hN hT)))
        (ne_of_gt (Real.sqrt_pos.mpr (mul_pos hM hT)))).mp h
      exact (mul_left_cancel₀ hlam hc).symm
    have hp := (Real.sqrt_inj (le_of_lt (mul_pos hN hT))
      (le_of_lt (mul_pos hM hT))).mp hs
    exact mul_right_cancel₀ (ne_of_gt hT) hp
  · rintro rfl
    rfl

theorem batched_normalization_eq_iff_dvd (lam T : ℝ) (B b : ℕ)
    (hlam : lam ≠ 0) (hT : 0 < T) (hB : 0 < B) (hb : 0 < b) :
    sourceNormalizedDecay lam (batchCount B b) T = normalizedDecay lam b B T ↔
      b ∣ B := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  rw [normalizedDecay_eq_source lam b B T (B / b) hbR hBR hT rfl,
    sourceNormalizedDecay_eq_iff lam (batchCount B b) (B / b) T hlam
      (by exact_mod_cast batchCount_pos B b hB hb) (div_pos hBR hbR) hT]
  exact batchCount_eq_quotient_iff_dvd B b hb

/-- Changing the positive period by a positive factor divides the coefficient
by the square root of that factor. No condition on the sign of `lam` is needed. -/
theorem sourceNormalizedDecay_scale (lam N T m : ℝ)
    (hN : 0 < N) (hT : 0 < T) (_hm : 0 < m) :
    sourceNormalizedDecay lam N (T * m) = sourceNormalizedDecay lam N T / Real.sqrt m := by
  unfold sourceNormalizedDecay
  rw [← mul_assoc, Real.sqrt_mul (le_of_lt (mul_pos hN hT))]
  exact div_mul_eq_div_div _ _ _

theorem normalizedDecay_scale (lam b B T m : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hT : 0 < T) (hm : 0 < m) :
    normalizedDecay lam b B (T * m) = normalizedDecay lam b B T / Real.sqrt m := by
  rw [normalizedDecay_eq_source lam b B (T * m) (B / b) hb hB (mul_pos hT hm) rfl,
    normalizedDecay_eq_source lam b B T (B / b) hb hB hT rfl]
  exact sourceNormalizedDecay_scale lam (B / b) T m (div_pos hB hb) hT hm

/-- Exact coefficient ratio for arbitrary positive batch counts. -/
theorem normalization_ratio (lam b B T N : ℝ)
    (hlam : lam ≠ 0) (hb : 0 < b) (hB : 0 < B) (hT : 0 < T) (hN : 0 < N) :
    sourceNormalizedDecay lam N T / normalizedDecay lam b B T =
      Real.sqrt (B / (b * N)) := by
  rw [normalizedDecay_eq_source lam b B T (B / b) hb hB hT rfl]
  unfold sourceNormalizedDecay
  have hn := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hN hT))
  have hb' := ne_of_gt (Real.sqrt_pos.mpr (mul_pos (div_pos hB hb) hT))
  calc
    (lam / Real.sqrt (N * T)) / (lam / Real.sqrt (B / b * T)) =
        Real.sqrt (B / b * T) / Real.sqrt (N * T) := by field_simp
    _ = Real.sqrt ((B / b * T) / (N * T)) :=
      (Real.sqrt_div (le_of_lt (mul_pos (div_pos hB hb) hT)) _).symm
    _ = Real.sqrt (B / (b * N)) := by congr 1; field_simp

theorem batched_normalization_ratio (lam T : ℝ) (B b : ℕ)
    (hlam : lam ≠ 0) (hT : 0 < T) (hB : 0 < B) (hb : 0 < b) :
    sourceNormalizedDecay lam (batchCount B b) T / normalizedDecay lam b B T =
      Real.sqrt ((B : ℝ) / ((b : ℝ) * batchCount B b)) :=
  normalization_ratio lam b B T (batchCount B b) hlam (by exact_mod_cast hb)
    (by exact_mod_cast hB) hT (by exact_mod_cast batchCount_pos B b hB hb)

/-- The partial-batch discrepancy is controlled by at most one additional batch.
The ratio is independent of the nonzero coefficient's sign and the positive period. -/
theorem batched_normalization_ratio_bounds (lam T : ℝ) (B b : ℕ)
    (hlam : lam ≠ 0) (hT : 0 < T) (hB : 0 < B) (hb : 0 < b) :
    Real.sqrt ((B : ℝ) / ((B : ℝ) + b)) <
      sourceNormalizedDecay lam (batchCount B b) T / normalizedDecay lam b B T ∧
    sourceNormalizedDecay lam (batchCount B b) T / normalizedDecay lam b B T ≤ 1 := by
  rw [batched_normalization_ratio lam T B b hlam hT hB hb]
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcR : (0 : ℝ) < batchCount B b := by exact_mod_cast batchCount_pos B b hB hb
  have hcb := batchCount_bounds B b hb
  have hlow : (B : ℝ) ≤ (b : ℝ) * batchCount B b := by
    have := (div_le_iff₀ hbR).mp hcb.1
    nlinarith
  have hhigh : (b : ℝ) * batchCount B b < (B : ℝ) + b := by
    have := mul_lt_mul_of_pos_left hcb.2 hbR
    field_simp at this
    nlinarith
  constructor
  · apply Real.sqrt_lt_sqrt (div_nonneg hBR.le (add_pos hBR hbR).le)
    exact div_lt_div_of_pos_left hBR (mul_pos hbR hcR) hhigh
  · rw [Real.sqrt_le_one]
    exact (div_le_one (mul_pos hbR hcR)).mpr hlow

theorem batched_normalization_le (lam T : ℝ) (B b : ℕ)
    (hlam : 0 ≤ lam) (hT : 0 < T) (hB : 0 < B) (hb : 0 < b) :
    sourceNormalizedDecay lam (batchCount B b) T ≤ normalizedDecay lam b B T := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  rw [normalizedDecay_eq_source lam b B T (B / b) hbR hBR hT rfl]
  apply div_le_div_of_nonneg_left hlam
    (Real.sqrt_pos.mpr (mul_pos (div_pos hBR hbR) hT))
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (batchCount_bounds B b hb).1 hT.le)

theorem batched_normalization_lt (lam T : ℝ) (B b : ℕ)
    (hlam : 0 < lam) (hT : 0 < T) (hB : 0 < B) (hb : 0 < b)
    (hshort : ¬ b ∣ B) :
    sourceNormalizedDecay lam (batchCount B b) T < normalizedDecay lam b B T := by
  refine lt_of_le_of_ne (batched_normalization_le lam T B b hlam.le hT hB hb) ?_
  intro he
  exact hshort ((batched_normalization_eq_iff_dvd lam T B b (ne_of_gt hlam) hT hB hb).mp he)

theorem cifar10_batching :
    batchCount 50000 128 = 391 ∧ lastBatchSize 50000 128 = 80 ∧
      (50000 : ℝ) / 128 = 3125 / 8 := by
  norm_num [batchCount, lastBatchSize]

theorem cifar10_normalization_ratio (lam T : ℝ) (hlam : lam ≠ 0) (hT : 0 < T) :
    sourceNormalizedDecay lam (batchCount 50000 128) T /
      normalizedDecay lam 128 50000 T = Real.sqrt (3125 / 3128) := by
  rw [cifar10_batching.1]
  convert normalization_ratio lam 128 50000 T 391 hlam (by norm_num)
    (by norm_num) hT (by norm_num) using 1 <;> norm_num

theorem small_batch_strict_discrepancy :
    batchCount 3 2 = 2 ∧ lastBatchSize 3 2 = 1 ∧
    sourceNormalizedDecay 1 (batchCount 3 2) 1 < normalizedDecay 1 2 3 1 := by
  refine ⟨by norm_num [batchCount], by norm_num [lastBatchSize, batchCount], ?_⟩
  exact batched_normalization_lt 1 1 3 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- The phase used in the restart test, after increment and upper clamping. -/
def advancedPhase (batches : ℝ) (s : ScheduleState) : ℝ :=
  min (s.phase + 1 / (s.epochsInCycle * batches)) 1

/-- Both conjuncts are required by the released source's restart condition. -/
def restartCondition (epoch batches : ℝ) (s : ScheduleState) : Prop :=
  1 ≤ advancedPhase batches s ∧ epoch = s.nextRestartEpoch

def ScheduleInvariant (s : ScheduleState) : Prop :=
  0 ≤ s.phase ∧ s.phase ≤ 1 ∧ 0 < s.epochsInCycle

theorem advancedPhase_bounds (batches : ℝ) (s : ScheduleState)
    (hb : 0 < batches) (hs : ScheduleInvariant s) :
    0 < advancedPhase batches s ∧ advancedPhase batches s ≤ 1 := by
  constructor
  · exact lt_min (add_pos_of_nonneg_of_pos hs.1 (one_div_pos.mpr (mul_pos hs.2.2 hb)))
      zero_lt_one
  · exact min_le_right _ _

theorem restartCondition_iff (epoch batches : ℝ) (s : ScheduleState) :
    restartCondition epoch batches s ↔
      1 ≤ s.phase + 1 / (s.epochsInCycle * batches) ∧ epoch = s.nextRestartEpoch := by
  simp [restartCondition, advancedPhase]

theorem sourceScheduleStep_restart (epoch batches m : ℝ) (s : ScheduleState)
    (h : restartCondition epoch batches s) :
    sourceScheduleStep epoch batches m s =
      ⟨0, s.epochsInCycle * m, s.nextRestartEpoch + s.epochsInCycle * m⟩ := by
  unfold restartCondition advancedPhase at h
  simp only [sourceScheduleStep, h, and_self, ↓reduceIte]

theorem sourceScheduleStep_no_restart (epoch batches m : ℝ) (s : ScheduleState)
    (h : ¬ restartCondition epoch batches s) :
    sourceScheduleStep epoch batches m s =
      ⟨advancedPhase batches s, s.epochsInCycle, s.nextRestartEpoch⟩ := by
  unfold restartCondition advancedPhase at h
  simp only [sourceScheduleStep, h, ↓reduceIte, advancedPhase]

theorem sourceScheduleStep_invariant (epoch batches m : ℝ) (s : ScheduleState)
    (hb : 0 < batches) (hm : 0 < m) (hs : ScheduleInvariant s) :
    ScheduleInvariant (sourceScheduleStep epoch batches m s) := by
  by_cases h : restartCondition epoch batches s
  · rw [sourceScheduleStep_restart epoch batches m s h]
    exact ⟨le_rfl, zero_le_one, mul_pos hs.2.2 hm⟩
  · rw [sourceScheduleStep_no_restart epoch batches m s h]
    exact ⟨(advancedPhase_bounds batches s hb hs).1.le,
      (advancedPhase_bounds batches s hb hs).2, hs.2.2⟩

theorem sourceScheduleStep_phase_zero_iff (epoch batches m : ℝ) (s : ScheduleState)
    (hb : 0 < batches) (hs : ScheduleInvariant s) :
    (sourceScheduleStep epoch batches m s).phase = 0 ↔ restartCondition epoch batches s := by
  by_cases h : restartCondition epoch batches s
  · simp [sourceScheduleStep_restart epoch batches m s h, h]
  · rw [sourceScheduleStep_no_restart epoch batches m s h]
    simp only [h, iff_false]
    exact ne_of_gt (advancedPhase_bounds batches s hb hs).1

theorem sourceScheduleStep_nextRestartEpoch_ge (epoch batches m : ℝ) (s : ScheduleState)
    (hm : 0 < m) (hT : 0 < s.epochsInCycle) :
    s.nextRestartEpoch ≤ (sourceScheduleStep epoch batches m s).nextRestartEpoch := by
  by_cases h : restartCondition epoch batches s
  · rw [sourceScheduleStep_restart epoch batches m s h]
    exact le_add_of_nonneg_right (mul_pos hT hm).le
  · rw [sourceScheduleStep_no_restart epoch batches m s h]

theorem sourceScheduleStep_nextRestartEpoch_pos (epoch batches m : ℝ) (s : ScheduleState)
    (hm : 0 < m) (hT : 0 < s.epochsInCycle) (he : 0 < s.nextRestartEpoch) :
    0 < (sourceScheduleStep epoch batches m s).nextRestartEpoch :=
  he.trans_le (sourceScheduleStep_nextRestartEpoch_ge epoch batches m s hm hT)

theorem sourceScheduleStep_restart_next (epoch batches m : ℝ) (s : ScheduleState)
    (h : restartCondition epoch batches s) (hm : 0 < m) (hT : 0 < s.epochsInCycle) :
    (sourceScheduleStep epoch batches m s).epochsInCycle = s.epochsInCycle * m ∧
      (sourceScheduleStep epoch batches m s).nextRestartEpoch = epoch + s.epochsInCycle * m ∧
      epoch < (sourceScheduleStep epoch batches m s).nextRestartEpoch := by
  rw [sourceScheduleStep_restart epoch batches m s h]
  exact ⟨rfl, by rw [h.2], by dsimp; rw [← h.2]; linarith [mul_pos hT hm]⟩

/-- At phase one, a different epoch leaves phase one and the period unchanged. -/
theorem sourceScheduleStep_phase_one_wrong_epoch (epoch batches m : ℝ) (s : ScheduleState)
    (hb : 0 < batches) (hT : 0 < s.epochsInCycle)
    (hp : s.phase = 1) (he : epoch ≠ s.nextRestartEpoch) :
    sourceScheduleStep epoch batches m s = s := by
  rw [sourceScheduleStep_no_restart epoch batches m s (fun h => he h.2)]
  have ha : advancedPhase batches s = 1 := by
    apply min_eq_right
    rw [hp]
    linarith [one_div_pos.mpr (mul_pos hT hb)]
  cases s
  simp_all

/-- Epoch equality alone cannot cause a restart before the advanced phase reaches one. -/
theorem sourceScheduleStep_before_threshold (epoch batches m : ℝ) (s : ScheduleState)
    (hp : s.phase + 1 / (s.epochsInCycle * batches) < 1) :
    sourceScheduleStep epoch batches m s =
      ⟨s.phase + 1 / (s.epochsInCycle * batches), s.epochsInCycle, s.nextRestartEpoch⟩ := by
  rw [sourceScheduleStep_no_restart epoch batches m s (by
    intro h
    exact (not_le_of_gt hp) ((restartCondition_iff epoch batches s).mp h).1)]
  change (⟨min (s.phase + 1 / (s.epochsInCycle * batches)) 1,
    s.epochsInCycle, s.nextRestartEpoch⟩ : ScheduleState) = _
  rw [min_eq_left hp.le]

/-- The source's early return, represented as an explicit Boolean-controlled wrapper.
`false` represents the literal string test `LRdec == 'false'`; this is not a parser theorem. -/
def scheduleCall (LRdec : Bool) (epoch batches m : ℝ) (s : ScheduleState) :
    ScheduleState × ℝ :=
  if LRdec then
    let s' := sourceScheduleStep epoch batches m s
    (s', cosineMultiplier s'.phase)
  else (s, 1)

theorem scheduleCall_false (epoch batches m : ℝ) (s : ScheduleState) :
    scheduleCall false epoch batches m s = (s, 1) := rfl

theorem scheduleCall_true (epoch batches m : ℝ) (s : ScheduleState) :
    scheduleCall true epoch batches m s =
      (sourceScheduleStep epoch batches m s,
        cosineMultiplier (sourceScheduleStep epoch batches m s).phase) := rfl

/-- The training caller's division by the base learning rate requires a nonzero
base, even in exact arithmetic. This does not assert any floating-point identity. -/
theorem cosine_learningRate_ratio (base phase : ℝ) (hbase : base ≠ 0) :
    ((1 / 2) * base * (1 + Real.cos (Real.pi * phase))) / base =
      cosineMultiplier phase := by
  unfold cosineMultiplier
  field_simp

theorem constant_learningRate_ratio (base : ℝ) (hbase : base ≠ 0) :
    base / base = 1 := div_self hbase

theorem scheduleCall_invariant (LRdec : Bool) (epoch batches m : ℝ) (s : ScheduleState)
    (hb : 0 < batches) (hm : 0 < m) (hs : ScheduleInvariant s) :
    ScheduleInvariant (scheduleCall LRdec epoch batches m s).1 := by
  cases LRdec
  · exact hs
  · exact sourceScheduleStep_invariant epoch batches m s hb hm hs

theorem scheduleCall_multiplier_bounds (LRdec : Bool) (epoch batches m : ℝ)
    (s : ScheduleState) :
    0 ≤ (scheduleCall LRdec epoch batches m s).2 ∧
      (scheduleCall LRdec epoch batches m s).2 ≤ 1 := by
  cases LRdec
  · exact ⟨zero_le_one, le_rfl⟩
  · exact cosineMultiplier_bounds _

theorem scheduleCall_restart_multiplier (epoch batches m : ℝ) (s : ScheduleState)
    (h : restartCondition epoch batches s) :
    (scheduleCall true epoch batches m s).2 = 1 := by
  rw [scheduleCall_true, sourceScheduleStep_restart epoch batches m s h]
  exact cosineMultiplier_zero

/-- Finite calls in the supplied order. Epochs may repeat, skip values, or disagree
with the next restart epoch; no restart hypothesis is imposed on the sequence. -/
def scheduleIterate (LRdec : Bool) (batches m : ℝ) : List ℝ → ScheduleState → ScheduleState
  | [], s => s
  | epoch :: epochs, s =>
      scheduleIterate LRdec batches m epochs (scheduleCall LRdec epoch batches m s).1

theorem scheduleIterate_invariant (LRdec : Bool) (batches m : ℝ) (epochs : List ℝ)
    (s : ScheduleState) (hb : 0 < batches) (hm : 0 < m) (hs : ScheduleInvariant s) :
    ScheduleInvariant (scheduleIterate LRdec batches m epochs s) := by
  induction epochs generalizing s with
  | nil => exact hs
  | cons epoch epochs ih =>
      exact ih _ (scheduleCall_invariant LRdec epoch batches m s hb hm hs)

theorem scheduleIterate_prefix_invariant (LRdec : Bool) (batches m : ℝ) (epochs : List ℝ)
    (s : ScheduleState) (hb : 0 < batches) (hm : 0 < m) (hs : ScheduleInvariant s)
    (k : ℕ) :
    ScheduleInvariant (scheduleIterate LRdec batches m (epochs.take k) s) :=
  scheduleIterate_invariant LRdec batches m (epochs.take k) s hb hm hs

theorem scheduleIterate_false (batches m : ℝ) (epochs : List ℝ) (s : ScheduleState) :
    scheduleIterate false batches m epochs s = s := by
  induction epochs with
  | nil => rfl
  | cons epoch epochs ih => exact ih

theorem scheduleIterate_nextRestartEpoch_ge (LRdec : Bool) (batches m : ℝ)
    (epochs : List ℝ) (s : ScheduleState)
    (hb : 0 < batches) (hm : 0 < m) (hs : ScheduleInvariant s) :
    s.nextRestartEpoch ≤ (scheduleIterate LRdec batches m epochs s).nextRestartEpoch := by
  induction epochs generalizing s with
  | nil => exact le_rfl
  | cons epoch epochs ih =>
      have hstep : s.nextRestartEpoch ≤ (scheduleCall LRdec epoch batches m s).1.nextRestartEpoch := by
        cases LRdec
        · exact le_rfl
        · exact sourceScheduleStep_nextRestartEpoch_ge epoch batches m s hm hs.2.2
      exact hstep.trans (ih _ (scheduleCall_invariant LRdec epoch batches m s hb hm hs))

theorem scheduleIterate_nextRestartEpoch_pos (LRdec : Bool) (batches m : ℝ)
    (epochs : List ℝ) (s : ScheduleState)
    (hb : 0 < batches) (hm : 0 < m) (hs : ScheduleInvariant s)
    (he : 0 < s.nextRestartEpoch) :
    0 < (scheduleIterate LRdec batches m epochs s).nextRestartEpoch :=
  he.trans_le (scheduleIterate_nextRestartEpoch_ge LRdec batches m epochs s hb hm hs)

/-- At every supplied prefix the state remains valid, and the next returned multiplier
is in `[0,1]`. The multiplier bound itself needs no phase assumption for real cosine. -/
theorem scheduleIterate_next_call (LRdec : Bool) (batches m : ℝ) (epochs : List ℝ)
    (s : ScheduleState) (hb : 0 < batches) (hm : 0 < m) (hs : ScheduleInvariant s)
    (k : ℕ) (epoch : ℝ) :
    let r := scheduleCall LRdec epoch batches m (scheduleIterate LRdec batches m (epochs.take k) s)
    ScheduleInvariant r.1 ∧ 0 ≤ r.2 ∧ r.2 ≤ 1 := by
  exact ⟨scheduleCall_invariant LRdec epoch batches m _ hb hm
    (scheduleIterate_prefix_invariant LRdec batches m epochs s hb hm hs k),
    scheduleCall_multiplier_bounds LRdec epoch batches m _⟩

/-- Normalization is evaluated after the schedule call, as in train.lua 66--77.
The multiplier here is exact real cosine (or one on the early-return branch). -/
def decayAfterCall (lam : ℝ) (LRdec : Bool) (epoch batches m : ℝ) (s : ScheduleState) : ℝ :=
  let r := scheduleCall LRdec epoch batches m s
  r.2 * sourceNormalizedDecay lam batches r.1.epochsInCycle

theorem normalization_after_restart (lam epoch batches m : ℝ) (s : ScheduleState)
    (hb : 0 < batches) (hm : 0 < m) (hT : 0 < s.epochsInCycle)
    (h : restartCondition epoch batches s) :
    sourceNormalizedDecay lam batches (sourceScheduleStep epoch batches m s).epochsInCycle =
      sourceNormalizedDecay lam batches s.epochsInCycle / Real.sqrt m := by
  rw [sourceScheduleStep_restart epoch batches m s h]
  exact sourceNormalizedDecay_scale lam batches s.epochsInCycle m hb hT hm

theorem decayAfterCall_restart (lam epoch batches m : ℝ) (s : ScheduleState)
    (hb : 0 < batches) (hm : 0 < m) (hT : 0 < s.epochsInCycle)
    (h : restartCondition epoch batches s) :
    decayAfterCall lam true epoch batches m s =
      sourceNormalizedDecay lam batches s.epochsInCycle / Real.sqrt m := by
  unfold decayAfterCall
  rw [scheduleCall_true, sourceScheduleStep_restart epoch batches m s h]
  simp only [cosineMultiplier_zero, one_mul]
  exact sourceNormalizedDecay_scale lam batches s.epochsInCycle m hb hT hm

theorem decayAfterCall_no_restart (lam epoch batches m : ℝ) (s : ScheduleState)
    (h : ¬ restartCondition epoch batches s) :
    decayAfterCall lam true epoch batches m s =
      cosineMultiplier (advancedPhase batches s) * sourceNormalizedDecay lam batches s.epochsInCycle := by
  unfold decayAfterCall
  rw [scheduleCall_true, sourceScheduleStep_no_restart epoch batches m s h]

theorem decayAfterCall_false (lam epoch batches m : ℝ) (s : ScheduleState) :
    decayAfterCall lam false epoch batches m s = sourceNormalizedDecay lam batches s.epochsInCycle := by
  simp [decayAfterCall, scheduleCall_false]

theorem decayAfterCall_bounds (lam : ℝ) (LRdec : Bool) (epoch batches m : ℝ)
    (s : ScheduleState) (hlam : 0 ≤ lam) (hb : 0 < batches) (hm : 0 < m)
    (hs : ScheduleInvariant s) :
    0 ≤ decayAfterCall lam LRdec epoch batches m s ∧
      decayAfterCall lam LRdec epoch batches m s ≤
        sourceNormalizedDecay lam batches (scheduleCall LRdec epoch batches m s).1.epochsInCycle := by
  have hi := scheduleCall_invariant LRdec epoch batches m s hb hm hs
  have hd : 0 ≤ sourceNormalizedDecay lam batches
      (scheduleCall LRdec epoch batches m s).1.epochsInCycle :=
    div_nonneg hlam (Real.sqrt_pos.mpr (mul_pos hb hi.2.2)).le
  have hη := scheduleCall_multiplier_bounds LRdec epoch batches m s
  exact ⟨mul_nonneg hη.1 hd, mul_le_of_le_one_left hd hη.2⟩

/-- Exact finite states from source-style initialization `phase=0`, `Te=1`,
`EpochNext=1+Te`, with two batches per epoch and cycle multiplier two. -/
theorem finite_schedule_example :
    scheduleIterate true 2 2 [1] ⟨0, 1, 2⟩ = ⟨1 / 2, 1, 2⟩ ∧
    scheduleIterate true 2 2 [1, 1] ⟨0, 1, 2⟩ = ⟨1, 1, 2⟩ ∧
    scheduleIterate true 2 2 [1, 1, 2] ⟨0, 1, 2⟩ = ⟨0, 2, 4⟩ ∧
    scheduleIterate true 2 2 [1, 1, 2, 2] ⟨0, 1, 2⟩ = ⟨1 / 4, 2, 4⟩ ∧
    scheduleIterate true 2 2 [1, 1, 2, 2, 3, 3] ⟨0, 1, 2⟩ = ⟨3 / 4, 2, 4⟩ ∧
    scheduleIterate true 2 2 [1, 1, 2, 2, 3, 3, 4] ⟨0, 1, 2⟩ = ⟨0, 4, 8⟩ := by
  norm_num [scheduleIterate, scheduleCall, sourceScheduleStep]

theorem finite_schedule_returned_multipliers :
    (scheduleCall true 1 2 2 ⟨0, 1, 2⟩).2 = 1 / 2 ∧
    (scheduleCall true 1 2 2 ⟨1 / 2, 1, 2⟩).2 = 0 ∧
    (scheduleCall true 2 2 2 ⟨1, 1, 2⟩).2 = 1 ∧
    (scheduleCall true 4 2 2 ⟨3 / 4, 2, 4⟩).2 = 1 := by
  norm_num [scheduleCall, sourceScheduleStep, cosineMultiplier, mul_div_assoc]
  convert Real.cos_pi_div_two using 2
  ring

/-- Even at phase one, the wrong epoch cannot reset the state; disabling LRdec
instead returns multiplier one without changing that same phase-one state. -/
theorem phase_one_wrong_epoch_example :
    scheduleCall true 3 2 2 ⟨1, 1, 2⟩ = (⟨1, 1, 2⟩, 0) ∧
    scheduleCall false 3 2 2 ⟨1, 1, 2⟩ = (⟨1, 1, 2⟩, 1) := by
  norm_num [scheduleCall, sourceScheduleStep, cosineMultiplier]

theorem epoch_equality_before_threshold_example :
    sourceScheduleStep 2 2 2 ⟨0, 1, 2⟩ = ⟨1 / 2, 1, 2⟩ := by
  norm_num [sourceScheduleStep]

/-- With multiplier four, the restarted normalization is one quarter, while
the old-period normalization would be one half. Both inputs are exact. -/
theorem restart_normalization_example :
    sourceScheduleStep 2 4 4 ⟨3 / 4, 1, 2⟩ = ⟨0, 4, 6⟩ ∧
    decayAfterCall 1 true 2 4 4 ⟨3 / 4, 1, 2⟩ = 1 / 4 ∧
    sourceNormalizedDecay 1 4 1 = 1 / 2 := by
  norm_num [sourceScheduleStep, decayAfterCall, scheduleCall,
    cosineMultiplier, sourceNormalizedDecay, Real.sqrt_eq_iff_eq_sq]

/-- Pure decay is a specialization of the shared vector optimizer, with zero
supplied update and constant multiplier one. No gradient interpretation is used. -/
def zeroUpdateIterate {n : ℕ} (coefficient : ℝ) : ℕ → Vec n → Vec n
  | 0, θ => θ
  | k + 1, θ => zeroUpdateIterate coefficient k (sgdWD 1 coefficient θ (fun _ => 0))

theorem zeroUpdateIterate_eq {n : ℕ} (coefficient : ℝ) (k : ℕ) (θ : Vec n) :
    zeroUpdateIterate coefficient k θ = fun i => (1 - coefficient) ^ k * θ i := by
  induction k generalizing θ with
  | zero => simp [zeroUpdateIterate]
  | succ k ih =>
      rw [zeroUpdateIterate, ih]
      funext i
      simp only [sgdWD, mul_zero, sub_zero, pow_succ]
      ring

/-- Explicit connection of the pure-decay specialization to paper SGDW. -/
theorem zeroUpdateIterate_paperSGDW {n : ℕ} (coefficient : ℝ)
    (s : MomentumState n) :
    (paperSGDWStep 1 0 coefficient 1 s (fun _ => 0)).param =
      zeroUpdateIterate coefficient 1 s.param := by
  rw [paper_sgdw_no_momentum]
  simp [zeroUpdateIterate]

/-- The same pure-decay update is obtained in paper AdamW with zero moments,
zero supplied update, beta1=beta2=0, positive epsilon one, and multiplier one. -/
theorem zero_update_adamW {n : ℕ} (coefficient : ℝ) (k : ℕ) (θ : Vec n) :
    adamWStep ⟨1, 0, 0, 1, coefficient⟩ 1
      ⟨k, θ, (fun _ => 0), (fun _ => 0)⟩ (fun _ => 0) =
    ⟨k + 1, sgdWD 1 coefficient θ (fun _ => 0), (fun _ => 0), (fun _ => 0)⟩ := by
  simp [adamWStep, adamStep, firstMomentUpdate, secondMomentUpdate,
    adamDirection, biasCorrect]
  refine ⟨?_, ?_, ?_⟩
  · funext i
    dsimp [sgdWD]
    ring
  · funext i
    simp [firstMomentUpdate]
  · funext i
    simp [secondMomentUpdate]

/-- The full shared AdamW state follows the pure-decay trajectory for every finite
number of these zero-update steps, and its moments remain zero. -/
theorem zeroUpdateIterate_adamW {n : ℕ} (coefficient : ℝ) (k : ℕ) (θ : Vec n) :
    (fun s : AdamState n => adamWStep ⟨1, 0, 0, 1, coefficient⟩ 1 s (fun _ => 0))^[k]
      (initialAdamState θ) =
    ⟨k, zeroUpdateIterate coefficient k θ, (fun _ => 0), (fun _ => 0)⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, zero_update_adamW]
      congr 1
      funext i
      simp only [zeroUpdateIterate_eq, sgdWD, mul_zero, sub_zero, pow_succ]
      ring

/-- Square-root normalization does not make total multiplicative shrinkage
independent of the number of updates, even for exact inputs and zero supplied updates. -/
theorem normalized_total_shrinkage_counterexample :
    sourceNormalizedDecay (1 / 2) 1 1 = 1 / 2 ∧
    sourceNormalizedDecay (1 / 2) 1 4 = 1 / 4 ∧
    zeroUpdateIterate (sourceNormalizedDecay (1 / 2) 1 1) 1
      (fun _ : Fin 1 => 1) 0 = 1 / 2 ∧
    zeroUpdateIterate (sourceNormalizedDecay (1 / 2) 1 4) 4
      (fun _ : Fin 1 => 1) 0 = 81 / 256 ∧
    zeroUpdateIterate (sourceNormalizedDecay (1 / 2) 1 1) 1 (fun _ : Fin 1 => 1) ≠
      zeroUpdateIterate (sourceNormalizedDecay (1 / 2) 1 4) 4 (fun _ : Fin 1 => 1) := by
  norm_num [sourceNormalizedDecay, zeroUpdateIterate_eq,
    Real.sqrt_eq_iff_eq_sq, funext_iff]

end ScheduleProperties
end AdamW
