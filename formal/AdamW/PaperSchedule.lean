import AdamW.ScheduleRun

/-! Exact-real reading of three parts of paper v3, Appendix B. First, the cosine annealing of
Eq. (14) and Eq. (15) (Appendix B.2) and the one-batch-pass sentence of Appendix B.1, through the
shared `cosineMultiplier`, `normalizedDecay` and `sourceNormalizedDecay`. Second, a restatement of
the outputs of the exact-real source model `ScheduleRun` through Eq. (15), in the model's own time.
Third, one AdamWR or SGDWR step at a supplied `T_cur` and current period. This module defines no
paper-level restart recurrence and no map from iterations to `T_cur`: the epoch-indexed recurrence
is in `AdamW.PaperScheduleRecurrence` and the iteration-level runs are in
`AdamW.PaperScheduleIteration`. Source execution, floating-point behavior and empirical effect are
not addressed. -/

noncomputable section

namespace AdamW
namespace PaperSchedule

/-! ### Eq. (14) and Eq. (15) -/

/-- Eq. (14): `eta_min + 0.5 (eta_max - eta_min) (1 + cos(pi T_cur / T_i))`, written
through the shared multiplier at the phase `T_cur / T_i`. Real division is totalized,
so `T_i = 0` gives phase zero; that case has no schedule meaning. -/
def cosineAnnealing (etaMin etaMax Tcur Ti : ℝ) : ℝ :=
  etaMin + (etaMax - etaMin) * cosineMultiplier (Tcur / Ti)

/-- The definition is the printed Eq. (14) at every real input. -/
theorem cosineAnnealing_eq_printed (etaMin etaMax Tcur Ti : ℝ) :
    cosineAnnealing etaMin etaMax Tcur Ti =
      etaMin + 0.5 * (etaMax - etaMin) * (1 + Real.cos (Real.pi * Tcur / Ti)) := by
  have hphase : Real.pi * Tcur / Ti = Real.pi * (Tcur / Ti) := by ring
  have hhalf : (0.5 : ℝ) = 1 / 2 := by norm_num
  rw [hphase, hhalf]
  unfold cosineAnnealing cosineMultiplier
  ring

/-- Eq. (15) is the `eta_min = 0`, `eta_max = 1` case of Eq. (14), and that case is
the existing shared `cosineMultiplier` at phase `T_cur / T_i`. -/
theorem cosineAnnealing_zero_one (Tcur Ti : ℝ) :
    cosineAnnealing 0 1 Tcur Ti = cosineMultiplier (Tcur / Ti) := by
  unfold cosineAnnealing
  ring

/-- The shared multiplier at phase `T_cur / T_i` is the printed Eq. (15). -/
theorem cosineMultiplier_div_eq_printed (Tcur Ti : ℝ) :
    cosineMultiplier (Tcur / Ti) = 0.5 + 0.5 * Real.cos (Real.pi * Tcur / Ti) := by
  have hphase : Real.pi * Tcur / Ti = Real.pi * (Tcur / Ti) := by ring
  have hhalf : (0.5 : ℝ) = 1 / 2 := by norm_num
  rw [hphase, hhalf]
  unfold cosineMultiplier
  ring

theorem cosineAnnealing_zero_one_eq_printed (Tcur Ti : ℝ) :
    cosineAnnealing 0 1 Tcur Ti = 0.5 + 0.5 * Real.cos (Real.pi * Tcur / Ti) := by
  rw [cosineAnnealing_zero_one, cosineMultiplier_div_eq_printed]

/-- Eq. (14) is the combination of the two ranges weighted by the shared multiplier. -/
theorem cosineAnnealing_eq_convex (etaMin etaMax Tcur Ti : ℝ) :
    cosineAnnealing etaMin etaMax Tcur Ti =
      (1 - cosineMultiplier (Tcur / Ti)) * etaMin +
        cosineMultiplier (Tcur / Ti) * etaMax := by
  unfold cosineAnnealing
  ring

/-- The value depends on `T_cur` and `T_i` only through their ratio, so a common
nonzero change of time unit leaves it unchanged. This does not say how `T_cur`
advances with iterations. -/
theorem cosineAnnealing_scale (etaMin etaMax Tcur Ti c : ℝ) (hc : c ≠ 0) :
    cosineAnnealing etaMin etaMax (c * Tcur) (c * Ti) =
      cosineAnnealing etaMin etaMax Tcur Ti := by
  unfold cosineAnnealing
  rw [mul_div_mul_left Tcur Ti hc]

/-! ### Endpoints and bounds -/

/-- At `T_cur = 0`, Eq. (14) gives `eta_max` for every `T_i`, including the totalized
`T_i = 0`, which has no schedule meaning. -/
theorem cosineAnnealing_start (etaMin etaMax Ti : ℝ) :
    cosineAnnealing etaMin etaMax 0 Ti = etaMax := by
  unfold cosineAnnealing
  rw [zero_div, cosineMultiplier_zero]
  ring

/-- At `T_cur = T_i`, Eq. (14) gives `eta_min`. The period must be nonzero. -/
theorem cosineAnnealing_end (etaMin etaMax Ti : ℝ) (hTi : Ti ≠ 0) :
    cosineAnnealing etaMin etaMax Ti Ti = etaMin := by
  unfold cosineAnnealing
  rw [div_self hTi, cosineMultiplier_one]
  ring

/-- At `T_cur = T_i / 2`, Eq. (14) gives the midpoint of the two ranges. -/
theorem cosineAnnealing_half (etaMin etaMax Ti : ℝ) (hTi : Ti ≠ 0) :
    cosineAnnealing etaMin etaMax (Ti / 2) Ti = (etaMin + etaMax) / 2 := by
  unfold cosineAnnealing cosineMultiplier
  rw [div_right_comm, div_self hTi, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
    Real.cos_pi_div_two]
  ring

/-- With ordered ranges, every real `T_cur` and `T_i` give a value in
`[eta_min, eta_max]`, because the shared multiplier lies in `[0, 1]`. -/
theorem cosineAnnealing_bounds (etaMin etaMax Tcur Ti : ℝ) (h : etaMin ≤ etaMax) :
    etaMin ≤ cosineAnnealing etaMin etaMax Tcur Ti ∧
      cosineAnnealing etaMin etaMax Tcur Ti ≤ etaMax := by
  obtain ⟨h0, h1⟩ := cosineMultiplier_bounds (Tcur / Ti)
  have hd : 0 ≤ etaMax - etaMin := sub_nonneg.mpr h
  have hlo := mul_nonneg hd h0
  have hhi := mul_le_mul_of_nonneg_left h1 hd
  unfold cosineAnnealing
  constructor <;> linarith

/-- With reversed ranges, the same expression lies in `[eta_max, eta_min]`. -/
theorem cosineAnnealing_bounds_of_le (etaMin etaMax Tcur Ti : ℝ) (h : etaMax ≤ etaMin) :
    etaMax ≤ cosineAnnealing etaMin etaMax Tcur Ti ∧
      cosineAnnealing etaMin etaMax Tcur Ti ≤ etaMin := by
  obtain ⟨h0, h1⟩ := cosineMultiplier_bounds (Tcur / Ti)
  have hd : 0 ≤ etaMin - etaMax := sub_nonneg.mpr h
  have hlo := mul_nonneg hd (sub_nonneg.mpr h1)
  have hhi := mul_nonneg hd h0
  unfold cosineAnnealing
  constructor <;> linarith

/-! ### Monotonicity on the phase interval -/

/-- Points of `[0, T_i]` have phases in `[0, 1]` when `T_i > 0`. -/
theorem phase_mem_Icc {Tcur Ti : ℝ} (hTi : 0 < Ti) (h : Tcur ∈ Set.Icc 0 Ti) :
    Tcur / Ti ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg h.1 hTi.le, (div_le_one hTi).mpr h.2⟩

/-- The shared multiplier strictly decreases on the phase interval `[0, 1]`. -/
theorem cosineMultiplier_strictAntiOn : StrictAntiOn cosineMultiplier (Set.Icc 0 1) := by
  intro p hp q hq hpq
  have hcos : Real.cos (Real.pi * q) < Real.cos (Real.pi * p) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hp.1)
      (mul_le_of_le_one_right Real.pi_pos.le hq.2) (mul_lt_mul_of_pos_left hpq Real.pi_pos)
  unfold cosineMultiplier
  linarith

theorem cosineMultiplier_antitoneOn : AntitoneOn cosineMultiplier (Set.Icc 0 1) :=
  cosineMultiplier_strictAntiOn.antitoneOn

/-- On the phase interval the multiplier equals one only at phase zero. The companion
statement for zero is `ScheduleRun.cosineMultiplier_eq_zero_iff`. -/
theorem cosineMultiplier_eq_one_iff (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    cosineMultiplier p = 1 ↔ p = 0 := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1⟩
  have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  constructor
  · intro h
    exact cosineMultiplier_strictAntiOn.injOn hp hz (h.trans cosineMultiplier_zero.symm)
  · intro h
    rw [h, cosineMultiplier_zero]

/-- With `eta_min < eta_max` and `T_i > 0`, Eq. (14) strictly decreases in `T_cur`
on `[0, T_i]`. -/
theorem cosineAnnealing_strictAntiOn (etaMin etaMax Ti : ℝ) (h : etaMin < etaMax)
    (hTi : 0 < Ti) :
    StrictAntiOn (fun Tcur => cosineAnnealing etaMin etaMax Tcur Ti) (Set.Icc 0 Ti) := by
  intro x hx y hy hxy
  have hc : cosineMultiplier (y / Ti) < cosineMultiplier (x / Ti) :=
    cosineMultiplier_strictAntiOn (phase_mem_Icc hTi hx) (phase_mem_Icc hTi hy)
      (div_lt_div_of_pos_right hxy hTi)
  have hd : 0 < etaMax - etaMin := sub_pos.mpr h
  show cosineAnnealing etaMin etaMax y Ti < cosineAnnealing etaMin etaMax x Ti
  unfold cosineAnnealing
  linarith [mul_lt_mul_of_pos_left hc hd]

/-- With `eta_min ≤ eta_max` and `T_i > 0`, Eq. (14) is antitone in `T_cur` on
`[0, T_i]`. -/
theorem cosineAnnealing_antitoneOn (etaMin etaMax Ti : ℝ) (h : etaMin ≤ etaMax)
    (hTi : 0 < Ti) :
    AntitoneOn (fun Tcur => cosineAnnealing etaMin etaMax Tcur Ti) (Set.Icc 0 Ti) := by
  intro x hx y hy hxy
  have hc : cosineMultiplier (y / Ti) ≤ cosineMultiplier (x / Ti) :=
    cosineMultiplier_antitoneOn (phase_mem_Icc hTi hx) (phase_mem_Icc hTi hy)
      (div_le_div_of_nonneg_right hxy hTi.le)
  have hd : 0 ≤ etaMax - etaMin := sub_nonneg.mpr h
  show cosineAnnealing etaMin etaMax y Ti ≤ cosineAnnealing etaMin etaMax x Ti
  unfold cosineAnnealing
  linarith [mul_le_mul_of_nonneg_left hc hd]

/-- With reversed ranges the direction reverses: Eq. (14) strictly increases. -/
theorem cosineAnnealing_strictMonoOn (etaMin etaMax Ti : ℝ) (h : etaMax < etaMin)
    (hTi : 0 < Ti) :
    StrictMonoOn (fun Tcur => cosineAnnealing etaMin etaMax Tcur Ti) (Set.Icc 0 Ti) := by
  intro x hx y hy hxy
  have hc : cosineMultiplier (y / Ti) < cosineMultiplier (x / Ti) :=
    cosineMultiplier_strictAntiOn (phase_mem_Icc hTi hx) (phase_mem_Icc hTi hy)
      (div_lt_div_of_pos_right hxy hTi)
  have hd : 0 < etaMin - etaMax := sub_pos.mpr h
  show cosineAnnealing etaMin etaMax x Ti < cosineAnnealing etaMin etaMax y Ti
  unfold cosineAnnealing
  linarith [mul_lt_mul_of_pos_left hc hd]

/-- Strictly inside the phase interval, ordered distinct ranges are not attained. -/
theorem cosineAnnealing_strict_bounds (etaMin etaMax Tcur Ti : ℝ) (h : etaMin < etaMax)
    (h0 : 0 < Tcur) (h1 : Tcur < Ti) :
    etaMin < cosineAnnealing etaMin etaMax Tcur Ti ∧
      cosineAnnealing etaMin etaMax Tcur Ti < etaMax := by
  have hTi : 0 < Ti := h0.trans h1
  have hs := cosineAnnealing_strictAntiOn etaMin etaMax Ti h hTi
  have hmem : Tcur ∈ Set.Icc (0 : ℝ) Ti := ⟨h0.le, h1.le⟩
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Ti := ⟨le_rfl, hTi.le⟩
  have hend : Ti ∈ Set.Icc (0 : ℝ) Ti := ⟨hTi.le, le_rfl⟩
  have hlo : cosineAnnealing etaMin etaMax Ti Ti < cosineAnnealing etaMin etaMax Tcur Ti :=
    hs hmem hend h1
  have hhi : cosineAnnealing etaMin etaMax Tcur Ti < cosineAnnealing etaMin etaMax 0 Ti :=
    hs hzero hmem h0
  rw [cosineAnnealing_end etaMin etaMax Ti hTi.ne'] at hlo
  rw [cosineAnnealing_start] at hhi
  exact ⟨hlo, hhi⟩

/-- On `[0, T_i]` with distinct ranges, `eta_min` is attained only at `T_cur = T_i`. -/
theorem cosineAnnealing_eq_etaMin_iff (etaMin etaMax Tcur Ti : ℝ) (h : etaMin ≠ etaMax)
    (hTi : 0 < Ti) (hT : Tcur ∈ Set.Icc 0 Ti) :
    cosineAnnealing etaMin etaMax Tcur Ti = etaMin ↔ Tcur = Ti := by
  have hp := phase_mem_Icc hTi hT
  constructor
  · intro he
    unfold cosineAnnealing at he
    have hm : (etaMax - etaMin) * cosineMultiplier (Tcur / Ti) = 0 := by
      linear_combination he
    have hc : cosineMultiplier (Tcur / Ti) = 0 :=
      (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (Ne.symm h))
    exact (div_eq_one_iff_eq hTi.ne').mp
      ((ScheduleRun.cosineMultiplier_eq_zero_iff _ hp.1 hp.2).mp hc)
  · intro h1
    rw [h1]
    exact cosineAnnealing_end etaMin etaMax Ti hTi.ne'

/-- On `[0, T_i]` with distinct ranges, `eta_max` is attained only at `T_cur = 0`. -/
theorem cosineAnnealing_eq_etaMax_iff (etaMin etaMax Tcur Ti : ℝ) (h : etaMin ≠ etaMax)
    (hTi : 0 < Ti) (hT : Tcur ∈ Set.Icc 0 Ti) :
    cosineAnnealing etaMin etaMax Tcur Ti = etaMax ↔ Tcur = 0 := by
  have hp := phase_mem_Icc hTi hT
  constructor
  · intro he
    unfold cosineAnnealing at he
    have hm : (etaMax - etaMin) * (cosineMultiplier (Tcur / Ti) - 1) = 0 := by
      linear_combination he
    have hc : cosineMultiplier (Tcur / Ti) - 1 = 0 :=
      (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (Ne.symm h))
    have h0 : Tcur / Ti = 0 :=
      (cosineMultiplier_eq_one_iff _ hp.1 hp.2).mp (sub_eq_zero.mp hc)
    exact (div_eq_zero_iff.mp h0).resolve_right hTi.ne'
  · intro h0
    rw [h0]
    exact cosineAnnealing_start etaMin etaMax Ti

/-! ### Algorithm 2 at the end of the phase interval -/

/-- Algorithm 2 with the Eq. (15) multiplier at `T_cur = T_i`: the parameter is
unchanged, while both moments are still updated from the supplied vector. -/
theorem adamWStep_at_phase_end {n : ℕ} (c : AdamConfig) (Ti : ℝ) (hTi : Ti ≠ 0)
    (s : AdamState n) (g : Vec n) :
    (adamWStep c (cosineAnnealing 0 1 Ti Ti) s g).param = s.param ∧
      (adamWStep c (cosineAnnealing 0 1 Ti Ti) s g).firstMoment =
        firstMomentUpdate c.beta1 s.firstMoment g ∧
      (adamWStep c (cosineAnnealing 0 1 Ti Ti) s g).secondMoment =
        secondMomentUpdate c.beta2 s.secondMoment g := by
  rw [cosineAnnealing_end 0 1 Ti hTi]
  refine ⟨?_, adamW_firstMoment c 0 s g, adamW_secondMoment c 0 s g⟩
  funext i
  simp [adamWStep, adamStep]

/-! ### Normalized weight decay, Appendix B.1 -/

/-- The paper coefficient in batch-pass form, `lambda_norm / sqrt(B T / b)`. The
identity holds for all reals under totalized division; reading `B T / b` as a number
of batch passes needs positive sizes and full batches. -/
theorem normalizedDecay_eq_div_sqrt_passes (lamnorm b B T : ℝ) :
    normalizedDecay lamnorm b B T = lamnorm / Real.sqrt (B * T / b) := by
  unfold normalizedDecay
  rw [div_eq_mul_inv lamnorm, ← Real.sqrt_inv, inv_div]

/-- The batch-pass equation itself excludes zero denominators. -/
theorem passes_eq_one_domain {b B T : ℝ} (hpass : B * T / b = 1) :
    b ≠ 0 ∧ B * T ≠ 0 := by
  constructor
  · intro hb
    rw [hb, div_zero] at hpass
    exact zero_ne_one hpass
  · intro hBT
    rw [hBT, zero_div] at hpass
    exact zero_ne_one hpass

/-- Appendix B.1: with positive batch size, training-set size and epochs, and exactly
one batch pass `B T / b = 1`, the paper coefficient is `lambda_norm`. -/
theorem normalizedDecay_one_batch_pass (lamnorm b B T : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hT : 0 < T) (hpass : B * T / b = 1) :
    normalizedDecay lamnorm b B T = lamnorm := by
  have hBT : B * T = b := (div_eq_one_iff_eq hb.ne').mp hpass
  unfold normalizedDecay
  rw [← hBT, div_self (mul_pos hB hT).ne', Real.sqrt_one, mul_one]

/-- The one-batch-pass equation alone gives `lambda_norm`: the positivity hypotheses of
`normalizedDecay_one_batch_pass` are not needed, because `B T / b = 1` already excludes zero
denominators (`passes_eq_one_domain`). -/
theorem normalizedDecay_of_passes_eq_one (lamnorm b B T : ℝ) (hpass : B * T / b = 1) :
    normalizedDecay lamnorm b B T = lamnorm := by
  have hb : b ≠ 0 := (passes_eq_one_domain hpass).1
  have hBT : B * T = b := (div_eq_one_iff_eq hb).mp hpass
  unfold normalizedDecay
  rw [hBT, div_self hb, Real.sqrt_one, mul_one]

/-- A nonpositive period with nonnegative sizes gives the coefficient `0`, because the square root
of a nonpositive argument is `0`. Periods of the restart recurrence are positive. -/
theorem normalizedDecay_of_nonpos_period (lamnorm b B T : ℝ) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hT : T ≤ 0) : normalizedDecay lamnorm b B T = 0 := by
  have hBT : B * T ≤ 0 := mul_nonpos_iff.mpr (Or.inl ⟨hB, hT⟩)
  have hq : b / (B * T) ≤ 0 := div_nonpos_iff.mpr (Or.inl ⟨hb, hBT⟩)
  unfold normalizedDecay
  rw [Real.sqrt_eq_zero'.mpr hq, mul_zero]

/-- For nonzero `lambda_norm`, the paper coefficient equals `lambda_norm` exactly at
one batch pass. -/
theorem normalizedDecay_eq_self_iff (lamnorm b B T : ℝ) (hlam : lamnorm ≠ 0) :
    normalizedDecay lamnorm b B T = lamnorm ↔ B * T / b = 1 := by
  constructor
  · intro h
    unfold normalizedDecay at h
    have hs : Real.sqrt (b / (B * T)) = 1 :=
      mul_left_cancel₀ hlam (h.trans (mul_one lamnorm).symm)
    have hq : b / (B * T) = 1 := Real.sqrt_eq_one.mp hs
    rw [← inv_div, hq, inv_one]
  · intro h
    rw [normalizedDecay_eq_div_sqrt_passes, h, Real.sqrt_one, div_one]

/-- For nonzero `lambda_norm`, the source-form coefficient equals `lambda_norm` exactly
when the batch count times the period is one. -/
theorem sourceNormalizedDecay_eq_self_iff (lamnorm N T : ℝ) (hlam : lamnorm ≠ 0) :
    sourceNormalizedDecay lamnorm N T = lamnorm ↔ N * T = 1 := by
  unfold sourceNormalizedDecay
  constructor
  · intro h
    have hs : Real.sqrt (N * T) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h
      exact hlam h.symm
    have h1 : lamnorm * 1 = lamnorm * Real.sqrt (N * T) :=
      (mul_one lamnorm).trans ((div_eq_iff hs).mp h)
    exact Real.sqrt_eq_one.mp (mul_left_cancel₀ hlam h1).symm
  · intro h
    rw [h, Real.sqrt_one, div_one]

/-- Transfer to the source form only through the exact quotient batch count
`N = B / b`, using `ScheduleProperties.normalizedDecay_eq_source`. -/
theorem sourceNormalizedDecay_one_batch_pass (lamnorm b B T N : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hT : 0 < T) (hN : N = B / b) (hpass : B * T / b = 1) :
    sourceNormalizedDecay lamnorm N T = lamnorm := by
  rw [← ScheduleProperties.normalizedDecay_eq_source lamnorm b B T N hb hB hT hN]
  exact normalizedDecay_one_batch_pass lamnorm b B T hb hB hT hpass

/-- For natural sizes with exact division, the ceiling batch count used by the source
equals `B / b`, so one paper batch pass also gives `lambda_norm` in source form. -/
theorem batched_one_batch_pass (lamnorm T : ℝ) (B b : ℕ) (hT : 0 < T) (hB : 0 < B)
    (hb : 0 < b) (hdvd : b ∣ B) (hpass : (B : ℝ) * T / b = 1) :
    sourceNormalizedDecay lamnorm (ScheduleProperties.batchCount B b) T = lamnorm :=
  sourceNormalizedDecay_one_batch_pass lamnorm b B T (ScheduleProperties.batchCount B b)
    (by exact_mod_cast hb) (by exact_mod_cast hB) hT
    ((ScheduleProperties.batchCount_eq_quotient_iff_dvd B b hb).mpr hdvd) hpass

/-! ### Bridge from the existing exact-real source model

`ScheduleRun` is an exact-real model of consecutive active calls of the released scheduler; whether
it describes the parsed source is a separate open question. Its state stores the normalized phase
and the current period `Te`. In the first cycle `phase * Te` is `c / N` at call `c`, counting the
current call; in a later cycle it is `k / N` at the `k`-th call after the restart call. The
bridges below restate the model's outputs through Eq. (15) at these values. They do not define the
paper's map from iterations to `T_cur`. -/

/-- At every positive call of the model, the returned multiplier is Eq. (15) at the model time
`phase * Te` and period `Te`. -/
theorem returnedMultiplier_eq_eq15 (N T0 m c : ℕ) (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m)
    (hc : 0 < c) :
    ScheduleRun.returnedMultiplier N T0 m c =
      cosineAnnealing 0 1
        ((ScheduleRun.stateAfter N T0 m c).phase * (ScheduleRun.stateAfter N T0 m c).epochsInCycle)
        (ScheduleRun.stateAfter N T0 m c).epochsInCycle := by
  have hTe : (ScheduleRun.stateAfter N T0 m c).epochsInCycle ≠ 0 :=
    (ScheduleRun.stateAfter_invariant N T0 m c hN hT hm).2.2.ne'
  rw [ScheduleRun.returnedMultiplier_eq N T0 m c hc, cosineAnnealing_zero_one,
    mul_div_cancel_right₀ _ hTe]

/-- First cycle, `0 < c ≤ T0 * N`: the model time is `c / N` epochs, so the first call is at
`1 / N` (increment before evaluation), not at `0`. -/
theorem first_cycle_eq15 (N T0 m c : ℕ) (hN : 0 < N) (hT : 0 < T0) (hc : 0 < c)
    (hhi : c ≤ T0 * N) :
    ScheduleRun.returnedMultiplier N T0 m c = cosineAnnealing 0 1 ((c : ℝ) / N) T0 := by
  rw [(ScheduleRun.first_cycle_output 0 N T0 m c hN hT hc hhi).1, cosineAnnealing_zero_one,
    div_div, mul_comm (N : ℝ)]

/-- Later cycles, `0 < i` and `k < T_i * N`, at call `S_i * N + 1 + k`: the model time is
`k / N`, so the restart call `k = 0` is at `0` and the last call of the cycle is at
`T_i - 1 / N`. -/
theorem later_cycle_eq15 (N T0 m i k : ℕ) (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m)
    (hi : 0 < i) (hk : k < ScheduleRun.cycleLength T0 m i * N) :
    ScheduleRun.returnedMultiplier N T0 m (ScheduleRun.boundary T0 m i * N + 1 + k) =
      cosineAnnealing 0 1 ((k : ℝ) / N) (ScheduleRun.cycleLength T0 m i) := by
  rw [(ScheduleRun.later_cycle_output 0 N T0 m i k hN hT hm hi hk).1, cosineAnnealing_zero_one,
    div_div, mul_comm (N : ℝ)]

/-- The model's decay coefficient in the first cycle is Eq. (15) at the same model time times
the source-form normalization with the returned period. -/
theorem first_cycle_decay_eq15 (lam : ℝ) (N T0 m c : ℕ) (hN : 0 < N) (hT : 0 < T0)
    (hc : 0 < c) (hhi : c ≤ T0 * N) :
    ScheduleRun.currentDecay lam N T0 m c =
      cosineAnnealing 0 1 ((c : ℝ) / N) T0 * sourceNormalizedDecay lam N T0 := by
  rw [(ScheduleRun.first_cycle_output lam N T0 m c hN hT hc hhi).2, cosineAnnealing_zero_one,
    div_div, mul_comm (N : ℝ)]

/-- The same for later cycles, with the new period `T_i`. -/
theorem later_cycle_decay_eq15 (lam : ℝ) (N T0 m i k : ℕ) (hN : 0 < N) (hT : 0 < T0)
    (hm : 0 < m) (hi : 0 < i) (hk : k < ScheduleRun.cycleLength T0 m i * N) :
    ScheduleRun.currentDecay lam N T0 m (ScheduleRun.boundary T0 m i * N + 1 + k) =
      cosineAnnealing 0 1 ((k : ℝ) / N) (ScheduleRun.cycleLength T0 m i) *
        sourceNormalizedDecay lam N (ScheduleRun.cycleLength T0 m i) := by
  rw [(ScheduleRun.later_cycle_output lam N T0 m i k hN hT hm hi hk).2,
    cosineAnnealing_zero_one, div_div, mul_comm (N : ℝ)]

/-- Boundary behavior in the model's own time: the first call is at `1 / N`, the end of the
first cycle at `T0`, and a later restart call at `0` of the new period. -/
theorem source_time_boundaries (N T0 m i : ℕ) (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m)
    (hi : 0 < i) :
    ScheduleRun.returnedMultiplier N T0 m 1 = cosineAnnealing 0 1 (1 / (N : ℝ)) T0 ∧
      ScheduleRun.returnedMultiplier N T0 m (T0 * N) = cosineAnnealing 0 1 T0 T0 ∧
      ScheduleRun.returnedMultiplier N T0 m (ScheduleRun.boundary T0 m i * N + 1) =
        cosineAnnealing 0 1 0 (ScheduleRun.cycleLength T0 m i) := by
  have hT0 : (T0 : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  refine ⟨?_, ?_, ?_⟩
  · have h := first_cycle_eq15 N T0 m 1 hN hT one_pos (by nlinarith [mul_pos hT hN])
    rw [Nat.cast_one] at h
    exact h
  · rw [(ScheduleRun.first_cycle_end N T0 m hN hT).2, cosineAnnealing_end 0 1 _ hT0]
  · rw [(ScheduleRun.restart_output 0 N T0 m i hN hT hm hi).1, cosineAnnealing_start]

/-- The exact-real reading of the expression returned at train.lua:281,
`0.5 * LR * (1 + cos(pi * phase))` with real `pi` and real cosine, is `LR` times Eq. (15) at the
model time `phase * Te`, for every `LR`. Binary64 evaluation of that expression is not addressed. -/
theorem source_rate_eq (LR p Te : ℝ) (hTe : Te ≠ 0) :
    (1 / 2) * LR * (1 + Real.cos (Real.pi * p)) = LR * cosineAnnealing 0 1 (p * Te) Te := by
  rw [cosineAnnealing_zero_one, mul_div_cancel_right₀ _ hTe]
  unfold cosineMultiplier
  ring

/-- Recovering the multiplier by dividing by `LR`, as train.lua:67 does, needs `LR ≠ 0` in exact
arithmetic, through the existing `ScheduleProperties.cosine_learningRate_ratio`. Floating-point
division is not addressed. -/
theorem source_rate_ratio (LR p Te : ℝ) (hLR : LR ≠ 0) (hTe : Te ≠ 0) :
    ((1 / 2) * LR * (1 + Real.cos (Real.pi * p))) / LR = cosineAnnealing 0 1 (p * Te) Te := by
  rw [ScheduleProperties.cosine_learningRate_ratio LR p hLR, cosineAnnealing_zero_one,
    mul_div_cancel_right₀ _ hTe]

/-! ### Per-step AdamWR and SGDWR composition for a supplied current period

One step at a supplied schedule position `Tcur` of a supplied current period `Ti`. The iterated
runs built from these steps, with an explicit sampling point and explicit epoch shares, are in
`AdamW.PaperScheduleIteration`. Source execution and empirical effect are not addressed. -/

/-- One AdamWR step (tex 948): Algorithm 2's AdamW step with multiplier Eq. (15) at `Tcur` and
decay `normalizedDecay lamnorm b B Ti`, where `Ti` is the current period (footnote, tex 881). -/
def adamWRStep {n : ℕ} (c : AdamConfig) (lamnorm b B Tcur Ti : ℝ) (s : AdamState n)
    (g : Vec n) : AdamState n :=
  adamWStep { c with regularization := normalizedDecay lamnorm b B Ti }
    (cosineAnnealing 0 1 Tcur Ti) s g

/-- The composition's multiplier is the shared `cosineMultiplier` at `Tcur / Ti`. -/
theorem adamWRStep_eq {n : ℕ} (c : AdamConfig) (lamnorm b B Tcur Ti : ℝ) (s : AdamState n)
    (g : Vec n) :
    adamWRStep c lamnorm b B Tcur Ti s g =
      adamWStep { c with regularization := normalizedDecay lamnorm b B Ti }
        (cosineMultiplier (Tcur / Ti)) s g := by
  unfold adamWRStep
  rw [cosineAnnealing_zero_one]

/-- TeX line 301 (printed Algorithm 2, line 12), for the composition: the parameter moves by
`eta * (alpha mhat / (sqrt vhat + eps) + lambda theta)` with `eta` Eq. (15) and `lambda` the
normalized decay of the supplied period. -/
theorem adamWRStep_param {n : ℕ} (c : AdamConfig) (lamnorm b B Tcur Ti : ℝ) (s : AdamState n)
    (g : Vec n) :
    (adamWRStep c lamnorm b B Tcur Ti s g).param = fun i =>
      s.param i - cosineAnnealing 0 1 Tcur Ti *
        (adamDirection c (s.step + 1) (firstMomentUpdate c.beta1 s.firstMoment g)
            (secondMomentUpdate c.beta2 s.secondMoment g) i +
          normalizedDecay lamnorm b B Ti * s.param i) := rfl

theorem adamWRStep_firstMoment {n : ℕ} (c : AdamConfig) (lamnorm b B Tcur Ti : ℝ)
    (s : AdamState n) (g : Vec n) :
    (adamWRStep c lamnorm b B Tcur Ti s g).firstMoment =
      firstMomentUpdate c.beta1 s.firstMoment g := rfl

theorem adamWRStep_secondMoment {n : ℕ} (c : AdamConfig) (lamnorm b B Tcur Ti : ℝ)
    (s : AdamState n) (g : Vec n) :
    (adamWRStep c lamnorm b B Tcur Ti s g).secondMoment =
      secondMomentUpdate c.beta2 s.secondMoment g := rfl

/-- With exactly one batch pass in the supplied period, the composition uses `lamnorm` itself. -/
theorem adamWRStep_one_batch_pass {n : ℕ} (c : AdamConfig) (lamnorm b B Tcur Ti : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hTi : 0 < Ti) (hpass : B * Ti / b = 1) (s : AdamState n)
    (g : Vec n) :
    adamWRStep c lamnorm b B Tcur Ti s g =
      adamWStep { c with regularization := lamnorm } (cosineAnnealing 0 1 Tcur Ti) s g := by
  unfold adamWRStep
  rw [normalizedDecay_one_batch_pass lamnorm b B Ti hb hB hTi hpass]

/-- The same without the positivity hypotheses: `B Ti / b = 1` alone suffices. -/
theorem adamWRStep_one_batch_pass_of_passes {n : ℕ} (c : AdamConfig) (lamnorm b B Tcur Ti : ℝ)
    (hpass : B * Ti / b = 1) (s : AdamState n) (g : Vec n) :
    adamWRStep c lamnorm b B Tcur Ti s g =
      adamWStep { c with regularization := lamnorm } (cosineAnnealing 0 1 Tcur Ti) s g := by
  unfold adamWRStep
  rw [normalizedDecay_of_passes_eq_one lamnorm b B Ti hpass]

/-- With a nonpositive period and nonnegative sizes the composition is AdamW without decay at the
multiplier of the period `-Ti`, because the cosine is even; `Ti = 0` gives the multiplier `1`.
Such periods have no schedule meaning; the restart recurrence uses positive periods. -/
theorem adamWRStep_of_nonpos_period {n : ℕ} (c : AdamConfig) (lamnorm b B Tcur Ti : ℝ)
    (hb : 0 ≤ b) (hB : 0 ≤ B) (hTi : Ti ≤ 0) (s : AdamState n) (g : Vec n) :
    adamWRStep c lamnorm b B Tcur Ti s g =
      adamWStep { c with regularization := 0 } (cosineAnnealing 0 1 Tcur (-Ti)) s g := by
  have hmult : cosineAnnealing 0 1 Tcur Ti = cosineAnnealing 0 1 Tcur (-Ti) := by
    rw [cosineAnnealing_zero_one, cosineAnnealing_zero_one, div_neg]
    unfold cosineMultiplier
    rw [mul_neg, Real.cos_neg]
  unfold adamWRStep
  rw [normalizedDecay_of_nonpos_period lamnorm b B Ti hb hB hTi, hmult]

/-- At `Tcur = Ti` with `Ti ≠ 0`, the composition keeps the parameter. -/
theorem adamWRStep_at_phase_end {n : ℕ} (c : AdamConfig) (lamnorm b B Ti : ℝ) (hTi : Ti ≠ 0)
    (s : AdamState n) (g : Vec n) :
    (adamWRStep c lamnorm b B Ti Ti s g).param = s.param :=
  (adamWStep_at_phase_end { c with regularization := normalizedDecay lamnorm b B Ti } Ti hTi
    s g).1

/-- One SGDWR step (SGDW with warm restarts, tex 950): Algorithm 1's SGDW step with multiplier
Eq. (15) at `Tcur` of the supplied period `Ti` and decay `normalizedDecay lamnorm b B Tnorm`.
The footnote fixing the normalization period to the current restart (footnote 2, TeX 881) names
AdamWR only, so `Tnorm` stays explicit; `sgdWRStepCurrentPeriod` is the specialization
`Tnorm = Ti`. -/
def sgdWRStep {n : ℕ} (α β lamnorm b B Tnorm Tcur Ti : ℝ) (s : MomentumState n)
    (g : Vec n) : MomentumState n :=
  paperSGDWStep α β (normalizedDecay lamnorm b B Tnorm) (cosineAnnealing 0 1 Tcur Ti) s g

/-- TeX lines 278-279 (printed Algorithm 1, lines 8-9), for the composition:
`m <- beta1 m + eta alpha g` and `theta <- theta - m - eta lambda theta`. -/
theorem sgdWRStep_eq {n : ℕ} (α β lamnorm b B Tnorm Tcur Ti : ℝ) (s : MomentumState n)
    (g : Vec n) :
    (sgdWRStep α β lamnorm b B Tnorm Tcur Ti s g).momentum =
        (fun i => β * s.momentum i + cosineAnnealing 0 1 Tcur Ti * α * g i) ∧
      (sgdWRStep α β lamnorm b B Tnorm Tcur Ti s g).param = fun i =>
        s.param i - (β * s.momentum i + cosineAnnealing 0 1 Tcur Ti * α * g i) -
          cosineAnnealing 0 1 Tcur Ti * normalizedDecay lamnorm b B Tnorm * s.param i :=
  ⟨rfl, rfl⟩

/-- Without momentum, the SGDWR step is the shared `sgdWD` with rate `eta * alpha` and decay
`eta * lambda`. -/
theorem sgdWRStep_no_momentum {n : ℕ} (α lamnorm b B Tnorm Tcur Ti : ℝ) (s : MomentumState n)
    (g : Vec n) :
    (sgdWRStep α 0 lamnorm b B Tnorm Tcur Ti s g).param =
      sgdWD (cosineAnnealing 0 1 Tcur Ti * α)
        (cosineAnnealing 0 1 Tcur Ti * normalizedDecay lamnorm b B Tnorm) s.param g :=
  paper_sgdw_no_momentum α (normalizedDecay lamnorm b B Tnorm) (cosineAnnealing 0 1 Tcur Ti) s g

/-- SGDWR with the normalization period equal to the current period, `Tnorm = Ti`: the reading of
footnote 2 (TeX 881) carried over from AdamWR. TeX 950 reports one constant normalized setting
across runs within both AdamWR and SGDWR, TeX 591 obtains SGDWR and AdamWR alike from SGDW and
AdamW, and the released trainer normalizes SGDW and AdamW with the same current period
(train.lua:74-77). -/
def sgdWRStepCurrentPeriod {n : ℕ} (α β lamnorm b B Tcur Ti : ℝ) (s : MomentumState n)
    (g : Vec n) : MomentumState n :=
  sgdWRStep α β lamnorm b B Ti Tcur Ti s g

/-- The specialization is Algorithm 1's SGDW step with Eq. (15) at `Tcur` and the normalized decay
of the current period. -/
theorem sgdWRStepCurrentPeriod_eq {n : ℕ} (α β lamnorm b B Tcur Ti : ℝ) (s : MomentumState n)
    (g : Vec n) :
    sgdWRStepCurrentPeriod α β lamnorm b B Tcur Ti s g =
      paperSGDWStep α β (normalizedDecay lamnorm b B Ti) (cosineAnnealing 0 1 Tcur Ti) s g := rfl

end PaperSchedule
end AdamW
