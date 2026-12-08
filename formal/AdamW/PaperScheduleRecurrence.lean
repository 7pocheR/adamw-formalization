import AdamW.PaperSchedule

/-! Epoch-indexed restart recurrence of paper v3 (Appendix B.2, TeX 925-944, and Appendix C,
TeX 958-959), in exact real arithmetic. Run `i` has the real period `T_i = T_0 T_mult^i` and
begins after `S_i = T_0 + ... + T_{i-1}` epochs. Appendix C states `eta_{t=100} = 0` at the end
of the first run and only then resets `T_cur` to `0`; accordingly run `i` covers the real epochs
`(S_i, S_{i+1}]` and uses `T_cur = e - S_i`, so the epoch that completes a run is evaluated before
the reset. The other assignment of the restart epochs, `[S_i, S_{i+1})`, is defined for
comparison. Iterations, the sampling point within a batch, source execution and floating-point
behavior are not addressed in this module. -/

noncomputable section

namespace AdamW
namespace PaperSchedule

/-! ### Periods and restart epochs -/

/-- The period of run `i`, `T_i = T_0 T_mult^i` (TeX 944: `T_i` is multiplied by `T_mult` at
every restart). Meaningful periods need `0 < T_0` and `0 < T_mult`. -/
def period (T0 Tmult : ℝ) (i : ℕ) : ℝ := T0 * Tmult ^ i

/-- The epochs performed before run `i` begins, `S_i = T_0 + ... + T_{i-1}`, with `S_0 = 0`. -/
def boundary (T0 Tmult : ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, period T0 Tmult j

theorem period_pos (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult) (i : ℕ) :
    0 < period T0 Tmult i :=
  mul_pos hT (pow_pos hm i)

theorem period_zero (T0 Tmult : ℝ) : period T0 Tmult 0 = T0 := by
  unfold period
  rw [pow_zero, mul_one]

/-- `T_{i+1} = T_i T_mult`. -/
theorem period_succ (T0 Tmult : ℝ) (i : ℕ) :
    period T0 Tmult (i + 1) = period T0 Tmult i * Tmult := by
  unfold period
  rw [pow_succ, mul_assoc]

theorem boundary_zero (T0 Tmult : ℝ) : boundary T0 Tmult 0 = 0 := by
  unfold boundary
  rw [Finset.sum_range_zero]

/-- `S_{i+1} = S_i + T_i`. -/
theorem boundary_succ (T0 Tmult : ℝ) (i : ℕ) :
    boundary T0 Tmult (i + 1) = boundary T0 Tmult i + period T0 Tmult i := by
  unfold boundary
  rw [Finset.sum_range_succ]

theorem boundary_one (T0 Tmult : ℝ) : boundary T0 Tmult 1 = T0 := by
  simp [boundary, period]

/-- With positive periods the restart epochs strictly increase. -/
theorem boundary_strictMono (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult) :
    StrictMono (boundary T0 Tmult) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [boundary_succ]
  linarith [period_pos T0 Tmult hT hm i]

theorem boundary_lt_succ (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult) (i : ℕ) :
    boundary T0 Tmult i < boundary T0 Tmult (i + 1) :=
  boundary_strictMono T0 Tmult hT hm (Nat.lt_succ_self i)

/-- Closed form of the restart epochs: `S_i (1 - T_mult) = T_0 (1 - T_mult^i)`. -/
theorem boundary_mul_one_sub (T0 Tmult : ℝ) (i : ℕ) :
    boundary T0 Tmult i * (1 - Tmult) = T0 * (1 - Tmult ^ i) := by
  induction i with
  | zero =>
      rw [boundary_zero, pow_zero]
      ring
  | succ i ih =>
      rw [boundary_succ, add_mul, ih]
      unfold period
      ring

/-- With `1 ≤ T_mult` every period is at least `T_0`, so `S_i ≥ i T_0`. -/
theorem index_mul_le_boundary (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 1 ≤ Tmult) (i : ℕ) :
    (i : ℝ) * T0 ≤ boundary T0 Tmult i := by
  induction i with
  | zero =>
      simp [boundary_zero]
  | succ i ih =>
      rw [boundary_succ, Nat.cast_succ, add_mul, one_mul]
      have hpow : (1 : ℝ) ≤ Tmult ^ i := one_le_pow₀ hm
      have hp : T0 * 1 ≤ period T0 Tmult i := mul_le_mul_of_nonneg_left hpow hT.le
      rw [mul_one] at hp
      linarith

/-- With `0 < T_mult < 1` the restart epochs stay below `T_0 / (1 - T_mult)`. -/
theorem boundary_lt_of_lt_one (T0 Tmult : ℝ) (hT : 0 < T0) (hm0 : 0 < Tmult) (hm1 : Tmult < 1)
    (i : ℕ) : boundary T0 Tmult i < T0 / (1 - Tmult) := by
  have h1 : 0 < 1 - Tmult := sub_pos.mpr hm1
  rw [lt_div_iff₀ h1, boundary_mul_one_sub]
  nlinarith [mul_pos hT (pow_pos hm0 i)]

/-! ### Runs -/

/-- Run `i` covers the real epochs `(S_i, S_{i+1}]`: the epoch that completes the run belongs to
it, as in Appendix C. -/
def InRun (T0 Tmult : ℝ) (i : ℕ) (e : ℝ) : Prop :=
  boundary T0 Tmult i < e ∧ e ≤ boundary T0 Tmult (i + 1)

/-- With positive periods an epoch lies in at most one run. -/
theorem inRun_unique (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult) {i j : ℕ} {e : ℝ}
    (hi : InRun T0 Tmult i e) (hj : InRun T0 Tmult j e) : i = j := by
  have hmono := (boundary_strictMono T0 Tmult hT hm).monotone
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hle := hmono (show i + 1 ≤ j by omega)
    linarith [hi.2, hj.1]
  · have hle := hmono (show j + 1 ≤ i by omega)
    linarith [hj.2, hi.1]

/-- The restart epoch `S_{i+1}` is the last epoch of run `i`. -/
theorem inRun_boundary_succ (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult) (i : ℕ) :
    InRun T0 Tmult i (boundary T0 Tmult (i + 1)) :=
  ⟨boundary_lt_succ T0 Tmult hT hm i, le_rfl⟩

/-- A positive epoch that some restart epoch reaches lies in a run. -/
theorem exists_inRun_of_le_boundary (T0 Tmult e : ℝ) (he : 0 < e) (j : ℕ)
    (hj : e ≤ boundary T0 Tmult j) : ∃ i, InRun T0 Tmult i e := by
  classical
  have hex : ∃ k, e ≤ boundary T0 Tmult k := ⟨j, hj⟩
  have hspec := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, boundary_zero] at hspec
      linarith
    · exact h0
  refine ⟨Nat.find hex - 1, ?_, ?_⟩
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    exact not_le.mp hmin
  · rw [Nat.sub_add_cancel (show 1 ≤ Nat.find hex by omega)]
    exact hspec

/-- With `0 < T_0` and `1 ≤ T_mult`, every positive epoch lies in a run. -/
theorem exists_inRun (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 1 ≤ Tmult) {e : ℝ} (he : 0 < e) :
    ∃ i, InRun T0 Tmult i e := by
  obtain ⟨j, hj⟩ := exists_nat_ge (e / T0)
  have h1 : e ≤ (j : ℝ) * T0 := by
    rwa [div_le_iff₀ hT] at hj
  exact exists_inRun_of_le_boundary T0 Tmult e he j
    (h1.trans (index_mul_le_boundary T0 Tmult hT hm j))

/-- Run-index existence and uniqueness for every positive epoch, with `0 < T_0`, `1 ≤ T_mult`. -/
theorem existsUnique_inRun (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 1 ≤ Tmult) {e : ℝ} (he : 0 < e) :
    ∃! i, InRun T0 Tmult i e := by
  obtain ⟨i, hi⟩ := exists_inRun T0 Tmult hT hm he
  exact ⟨i, hi, fun j hj => inRun_unique T0 Tmult hT (by linarith) hj hi⟩

/-- With `0 < T_mult < 1`, epochs from `T_0 / (1 - T_mult)` on lie in no run, so existence for
every positive epoch needs unbounded restart epochs. -/
theorem not_inRun_of_lt_one (T0 Tmult : ℝ) (hT : 0 < T0) (hm0 : 0 < Tmult) (hm1 : Tmult < 1)
    {e : ℝ} (he : T0 / (1 - Tmult) ≤ e) (i : ℕ) : ¬ InRun T0 Tmult i e := by
  intro h
  have hlt := boundary_lt_of_lt_one T0 Tmult hT hm0 hm1 (i + 1)
  linarith [h.2]

/-! ### The epoch-indexed schedule -/

open Classical in
/-- The run of epoch `e`: the least `i` with `e ≤ S_{i+1}`, and `0` if there is none. For an
epoch of a run it is that run (`runIndex_eq_of_inRun`); epochs `e ≤ 0` get run `0`. -/
def runIndex (T0 Tmult e : ℝ) : ℕ :=
  if h : ∃ i, e ≤ boundary T0 Tmult (i + 1) then Nat.find h else 0

open Classical in
theorem runIndex_eq_of_inRun (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult) {i : ℕ} {e : ℝ}
    (h : InRun T0 Tmult i e) : runIndex T0 Tmult e = i := by
  have hex : ∃ j, e ≤ boundary T0 Tmult (j + 1) := ⟨i, h.2⟩
  rw [runIndex, dite_eq_left hex]
  apply le_antisymm (Nat.find_min' hex h.2)
  by_contra hlt
  have hlt' : Nat.find hex + 1 ≤ i := by omega
  have hmono := (boundary_strictMono T0 Tmult hT hm).monotone hlt'
  have hspec := Nat.find_spec hex
  linarith [h.1]

open Classical in
theorem runIndex_of_nonpos (T0 Tmult : ℝ) (hT : 0 < T0) {e : ℝ} (he : e ≤ 0) :
    runIndex T0 Tmult e = 0 := by
  have h0 : e ≤ boundary T0 Tmult (0 + 1) := by
    rw [zero_add, boundary_one]
    linarith
  have hex : ∃ j, e ≤ boundary T0 Tmult (j + 1) := ⟨0, h0⟩
  rw [runIndex, dite_eq_left hex]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' hex h0)

/-- `T_cur` at epoch `e`: the epochs performed since the last restart, `e - S_i` in run `i`. -/
def epochTcur (T0 Tmult e : ℝ) : ℝ := e - boundary T0 Tmult (runIndex T0 Tmult e)

/-- The period `T_i` of the run of epoch `e`. -/
def epochPeriod (T0 Tmult e : ℝ) : ℝ := period T0 Tmult (runIndex T0 Tmult e)

/-- The epoch-indexed schedule multiplier: Eq. (14) with the fixed ranges `etaMin`, `etaMax`
(TeX 937 keeps them fixed across restarts) at `T_cur = epochTcur` and the period of the run.
Eq. (15) is the case `etaMin = 0`, `etaMax = 1`. -/
def epochSchedule (etaMin etaMax T0 Tmult e : ℝ) : ℝ :=
  cosineAnnealing etaMin etaMax (epochTcur T0 Tmult e) (epochPeriod T0 Tmult e)

theorem epochTcur_of_inRun (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult) {i : ℕ} {e : ℝ}
    (h : InRun T0 Tmult i e) : epochTcur T0 Tmult e = e - boundary T0 Tmult i := by
  unfold epochTcur
  rw [runIndex_eq_of_inRun T0 Tmult hT hm h]

theorem epochPeriod_of_inRun (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult) {i : ℕ} {e : ℝ}
    (h : InRun T0 Tmult i e) : epochPeriod T0 Tmult e = period T0 Tmult i := by
  unfold epochPeriod
  rw [runIndex_eq_of_inRun T0 Tmult hT hm h]

/-- In run `i` the schedule is Eq. (14) at `T_cur = e - S_i` with period `T_i`. -/
theorem epochSchedule_of_inRun (etaMin etaMax T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult)
    {i : ℕ} {e : ℝ} (h : InRun T0 Tmult i e) :
    epochSchedule etaMin etaMax T0 Tmult e =
      cosineAnnealing etaMin etaMax (e - boundary T0 Tmult i) (period T0 Tmult i) := by
  unfold epochSchedule
  rw [epochTcur_of_inRun T0 Tmult hT hm h, epochPeriod_of_inRun T0 Tmult hT hm h]

/-- In run `i`, `0 < T_cur ≤ T_i`: at an epoch of a run `T_cur` never takes the value `0`. -/
theorem epochTcur_mem (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult) {i : ℕ} {e : ℝ}
    (h : InRun T0 Tmult i e) :
    0 < epochTcur T0 Tmult e ∧ epochTcur T0 Tmult e ≤ period T0 Tmult i := by
  rw [epochTcur_of_inRun T0 Tmult hT hm h]
  have hs := boundary_succ T0 Tmult i
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- Within a run `T_cur` advances exactly by the epochs performed (TeX 933). -/
theorem epochTcur_sub (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult) {i : ℕ} {e₁ e₂ : ℝ}
    (h₁ : InRun T0 Tmult i e₁) (h₂ : InRun T0 Tmult i e₂) :
    epochTcur T0 Tmult e₂ - epochTcur T0 Tmult e₁ = e₂ - e₁ := by
  rw [epochTcur_of_inRun T0 Tmult hT hm h₁, epochTcur_of_inRun T0 Tmult hT hm h₂]
  ring

/-- The restart rule (TeX 944): at the last epoch `S_{i+1}` of run `i`, `T_cur = T_i`. -/
theorem epochTcur_run_end (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult) (i : ℕ) :
    epochTcur T0 Tmult (boundary T0 Tmult (i + 1)) = period T0 Tmult i := by
  rw [epochTcur_of_inRun T0 Tmult hT hm (inRun_boundary_succ T0 Tmult hT hm i), boundary_succ]
  ring

/-- After the restart the period is multiplied by `T_mult`: the period at every epoch of run
`i + 1` is `T_mult` times the period at the restart epoch `S_{i+1}`. -/
theorem epochPeriod_after_restart (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult) {i : ℕ} {e : ℝ}
    (h : InRun T0 Tmult (i + 1) e) :
    epochPeriod T0 Tmult e = epochPeriod T0 Tmult (boundary T0 Tmult (i + 1)) * Tmult := by
  rw [epochPeriod_of_inRun T0 Tmult hT hm h,
    epochPeriod_of_inRun T0 Tmult hT hm (inRun_boundary_succ T0 Tmult hT hm i), period_succ]

/-- Eq. (14) gives `etaMin` at the last epoch of every run. -/
theorem epochSchedule_run_end (etaMin etaMax T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult)
    (i : ℕ) : epochSchedule etaMin etaMax T0 Tmult (boundary T0 Tmult (i + 1)) = etaMin := by
  rw [epochSchedule_of_inRun etaMin etaMax T0 Tmult hT hm (inRun_boundary_succ T0 Tmult hT hm i),
    boundary_succ T0 Tmult i, add_sub_cancel_left]
  exact cosineAnnealing_end etaMin etaMax _ (period_pos T0 Tmult hT hm i).ne'

/-- The same at every positive restart epoch `S_j`. -/
theorem epochSchedule_boundary (etaMin etaMax T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult)
    {j : ℕ} (hj : 0 < j) : epochSchedule etaMin etaMax T0 Tmult (boundary T0 Tmult j) = etaMin := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact epochSchedule_run_end etaMin etaMax T0 Tmult hT hm i

/-- At epoch `0` the schedule starts at `etaMax`. -/
theorem epochSchedule_zero (etaMin etaMax T0 Tmult : ℝ) (hT : 0 < T0) :
    epochSchedule etaMin etaMax T0 Tmult 0 = etaMax := by
  unfold epochSchedule epochTcur epochPeriod
  rw [runIndex_of_nonpos T0 Tmult hT le_rfl, boundary_zero, sub_zero]
  exact cosineAnnealing_start etaMin etaMax _

/-- Within run `i` the schedule decays strictly when `etaMin < etaMax` (TeX 925). -/
theorem epochSchedule_strictAntiOn (etaMin etaMax T0 Tmult : ℝ) (h : etaMin < etaMax)
    (hT : 0 < T0) (hm : 0 < Tmult) (i : ℕ) :
    StrictAntiOn (epochSchedule etaMin etaMax T0 Tmult)
      (Set.Ioc (boundary T0 Tmult i) (boundary T0 Tmult (i + 1))) := by
  intro x hx y hy hxy
  rw [epochSchedule_of_inRun etaMin etaMax T0 Tmult hT hm (show InRun T0 Tmult i x from hx),
    epochSchedule_of_inRun etaMin etaMax T0 Tmult hT hm (show InRun T0 Tmult i y from hy)]
  have hP := period_pos T0 Tmult hT hm i
  have hs := boundary_succ T0 Tmult i
  have hxm : x - boundary T0 Tmult i ∈ Set.Icc (0 : ℝ) (period T0 Tmult i) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hym : y - boundary T0 Tmult i ∈ Set.Icc (0 : ℝ) (period T0 Tmult i) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact cosineAnnealing_strictAntiOn etaMin etaMax (period T0 Tmult i) h hP hxm hym
    (by linarith)

/-- At every epoch of a run the value is below `etaMax` when `etaMin < etaMax`: the restart value
`etaMax` is not attained at any epoch of a run. With `0 < T0` and `1 ≤ Tmult` every positive epoch
lies in a run (`exists_inRun`). -/
theorem epochSchedule_lt_etaMax (etaMin etaMax T0 Tmult : ℝ) (h : etaMin < etaMax)
    (hT : 0 < T0) (hm : 0 < Tmult) {i : ℕ} {e : ℝ} (hrun : InRun T0 Tmult i e) :
    epochSchedule etaMin etaMax T0 Tmult e < etaMax := by
  rw [epochSchedule_of_inRun etaMin etaMax T0 Tmult hT hm hrun]
  have hP := period_pos T0 Tmult hT hm i
  have hs := boundary_succ T0 Tmult i
  have hlt : cosineAnnealing etaMin etaMax (e - boundary T0 Tmult i) (period T0 Tmult i) <
      cosineAnnealing etaMin etaMax 0 (period T0 Tmult i) :=
    cosineAnnealing_strictAntiOn etaMin etaMax (period T0 Tmult i) h hP
      ⟨le_rfl, hP.le⟩ ⟨by linarith [hrun.1], by linarith [hrun.2]⟩ (by linarith [hrun.1])
  rw [cosineAnnealing_start] at hlt
  exact hlt

/-- The reset to `etaMax` at a restart epoch is a right limit: as `e` decreases to `S_i`, the
schedule tends to `etaMax` (TeX 959: resetting `T_cur = 0` resets the multiplier to `1`). -/
theorem epochSchedule_tendsto_restart (etaMin etaMax T0 Tmult : ℝ) (hT : 0 < T0)
    (hm : 0 < Tmult) (i : ℕ) :
    Filter.Tendsto (epochSchedule etaMin etaMax T0 Tmult)
      (nhdsWithin (boundary T0 Tmult i) (Set.Ioi (boundary T0 Tmult i))) (nhds etaMax) := by
  have hcont : Continuous (fun e : ℝ =>
      cosineAnnealing etaMin etaMax (e - boundary T0 Tmult i) (period T0 Tmult i)) := by
    unfold cosineAnnealing cosineMultiplier
    fun_prop
  have hlim : Filter.Tendsto (fun e : ℝ =>
      cosineAnnealing etaMin etaMax (e - boundary T0 Tmult i) (period T0 Tmult i))
      (nhdsWithin (boundary T0 Tmult i) (Set.Ioi (boundary T0 Tmult i))) (nhds etaMax) := by
    have h0 := hcont.tendsto (boundary T0 Tmult i)
    simp only [sub_self, cosineAnnealing_start] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (boundary_lt_succ T0 Tmult hT hm i)] with e he
  exact (epochSchedule_of_inRun etaMin etaMax T0 Tmult hT hm (i := i) (e := e)
    ⟨he.1, he.2.le⟩).symm

/-! ### The left-closed assignment, for comparison -/

/-- The other assignment of the restart epochs: run `i` covers `[S_i, S_{i+1})`, so the epoch that
completes a run is evaluated after the reset. -/
def InRunLeftClosed (T0 Tmult : ℝ) (i : ℕ) (e : ℝ) : Prop :=
  boundary T0 Tmult i ≤ e ∧ e < boundary T0 Tmult (i + 1)

theorem inRunLeftClosed_unique (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult) {i j : ℕ} {e : ℝ}
    (hi : InRunLeftClosed T0 Tmult i e) (hj : InRunLeftClosed T0 Tmult j e) : i = j := by
  have hmono := (boundary_strictMono T0 Tmult hT hm).monotone
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hle := hmono (show i + 1 ≤ j by omega)
    linarith [hi.2, hj.1]
  · have hle := hmono (show j + 1 ≤ i by omega)
    linarith [hj.2, hi.1]

open Classical in
/-- The run of epoch `e` in the left-closed assignment: the least `i` with `e < S_{i+1}`. -/
def runIndexLeftClosed (T0 Tmult e : ℝ) : ℕ :=
  if h : ∃ i, e < boundary T0 Tmult (i + 1) then Nat.find h else 0

open Classical in
theorem runIndexLeftClosed_eq_of_inRun (T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult) {i : ℕ}
    {e : ℝ} (h : InRunLeftClosed T0 Tmult i e) : runIndexLeftClosed T0 Tmult e = i := by
  have hex : ∃ j, e < boundary T0 Tmult (j + 1) := ⟨i, h.2⟩
  rw [runIndexLeftClosed, dite_eq_left hex]
  apply le_antisymm (Nat.find_min' hex h.2)
  by_contra hlt
  have hlt' : Nat.find hex + 1 ≤ i := by omega
  have hmono := (boundary_strictMono T0 Tmult hT hm).monotone hlt'
  have hspec := Nat.find_spec hex
  linarith [h.1]

/-- Eq. (14) in the left-closed assignment. -/
def epochScheduleLeftClosed (etaMin etaMax T0 Tmult e : ℝ) : ℝ :=
  cosineAnnealing etaMin etaMax (e - boundary T0 Tmult (runIndexLeftClosed T0 Tmult e))
    (period T0 Tmult (runIndexLeftClosed T0 Tmult e))

theorem epochScheduleLeftClosed_of_inRun (etaMin etaMax T0 Tmult : ℝ) (hT : 0 < T0)
    (hm : 0 < Tmult) {i : ℕ} {e : ℝ} (h : InRunLeftClosed T0 Tmult i e) :
    epochScheduleLeftClosed etaMin etaMax T0 Tmult e =
      cosineAnnealing etaMin etaMax (e - boundary T0 Tmult i) (period T0 Tmult i) := by
  unfold epochScheduleLeftClosed
  rw [runIndexLeftClosed_eq_of_inRun T0 Tmult hT hm h]

/-- The left-closed assignment gives `etaMax`, not `etaMin`, at every restart epoch `S_i`. -/
theorem epochScheduleLeftClosed_boundary (etaMin etaMax T0 Tmult : ℝ) (hT : 0 < T0)
    (hm : 0 < Tmult) (i : ℕ) :
    epochScheduleLeftClosed etaMin etaMax T0 Tmult (boundary T0 Tmult i) = etaMax := by
  rw [epochScheduleLeftClosed_of_inRun etaMin etaMax T0 Tmult hT hm (i := i)
      (e := boundary T0 Tmult i) ⟨le_rfl, boundary_lt_succ T0 Tmult hT hm i⟩, sub_self]
  exact cosineAnnealing_start etaMin etaMax _

/-- With distinct ranges the left-closed assignment never attains `etaMin` at an epoch of a run. -/
theorem epochScheduleLeftClosed_ne_etaMin (etaMin etaMax T0 Tmult : ℝ) (h : etaMin ≠ etaMax)
    (hT : 0 < T0) (hm : 0 < Tmult) {i : ℕ} {e : ℝ} (hrun : InRunLeftClosed T0 Tmult i e) :
    epochScheduleLeftClosed etaMin etaMax T0 Tmult e ≠ etaMin := by
  rw [epochScheduleLeftClosed_of_inRun etaMin etaMax T0 Tmult hT hm hrun]
  have hP := period_pos T0 Tmult hT hm i
  have hs := boundary_succ T0 Tmult i
  intro heq
  have hend := (cosineAnnealing_eq_etaMin_iff etaMin etaMax (e - boundary T0 Tmult i)
    (period T0 Tmult i) h hP ⟨by linarith [hrun.1], by linarith [hrun.2]⟩).mp heq
  linarith [hrun.2]

/-- The two assignments agree strictly inside every run. -/
theorem epochSchedule_eq_leftClosed (etaMin etaMax T0 Tmult : ℝ) (hT : 0 < T0) (hm : 0 < Tmult)
    {i : ℕ} {e : ℝ} (h₁ : boundary T0 Tmult i < e) (h₂ : e < boundary T0 Tmult (i + 1)) :
    epochSchedule etaMin etaMax T0 Tmult e = epochScheduleLeftClosed etaMin etaMax T0 Tmult e := by
  rw [epochSchedule_of_inRun etaMin etaMax T0 Tmult hT hm (i := i) (e := e) ⟨h₁, h₂.le⟩,
    epochScheduleLeftClosed_of_inRun etaMin etaMax T0 Tmult hT hm (i := i) (e := e) ⟨h₁.le, h₂⟩]

/-! ### Appendix C -/

/-- The values printed in Appendix C (TeX 958-959) for a schedule `η` of epochs with restart
epochs `S`: the runs end at epochs 100, 300, 700 and 1500 (`S_1, ..., S_4`) and `η` is `0` at
these epochs. -/
def AppendixCValues (η : ℝ → ℝ) (S : ℕ → ℝ) : Prop :=
  S 1 = 100 ∧ S 2 = 300 ∧ S 3 = 700 ∧ S 4 = 1500 ∧
    η 100 = 0 ∧ η 300 = 0 ∧ η 700 = 0 ∧ η 1500 = 0

/-- `T_0 = 100`, `T_mult = 2`: `S_i = 100 (2^i - 1)`. -/
theorem appendixC_boundary (i : ℕ) : boundary 100 2 i = 100 * (2 ^ i - 1) := by
  have h := boundary_mul_one_sub 100 2 i
  linarith

theorem appendixC_boundaries :
    boundary 100 2 1 = 100 ∧ boundary 100 2 2 = 300 ∧ boundary 100 2 3 = 700 ∧
      boundary 100 2 4 = 1500 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [appendixC_boundary] <;> norm_num

/-- The Appendix C instance in the epoch-indexed reading: runs end at epochs 100, 300, 700 and
1500 with Eq. (15) equal to `0` there and at the end of every run; `T_1 = 200`; the multiplier
tends to `1` just after every restart, while it stays below `1` at every epoch of a run. -/
theorem appendixC_instance :
    AppendixCValues (epochSchedule 0 1 100 2) (boundary 100 2) ∧
      period 100 2 1 = 200 ∧
      (∀ i : ℕ, epochSchedule 0 1 100 2 (boundary 100 2 (i + 1)) = 0) ∧
      (∀ i : ℕ, Filter.Tendsto (epochSchedule 0 1 100 2)
        (nhdsWithin (boundary 100 2 i) (Set.Ioi (boundary 100 2 i))) (nhds 1)) ∧
      (∀ (i : ℕ) (e : ℝ), InRun 100 2 i e → epochSchedule 0 1 100 2 e < 1) := by
  have hT : (0 : ℝ) < 100 := by norm_num
  have hm : (0 : ℝ) < 2 := by norm_num
  obtain ⟨h1, h2, h3, h4⟩ := appendixC_boundaries
  have z1 := epochSchedule_boundary 0 1 100 2 hT hm (show 0 < 1 by norm_num)
  have z2 := epochSchedule_boundary 0 1 100 2 hT hm (show 0 < 2 by norm_num)
  have z3 := epochSchedule_boundary 0 1 100 2 hT hm (show 0 < 3 by norm_num)
  have z4 := epochSchedule_boundary 0 1 100 2 hT hm (show 0 < 4 by norm_num)
  rw [h1] at z1
  rw [h2] at z2
  rw [h3] at z3
  rw [h4] at z4
  refine ⟨⟨h1, h2, h3, h4, z1, z2, z3, z4⟩, ?_, fun i => ?_, fun i => ?_, fun i e he => ?_⟩
  · unfold period
    norm_num
  · exact epochSchedule_run_end 0 1 100 2 hT hm i
  · exact epochSchedule_tendsto_restart 0 1 100 2 hT hm i
  · exact epochSchedule_lt_etaMax 0 1 100 2 (by norm_num) hT hm he

end PaperSchedule
end AdamW
