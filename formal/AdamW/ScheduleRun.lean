import AdamW.ScheduleProperties

/-! Consecutive exact-real calls of the existing cosine scheduler. The natural
parameters describe a fresh active run; they do not attest source execution. -/

noncomputable section

namespace AdamW
namespace ScheduleRun

open ScheduleProperties

/-- One-based epoch for a one-based call number. Results about calls require `c > 0`. -/
def epochAt (N c : ℕ) : ℕ := (c - 1) / N + 1

def epochSequence (N calls : ℕ) : List ℝ :=
  (List.range calls).map (fun k => (epochAt N (k + 1) : ℝ))

def initialState (T0 : ℕ) : ScheduleState := ⟨0, T0, 1 + (T0 : ℝ)⟩

/-- This is the existing finite iterate, not a closed-form replacement scheduler. -/
def stateAfter (N T0 m calls : ℕ) : ScheduleState :=
  scheduleIterate true N m (epochSequence N calls) (initialState T0)

def cycleLength (T0 m i : ℕ) : ℕ := T0 * m ^ i

/-- Epochs completed at the beginning of cycle `i`; cycle zero begins at zero. -/
def boundary (T0 m i : ℕ) : ℕ := ∑ j ∈ Finset.range i, cycleLength T0 m j

def restartAt (N T0 m c : ℕ) : Prop :=
  restartCondition (epochAt N c) N (stateAfter N T0 m (c - 1))

def returnedMultiplier (N T0 m c : ℕ) : ℝ :=
  (scheduleCall true (epochAt N c) N m (stateAfter N T0 m (c - 1))).2

def currentDecay (lam : ℝ) (N T0 m c : ℕ) : ℝ :=
  decayAfterCall lam true (epochAt N c) N m (stateAfter N T0 m (c - 1))

theorem epochAt_succ (N c : ℕ) : epochAt N (c + 1) = c / N + 1 := by
  simp [epochAt]

theorem epochAt_block (N e k : ℕ) (hN : 0 < N) (hk : k < N) :
    epochAt N (e * N + k + 1) = e + 1 := by
  simp only [epochAt, Nat.add_sub_cancel]
  rw [Nat.add_comm (e * N) k, Nat.add_mul_div_right k e hN, Nat.div_eq_of_lt hk]
  simp

theorem epochAt_boundary (N e : ℕ) (hN : 0 < N) :
    epochAt N (e * N + 1) = e + 1 := by
  simpa using epochAt_block N e 0 hN hN

theorem epochAt_end (N e : ℕ) (hN : 0 < N) (he : 0 < e) :
    epochAt N (e * N) = e := by
  have hm : e * N = (e - 1) * N + (N - 1) + 1 := by
    have := Nat.sub_add_cancel (by omega : 1 ≤ e)
    have := Nat.sub_add_cancel (by omega : 1 ≤ N)
    nlinarith
  rw [hm, epochAt_block N (e - 1) (N - 1) hN (by omega)]
  omega

theorem epochAt_eq_iff (N c e : ℕ) (hN : 0 < N) (hc : 0 < c) (he : 0 < e) :
    epochAt N c = e ↔ (e - 1) * N < c ∧ c ≤ e * N := by
  have hdiv : ((c - 1) / N) * N + (c - 1) % N = c - 1 := by
    simpa [mul_comm] using Nat.div_add_mod (c - 1) N
  have hmod := Nat.mod_lt (c - 1) hN
  constructor
  · intro h
    have heq : (c - 1) / N + 1 = e := h
    have hmul : e * N = ((c - 1) / N) * N + N := by rw [← heq]; ring
    have hmul' : (e - 1) * N = ((c - 1) / N) * N := by congr 1; omega
    omega
  · rintro ⟨hl, hu⟩
    have hqlo : e - 1 ≤ (c - 1) / N := (Nat.le_div_iff_mul_le hN).mpr (by omega)
    have hqhi : (c - 1) / N < e := (Nat.div_lt_iff_lt_mul hN).mpr (by omega)
    dsimp [epochAt]
    omega

theorem epochSequence_length (N calls : ℕ) : (epochSequence N calls).length = calls := by
  simp [epochSequence]

theorem scheduleIterate_append (LRdec : Bool) (N m : ℝ) (xs ys : List ℝ)
    (s : ScheduleState) :
    scheduleIterate LRdec N m (xs ++ ys) s =
      scheduleIterate LRdec N m ys (scheduleIterate LRdec N m xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem stateAfter_zero (N T0 m : ℕ) : stateAfter N T0 m 0 = initialState T0 := rfl

theorem stateAfter_succ (N T0 m c : ℕ) :
    stateAfter N T0 m (c + 1) =
      sourceScheduleStep (c / N + 1 : ℕ) N m (stateAfter N T0 m c) := by
  simp only [stateAfter, epochSequence, List.range_succ, List.map_append,
    List.map_singleton, scheduleIterate_append, scheduleIterate, scheduleCall_true,
    epochAt_succ]

theorem stateAfter_call (N T0 m c : ℕ) (hc : 0 < c) :
    stateAfter N T0 m c =
      (scheduleCall true (epochAt N c) N m (stateAfter N T0 m (c - 1))).1 := by
  have h := stateAfter_succ N T0 m (c - 1)
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ c), epochAt, scheduleCall_true] using h

theorem stateAfter_invariant (N T0 m c : ℕ) (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) :
    ScheduleInvariant (stateAfter N T0 m c) := by
  apply scheduleIterate_invariant
  · exact_mod_cast hN
  · exact_mod_cast hm
  · exact ⟨le_rfl, zero_le_one, by simpa [initialState] using (show (0 : ℝ) < T0 by exact_mod_cast hT)⟩

@[simp] theorem cycleLength_zero (T0 m : ℕ) : cycleLength T0 m 0 = T0 := by
  simp [cycleLength]

theorem cycleLength_succ (T0 m i : ℕ) :
    cycleLength T0 m (i + 1) = cycleLength T0 m i * m := by
  simp [cycleLength, pow_succ, mul_assoc]

theorem cycleLength_pos (T0 m i : ℕ) (hT : 0 < T0) (hm : 0 < m) :
    0 < cycleLength T0 m i := mul_pos hT (pow_pos hm _)

@[simp] theorem boundary_zero (T0 m : ℕ) : boundary T0 m 0 = 0 := by
  simp [boundary]

theorem boundary_succ (T0 m i : ℕ) :
    boundary T0 m (i + 1) = boundary T0 m i + cycleLength T0 m i := by
  exact Finset.sum_range_succ _ _

@[simp] theorem boundary_one (T0 m : ℕ) : boundary T0 m 1 = T0 := by
  simp [boundary_succ]

theorem boundary_strictMono (T0 m : ℕ) (hT : 0 < T0) (hm : 0 < m) :
    StrictMono (boundary T0 m) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [boundary_succ]
  exact Nat.lt_add_of_pos_right (cycleLength_pos T0 m i hT hm)

theorem boundary_ge_index (T0 m i : ℕ) (hT : 0 < T0) (hm : 0 < m) :
    i ≤ boundary T0 m i := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [boundary_succ]
      have := cycleLength_pos T0 m i hT hm
      omega

/-- A fraction advances by one exact batch increment. The explicit alternative
permits phase one only when the epoch guard is false. -/
theorem step_fraction (N T k : ℕ) (epoch E m : ℝ) (hN : 0 < N) (hT : 0 < T)
    (hk : k + 1 ≤ T * N) (hguard : k + 1 < T * N ∨ epoch ≠ E) :
    sourceScheduleStep epoch N m ⟨(k : ℝ) / (T * N), T, E⟩ =
      ⟨((k : ℝ) + 1) / (T * N), T, E⟩ := by
  have hd : (0 : ℝ) < (T : ℝ) * N := mul_pos (by exact_mod_cast hT) (by exact_mod_cast hN)
  have ha : (k : ℝ) / ((T : ℝ) * N) + 1 / ((T : ℝ) * N) =
      ((k : ℝ) + 1) / ((T : ℝ) * N) := by ring
  have hle : ((k : ℝ) + 1) / ((T : ℝ) * N) ≤ 1 := by
    rw [div_le_one hd]
    exact_mod_cast hk
  have hn : ¬ restartCondition epoch N ⟨(k : ℝ) / (T * N), T, E⟩ := by
    rw [restartCondition_iff]
    dsimp
    rw [ha]
    intro h
    rcases hguard with hlt | he
    · have hltR : ((k : ℝ) + 1) / ((T : ℝ) * N) < 1 := by
        rw [div_lt_one hd]
        exact_mod_cast hlt
      exact (not_le_of_gt hltR) h.1
    · exact he h.2
  rw [sourceScheduleStep_no_restart _ _ _ _ hn]
  change (⟨min ((k : ℝ) / ((T : ℝ) * N) + 1 / ((T : ℝ) * N)) 1, T, E⟩ : ScheduleState) = _
  rw [ha, min_eq_left hle]

theorem stateAfter_first_cycle (N T0 m c : ℕ) (hN : 0 < N) (hT : 0 < T0)
    (hc : c ≤ T0 * N) :
    stateAfter N T0 m c = ⟨(c : ℝ) / (T0 * N), T0, 1 + (T0 : ℝ)⟩ := by
  induction c with
  | zero => simp [stateAfter_zero, initialState]
  | succ c ih =>
      rw [stateAfter_succ, ih (by omega)]
      have he : c / N < T0 := (Nat.div_lt_iff_lt_mul hN).mpr (by omega)
      have heR : ((c / N + 1 : ℕ) : ℝ) ≠ 1 + (T0 : ℝ) := by
        have : ((c / N : ℕ) : ℝ) < (T0 : ℝ) := by exact_mod_cast he
        push_cast
        linarith
      simpa only [Nat.cast_add, Nat.cast_one] using
        step_fraction N T0 c (c / N + 1 : ℕ) (1 + (T0 : ℝ)) m hN hT hc (Or.inr heR)

/-- Consecutive interior calls after a derived reset state. The global cycle
theorems below construct the required starting state from the initial recurrence. -/
theorem stateAfter_fraction_block (N T0 m base T k : ℕ) (E : ℝ)
    (hN : 0 < N) (hT : 0 < T)
    (hstart : stateAfter N T0 m (base + 1) = ⟨0, T, E⟩) (hk : k < T * N) :
    stateAfter N T0 m (base + 1 + k) = ⟨(k : ℝ) / (T * N), T, E⟩ := by
  induction k with
  | zero => simpa using hstart
  | succ k ih =>
      rw [show base + 1 + (k + 1) = (base + 1 + k) + 1 by omega,
        stateAfter_succ, ih (by omega)]
      simpa only [Nat.cast_add, Nat.cast_one] using
        step_fraction N T k ((base + 1 + k) / N + 1 : ℕ) E m hN hT
          (by omega) (Or.inl hk)

theorem step_last_fraction (N T : ℕ) (E m : ℝ) (hN : 0 < N) (hT : 0 < T) :
    sourceScheduleStep E N m ⟨((T * N - 1 : ℕ) : ℝ) / (T * N), T, E⟩ =
      ⟨0, (T : ℝ) * m, E + (T : ℝ) * m⟩ := by
  apply sourceScheduleStep_restart
  rw [restartCondition_iff]
  constructor
  · dsimp
    have hd : (0 : ℝ) < (T : ℝ) * N := mul_pos (by exact_mod_cast hT) (by exact_mod_cast hN)
    have hnum : ((T * N - 1 : ℕ) : ℝ) + 1 = (T : ℝ) * N := by
      exact_mod_cast Nat.sub_add_cancel (by nlinarith [mul_pos hT hN] : 1 ≤ T * N)
    rw [← add_div, hnum, div_self (ne_of_gt hd)]
  · rfl

theorem stateAfter_first_restart (N T0 m : ℕ) (hN : 0 < N) (hT : 0 < T0) :
    stateAfter N T0 m (T0 * N + 1) =
      ⟨0, (T0 : ℝ) * m, 1 + (T0 : ℝ) + (T0 : ℝ) * m⟩ := by
  rw [stateAfter_succ, stateAfter_first_cycle N T0 m (T0 * N) hN hT le_rfl,
    Nat.mul_div_cancel T0 hN]
  have hd : (T0 : ℝ) * N ≠ 0 := ne_of_gt (mul_pos (by exact_mod_cast hT) (by exact_mod_cast hN))
  simp only [Nat.cast_mul, div_self hd]
  apply sourceScheduleStep_restart
  rw [restartCondition_iff]
  constructor
  · dsimp
    have := one_div_pos.mpr (show (0 : ℝ) < (T0 : ℝ) * N by positivity)
    linarith
  · push_cast
    ring

/-- Every positive cycle starts by an actual reset of the existing recurrence. -/
theorem stateAfter_cycle_start (N T0 m i : ℕ) (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) :
    stateAfter N T0 m (boundary T0 m (i + 1) * N + 1) =
      ⟨0, cycleLength T0 m (i + 1), 1 + (boundary T0 m (i + 2) : ℝ)⟩ := by
  induction i with
  | zero =>
      simpa [boundary_succ, cycleLength_succ, Nat.cast_add, Nat.cast_mul, add_assoc]
        using stateAfter_first_restart N T0 m hN hT
  | succ i ih =>
      have hp := cycleLength_pos T0 m (i + 1) hT hm
      have hd : 0 < cycleLength T0 m (i + 1) * N := mul_pos hp hN
      have hlast := stateAfter_fraction_block N T0 m (boundary T0 m (i + 1) * N)
        (cycleLength T0 m (i + 1)) (cycleLength T0 m (i + 1) * N - 1)
        (1 + (boundary T0 m (i + 2) : ℝ)) hN hp ih (by omega)
      have hidx : boundary T0 m (i + 1) * N + 1 + (cycleLength T0 m (i + 1) * N - 1) =
          boundary T0 m (i + 2) * N := by
        rw [boundary_succ T0 m (i + 1), Nat.add_mul]
        omega
      rw [hidx] at hlast
      rw [show i + 1 + 1 = i + 2 by omega, stateAfter_succ, hlast,
        Nat.mul_div_cancel _ hN]
      have he : ((boundary T0 m (i + 2) + 1 : ℕ) : ℝ) =
          1 + (boundary T0 m (i + 2) : ℝ) := by push_cast; ring
      rw [he, step_last_fraction N (cycleLength T0 m (i + 1)) _ m hN hp]
      have hlen := cycleLength_succ T0 m (i + 1)
      have hsum := boundary_succ T0 m (i + 2)
      congr 1
      · exact_mod_cast hlen.symm
      · have hlenR : (cycleLength T0 m (i + 2) : ℝ) =
            (cycleLength T0 m (i + 1) : ℝ) * m := by exact_mod_cast hlen
        have hsumR : (boundary T0 m (i + 3) : ℝ) =
            (boundary T0 m (i + 2) : ℝ) + cycleLength T0 m (i + 2) := by exact_mod_cast hsum
        linarith

theorem stateAfter_later_cycle (N T0 m i k : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m)
    (hi : 0 < i) (hk : k < cycleLength T0 m i * N) :
    stateAfter N T0 m (boundary T0 m i * N + 1 + k) =
      ⟨(k : ℝ) / (cycleLength T0 m i * N), cycleLength T0 m i,
        1 + (boundary T0 m (i + 1) : ℝ)⟩ := by
  have hstart := stateAfter_cycle_start N T0 m (i - 1) hN hT hm
  have hi' : i - 1 + 1 = i := by omega
  rw [hi', show i - 1 + 2 = i + 1 by omega] at hstart
  exact stateAfter_fraction_block N T0 m (boundary T0 m i * N) (cycleLength T0 m i)
    k (1 + (boundary T0 m (i + 1) : ℝ)) hN (cycleLength_pos T0 m i hT hm) hstart hk

/-- Every positive call belongs to a cycle interval; positivity of the natural
periods makes the cumulative boundaries unbounded. -/
theorem exists_cycle_for_call (N T0 m c : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hc : 0 < c) :
    ∃ i, boundary T0 m i * N < c ∧ c ≤ boundary T0 m (i + 1) * N := by
  have hex : ∃ j, c ≤ boundary T0 m j * N := by
    refine ⟨c, ?_⟩
    have hle := boundary_ge_index T0 m c hT hm
    nlinarith
  have hspec := Nat.find_spec hex
  have hj : 0 < Nat.find hex := by
    by_contra h
    have hz : Nat.find hex = 0 := by omega
    simp [hz] at hspec
    omega
  refine ⟨Nat.find hex - 1, ?_, ?_⟩
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    omega
  · simpa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)] using hspec

theorem unique_cycle_for_call (N T0 m c i j : ℕ)
    (_hN : 0 < N) (hT : 0 < T0) (hm : 0 < m)
    (hi : boundary T0 m i * N < c ∧ c ≤ boundary T0 m (i + 1) * N)
    (hj : boundary T0 m j * N < c ∧ c ≤ boundary T0 m (j + 1) * N) : i = j := by
  have hs := (boundary_strictMono T0 m hT hm).monotone
  apply le_antisymm
  · by_contra h
    have hm' := Nat.mul_le_mul_right N (hs (show j + 1 ≤ i by omega))
    omega
  · by_contra h
    have hm' := Nat.mul_le_mul_right N (hs (show i + 1 ≤ j by omega))
    omega

/-- Absolute-call version of the later-cycle formula, with natural subtraction
only in the offset whose nonnegativity is enforced by the interval. -/
theorem stateAfter_later_interval (N T0 m i c : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hi : 0 < i)
    (hlo : boundary T0 m i * N < c) (hhi : c ≤ boundary T0 m (i + 1) * N) :
    stateAfter N T0 m c =
      ⟨((c - boundary T0 m i * N - 1 : ℕ) : ℝ) / (cycleLength T0 m i * N),
        cycleLength T0 m i, 1 + (boundary T0 m (i + 1) : ℝ)⟩ := by
  have hsum : boundary T0 m (i + 1) * N =
      boundary T0 m i * N + cycleLength T0 m i * N := by rw [boundary_succ, Nat.add_mul]
  have hk : c - boundary T0 m i * N - 1 < cycleLength T0 m i * N := by omega
  have he : boundary T0 m i * N + 1 + (c - boundary T0 m i * N - 1) = c := by omega
  simpa only [he] using stateAfter_later_cycle N T0 m i
    (c - boundary T0 m i * N - 1) hN hT hm hi hk

theorem restartAt_iff_phase_zero (N T0 m c : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hc : 0 < c) :
    restartAt N T0 m c ↔ (stateAfter N T0 m c).phase = 0 := by
  rw [stateAfter_call N T0 m c hc, scheduleCall_true]
  exact (sourceScheduleStep_phase_zero_iff (epochAt N c) N m _
    (by exact_mod_cast hN) (stateAfter_invariant N T0 m (c - 1) hN hT hm)).symm

/-- Restart calls are derived exactly, including the exclusion of cycle zero. -/
theorem restartAt_iff (N T0 m c : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hc : 0 < c) :
    restartAt N T0 m c ↔ ∃ i, 0 < i ∧ c = boundary T0 m i * N + 1 := by
  rw [restartAt_iff_phase_zero N T0 m c hN hT hm hc]
  constructor
  · intro hp
    obtain ⟨i, hlo, hhi⟩ := exists_cycle_for_call N T0 m c hN hT hm hc
    by_cases hi : i = 0
    · subst i
      have hhi' : c ≤ T0 * N := by simpa using hhi
      rw [stateAfter_first_cycle N T0 m c hN hT hhi'] at hp
      have hpos : (0 : ℝ) < (c : ℝ) / ((T0 : ℝ) * N) :=
        div_pos (by exact_mod_cast hc) (mul_pos (by exact_mod_cast hT) (by exact_mod_cast hN))
      exact False.elim ((ne_of_gt hpos) hp)
    · have hip : 0 < i := Nat.pos_of_ne_zero hi
      rw [stateAfter_later_interval N T0 m i c hN hT hm hip hlo hhi] at hp
      have hd : (cycleLength T0 m i : ℝ) * N ≠ 0 :=
        ne_of_gt (mul_pos (by exact_mod_cast cycleLength_pos T0 m i hT hm) (by exact_mod_cast hN))
      have hzR : ((c - boundary T0 m i * N - 1 : ℕ) : ℝ) = 0 :=
        (div_eq_zero_iff).mp hp |>.resolve_right hd
      have hz : c - boundary T0 m i * N - 1 = 0 := by exact_mod_cast hzR
      exact ⟨i, hip, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    have hstate := stateAfter_later_cycle N T0 m i 0 hN hT hm hi
      (mul_pos (cycleLength_pos T0 m i hT hm) hN)
    simpa using congrArg ScheduleState.phase hstate

theorem no_restart_first_cycle (N T0 m c : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hc : 0 < c) (hhi : c ≤ T0 * N) :
    ¬ restartAt N T0 m c := by
  rw [restartAt_iff_phase_zero N T0 m c hN hT hm hc,
    stateAfter_first_cycle N T0 m c hN hT hhi]
  change (c : ℝ) / ((T0 : ℝ) * N) ≠ 0
  exact ne_of_gt (div_pos (by exact_mod_cast hc)
    (mul_pos (by exact_mod_cast hT) (by exact_mod_cast hN)))

theorem restart_epoch (N T0 m i : ℕ) (hN : 0 < N) :
    epochAt N (boundary T0 m i * N + 1) = 1 + boundary T0 m i ∧
      (boundary T0 m i * N + 1 - 1) % N = 0 := by
  constructor
  · rw [epochAt_boundary N _ hN, Nat.add_comm]
  · simp

theorem no_phantom_initial_zero (N T0 m : ℕ) (hN : 0 < N) (hT : 0 < T0) :
    (stateAfter N T0 m 1).phase = 1 / ((T0 : ℝ) * N) ∧
      0 < (stateAfter N T0 m 1).phase := by
  rw [stateAfter_first_cycle N T0 m 1 hN hT (by nlinarith [mul_pos hT hN])]
  constructor
  · simp
  · simpa only [Nat.cast_one] using
      (show (0 : ℝ) < (1 : ℝ) / ((T0 : ℝ) * N) by positivity)

theorem returnedMultiplier_eq (N T0 m c : ℕ) (hc : 0 < c) :
    returnedMultiplier N T0 m c = cosineMultiplier (stateAfter N T0 m c).phase := by
  rw [stateAfter_call N T0 m c hc]
  rfl

theorem currentDecay_eq (lam : ℝ) (N T0 m c : ℕ) (hc : 0 < c) :
    currentDecay lam N T0 m c = returnedMultiplier N T0 m c *
      sourceNormalizedDecay lam N (stateAfter N T0 m c).epochsInCycle := by
  rw [stateAfter_call N T0 m c hc]
  rfl

theorem first_cycle_output (lam : ℝ) (N T0 m c : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hc : 0 < c) (hhi : c ≤ T0 * N) :
    returnedMultiplier N T0 m c = cosineMultiplier ((c : ℝ) / (T0 * N)) ∧
    currentDecay lam N T0 m c =
      cosineMultiplier ((c : ℝ) / (T0 * N)) * sourceNormalizedDecay lam N T0 := by
  rw [currentDecay_eq lam N T0 m c hc, returnedMultiplier_eq N T0 m c hc,
    stateAfter_first_cycle N T0 m c hN hT hhi]
  exact ⟨rfl, rfl⟩

theorem later_cycle_output (lam : ℝ) (N T0 m i k : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m)
    (hi : 0 < i) (hk : k < cycleLength T0 m i * N) :
    let c := boundary T0 m i * N + 1 + k
    returnedMultiplier N T0 m c = cosineMultiplier ((k : ℝ) / (cycleLength T0 m i * N)) ∧
    currentDecay lam N T0 m c = cosineMultiplier ((k : ℝ) / (cycleLength T0 m i * N)) *
      sourceNormalizedDecay lam N (cycleLength T0 m i) := by
  dsimp only
  rw [currentDecay_eq lam N T0 m _ (by omega), returnedMultiplier_eq N T0 m _ (by omega),
    stateAfter_later_cycle N T0 m i k hN hT hm hi hk]
  exact ⟨rfl, rfl⟩

theorem restart_output (lam : ℝ) (N T0 m i : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hi : 0 < i) :
    returnedMultiplier N T0 m (boundary T0 m i * N + 1) = 1 ∧
    currentDecay lam N T0 m (boundary T0 m i * N + 1) =
      sourceNormalizedDecay lam N (cycleLength T0 m i) := by
  simpa only [Nat.add_zero, Nat.cast_zero, zero_div, cosineMultiplier_zero, one_mul]
    using later_cycle_output lam N T0 m i 0 hN hT hm hi
      (mul_pos (cycleLength_pos T0 m i hT hm) hN)

theorem current_period_normalization (lam : ℝ) (N T0 m i c : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m)
    (hlo : boundary T0 m i * N < c) (hhi : c ≤ boundary T0 m (i + 1) * N) :
    sourceNormalizedDecay lam N (stateAfter N T0 m c).epochsInCycle =
      sourceNormalizedDecay lam N T0 / Real.sqrt ((m : ℝ) ^ i) := by
  have hperiod : (stateAfter N T0 m c).epochsInCycle = cycleLength T0 m i := by
    by_cases hi : i = 0
    · subst i
      have hhi' : c ≤ T0 * N := by simpa using hhi
      rw [stateAfter_first_cycle N T0 m c hN hT hhi']
      simp
    · rw [stateAfter_later_interval N T0 m i c hN hT hm (Nat.pos_of_ne_zero hi) hlo hhi]
  rw [hperiod]
  simp only [cycleLength, Nat.cast_mul, Nat.cast_pow]
  exact sourceNormalizedDecay_scale lam N T0 ((m : ℝ) ^ i)
    (by exact_mod_cast hN) (by exact_mod_cast hT) (pow_pos (by exact_mod_cast hm) _)

theorem first_cycle_end (N T0 m : ℕ) (hN : 0 < N) (hT : 0 < T0) :
    stateAfter N T0 m (T0 * N) = ⟨1, T0, 1 + (T0 : ℝ)⟩ ∧
      returnedMultiplier N T0 m (T0 * N) = 0 := by
  have hd : (T0 : ℝ) * N ≠ 0 := ne_of_gt (mul_pos (by exact_mod_cast hT) (by exact_mod_cast hN))
  rw [returnedMultiplier_eq N T0 m _ (mul_pos hT hN),
    stateAfter_first_cycle N T0 m (T0 * N) hN hT le_rfl]
  simp [Nat.cast_mul, hd, cosineMultiplier_one]

theorem later_cycle_end (N T0 m i : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hi : 0 < i) :
    stateAfter N T0 m (boundary T0 m (i + 1) * N) =
      ⟨1 - 1 / ((cycleLength T0 m i : ℝ) * N), cycleLength T0 m i,
        1 + (boundary T0 m (i + 1) : ℝ)⟩ := by
  have hp := cycleLength_pos T0 m i hT hm
  have hd : 0 < cycleLength T0 m i * N := mul_pos hp hN
  have h := stateAfter_later_cycle N T0 m i (cycleLength T0 m i * N - 1)
    hN hT hm hi (by omega)
  have hidx : boundary T0 m i * N + 1 + (cycleLength T0 m i * N - 1) =
      boundary T0 m (i + 1) * N := by
    rw [boundary_succ T0 m i, Nat.add_mul]
    omega
  rw [hidx] at h
  rw [h]
  have hdR : (cycleLength T0 m i : ℝ) * N ≠ 0 := by positivity
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ cycleLength T0 m i * N), Nat.cast_mul, Nat.cast_one]
  field_simp

theorem later_cycle_end_phase_lt_one (N T0 m i : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hi : 0 < i) :
    (stateAfter N T0 m (boundary T0 m (i + 1) * N)).phase < 1 := by
  rw [later_cycle_end N T0 m i hN hT hm hi]
  have hd : (0 : ℝ) < (cycleLength T0 m i : ℝ) * N :=
    mul_pos (by exact_mod_cast cycleLength_pos T0 m i hT hm) (by exact_mod_cast hN)
  dsimp
  linarith [one_div_pos.mpr hd]

/-- Epoch-end eligibility for a position immediately before a restart. This is
a mathematical position predicate, not the source's best-model save policy. -/
theorem epoch_end_before_restart_iff (N T0 m e : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) :
    restartAt N T0 m (e * N + 1) ↔ ∃ i, 0 < i ∧ e = boundary T0 m i := by
  rw [restartAt_iff N T0 m (e * N + 1) hN hT hm (by omega)]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, Nat.eq_of_mul_eq_mul_right hN (by omega)⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

theorem cycle_end_epoch (N T0 m i : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) :
    epochAt N (boundary T0 m (i + 1) * N) = boundary T0 m (i + 1) ∧
    epochAt N (boundary T0 m (i + 1) * N + 1) = boundary T0 m (i + 1) + 1 ∧
    restartAt N T0 m (boundary T0 m (i + 1) * N + 1) := by
  have hp : 0 < boundary T0 m (i + 1) := by
    have := boundary_ge_index T0 m (i + 1) hT hm
    omega
  exact ⟨epochAt_end N _ hN hp, epochAt_boundary N _ hN,
    (restartAt_iff N T0 m _ hN hT hm (by omega)).mpr ⟨i + 1, by omega, rfl⟩⟩

theorem cosineMultiplier_pos_of_phase_lt_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 < cosineMultiplier p := by
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hp0) (le_refl Real.pi)
    (show Real.pi * p < Real.pi by nlinarith [Real.pi_pos])
  rw [Real.cos_pi] at hcos
  dsimp [cosineMultiplier]
  linarith

theorem cosineMultiplier_eq_zero_iff (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    cosineMultiplier p = 0 ↔ p = 1 := by
  constructor
  · intro h
    by_contra hn
    have := cosineMultiplier_pos_of_phase_lt_one p hp0 (lt_of_le_of_ne hp1 hn)
    linarith
  · rintro rfl
    exact cosineMultiplier_one

theorem later_cycle_phase_lt_one (N T0 m i k : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hi : 0 < i)
    (hk : k < cycleLength T0 m i * N) :
    (stateAfter N T0 m (boundary T0 m i * N + 1 + k)).phase < 1 := by
  rw [stateAfter_later_cycle N T0 m i k hN hT hm hi hk]
  change (k : ℝ) / ((cycleLength T0 m i : ℝ) * N) < 1
  rw [div_lt_one (mul_pos (by exact_mod_cast cycleLength_pos T0 m i hT hm) (by exact_mod_cast hN))]
  exact_mod_cast hk

/-- In this invocation, phase one is emitted only at the end of the initial cycle. -/
theorem phase_eq_one_iff (N T0 m c : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hc : 0 < c) :
    (stateAfter N T0 m c).phase = 1 ↔ c = T0 * N := by
  constructor
  · intro hp
    obtain ⟨i, hlo, hhi⟩ := exists_cycle_for_call N T0 m c hN hT hm hc
    by_cases hi : i = 0
    · subst i
      have hhi' : c ≤ T0 * N := by simpa using hhi
      rw [stateAfter_first_cycle N T0 m c hN hT hhi'] at hp
      have hd : (T0 : ℝ) * N ≠ 0 := ne_of_gt (mul_pos (by exact_mod_cast hT) (by exact_mod_cast hN))
      have he := (div_eq_one_iff_eq hd).mp hp
      exact_mod_cast he
    · rw [stateAfter_later_interval N T0 m i c hN hT hm (Nat.pos_of_ne_zero hi) hlo hhi] at hp
      have hsum : boundary T0 m (i + 1) * N =
          boundary T0 m i * N + cycleLength T0 m i * N := by rw [boundary_succ, Nat.add_mul]
      have hk : c - boundary T0 m i * N - 1 < cycleLength T0 m i * N := by omega
      have hlt : ((c - boundary T0 m i * N - 1 : ℕ) : ℝ) /
          ((cycleLength T0 m i : ℝ) * N) < 1 := by
        rw [div_lt_one (mul_pos (by exact_mod_cast cycleLength_pos T0 m i hT hm) (by exact_mod_cast hN))]
        exact_mod_cast hk
      exact False.elim ((ne_of_lt hlt) hp)
  · rintro rfl
    exact congrArg ScheduleState.phase (first_cycle_end N T0 m hN hT).1

theorem returnedMultiplier_eq_zero_iff (N T0 m c : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hc : 0 < c) :
    returnedMultiplier N T0 m c = 0 ↔ c = T0 * N := by
  have hs := stateAfter_invariant N T0 m c hN hT hm
  rw [returnedMultiplier_eq N T0 m c hc,
    cosineMultiplier_eq_zero_iff _ hs.1 hs.2.1,
    phase_eq_one_iff N T0 m c hN hT hm hc]

theorem later_cycle_end_multiplier_pos (N T0 m i : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hi : 0 < i) :
    0 < returnedMultiplier N T0 m (boundary T0 m (i + 1) * N) := by
  have hB : 0 < boundary T0 m (i + 1) := by
    have := boundary_ge_index T0 m (i + 1) hT hm
    omega
  rw [returnedMultiplier_eq N T0 m _ (mul_pos hB hN)]
  exact cosineMultiplier_pos_of_phase_lt_one _
    (stateAfter_invariant N T0 m _ hN hT hm).1
    (later_cycle_end_phase_lt_one N T0 m i hN hT hm hi)

/-- An explicit formula covering every positive call through its unique cycle interval. -/
theorem stateAfter_all_calls (N T0 m c : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hc : 0 < c) :
    ∃ i, (boundary T0 m i * N < c ∧ c ≤ boundary T0 m (i + 1) * N) ∧
      stateAfter N T0 m c =
        ⟨(if i = 0 then (c : ℝ) else ((c - boundary T0 m i * N - 1 : ℕ) : ℝ)) /
            (cycleLength T0 m i * N),
          cycleLength T0 m i, 1 + (boundary T0 m (i + 1) : ℝ)⟩ := by
  obtain ⟨i, hlo, hhi⟩ := exists_cycle_for_call N T0 m c hN hT hm hc
  refine ⟨i, ⟨hlo, hhi⟩, ?_⟩
  by_cases hi : i = 0
  · subst i
    simpa using stateAfter_first_cycle N T0 m c hN hT (by simpa using hhi)
  · simpa [hi] using stateAfter_later_interval N T0 m i c hN hT hm
      (Nat.pos_of_ne_zero hi) hlo hhi

theorem epoch_call_count (N e : ℕ) (he : 0 < e) :
    (Finset.Ioc ((e - 1) * N) (e * N)).card = N := by
  rw [Nat.card_Ioc]
  have h : (e - 1) * N + N = e * N := by
    rw [← Nat.add_one_mul]
    congr 1
    omega
  omega

theorem cycle_call_count (N T0 m i : ℕ) :
    (Finset.Ioc (boundary T0 m i * N) (boundary T0 m (i + 1) * N)).card =
      cycleLength T0 m i * N := by
  rw [Nat.card_Ioc, boundary_succ, Nat.add_mul, Nat.add_sub_cancel_left]

theorem constant_cycleLength (T0 i : ℕ) : cycleLength T0 1 i = T0 := by
  simp [cycleLength]

theorem constant_boundary (T0 i : ℕ) : boundary T0 1 i = i * T0 := by
  induction i with
  | zero => simp
  | succ i ih => rw [boundary_succ, ih, constant_cycleLength, Nat.add_mul]; simp

theorem constant_period_restart_iff (N T0 c : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hc : 0 < c) :
    restartAt N T0 1 c ↔ ∃ i, 0 < i ∧ c = i * T0 * N + 1 := by
  simp only [restartAt_iff N T0 1 c hN hT (by decide) hc, constant_boundary]

theorem single_batch_epoch (c : ℕ) (hc : 0 < c) : epochAt 1 c = c := by
  simp only [epochAt, Nat.div_one]
  omega

/-- With one batch per one-epoch cycle, every call after the first restarts. -/
theorem unit_run (k : ℕ) :
    stateAfter 1 1 1 (k + 2) = ⟨0, 1, ((k + 3 : ℕ) : ℝ)⟩ ∧
      restartAt 1 1 1 (k + 2) ∧ returnedMultiplier 1 1 1 (k + 2) = 1 := by
  have hs := stateAfter_cycle_start 1 1 1 k (by decide) (by decide) (by decide)
  have hr := (restartAt_iff 1 1 1 (k + 2) (by decide) (by decide) (by decide)
    (by omega)).mpr ⟨k + 1, by omega, by simp [constant_boundary, Nat.add_assoc]⟩
  have ho := (restart_output 0 1 1 1 (k + 1) (by decide) (by decide)
    (by decide) (by omega)).1
  refine ⟨?_, hr, ?_⟩
  · have hs' : stateAfter 1 1 1 (k + 2) = ⟨0, 1, 1 + ((k : ℝ) + 2)⟩ := by
      simpa [constant_boundary, constant_cycleLength, Nat.add_assoc] using hs
    rw [hs']
    congr 1
    push_cast
    ring
  · simpa [constant_boundary, Nat.add_assoc] using ho

theorem unit_run_first_call :
    stateAfter 1 1 1 1 = ⟨1, 1, 2⟩ ∧ returnedMultiplier 1 1 1 1 = 0 := by
  have h := first_cycle_end 1 1 1 (by decide) (by decide)
  norm_num at h
  exact h

theorem disabled_consecutive_run (N T0 m calls : ℕ) :
    scheduleIterate false N m (epochSequence N calls) (initialState T0) = initialState T0 :=
  scheduleIterate_false N m (epochSequence N calls) (initialState T0)

theorem disabled_call (epoch N m : ℝ) (s : ScheduleState) :
    scheduleCall false epoch N m s = (s, 1) := rfl

/-- A skipped restart epoch can leave the phase clamped at one without restarting. -/
theorem skipped_epoch_example :
    scheduleIterate true 1 1 [1, 3] (initialState 1) = ⟨1, 1, 2⟩ ∧
      stateAfter 1 1 1 2 = ⟨0, 1, 3⟩ := by
  constructor
  · norm_num [scheduleIterate, scheduleCall, sourceScheduleStep, initialState]
  · simpa using (unit_run 0).1

theorem trace_epochs :
    epochSequence 2 13 = [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7] := by
  norm_num [epochSequence, epochAt, List.range_succ]

/-- Two batches per epoch, initial period two, period multiplier two. -/
theorem trace_states :
    stateAfter 2 2 2 1 = ⟨1 / 4, 2, 3⟩ ∧
    stateAfter 2 2 2 4 = ⟨1, 2, 3⟩ ∧
    stateAfter 2 2 2 5 = ⟨0, 4, 7⟩ ∧
    stateAfter 2 2 2 6 = ⟨1 / 8, 4, 7⟩ ∧
    stateAfter 2 2 2 12 = ⟨7 / 8, 4, 7⟩ ∧
    stateAfter 2 2 2 13 = ⟨0, 8, 15⟩ := by
  have h1 := stateAfter_first_cycle 2 2 2 1 (by decide) (by decide) (by decide)
  have h4 := (first_cycle_end 2 2 2 (by decide) (by decide)).1
  have h5 := stateAfter_later_cycle 2 2 2 1 0 (by decide) (by decide) (by decide)
    (by decide) (by norm_num [cycleLength])
  have h6 := stateAfter_later_cycle 2 2 2 1 1 (by decide) (by decide) (by decide)
    (by decide) (by norm_num [cycleLength])
  have h12 := stateAfter_later_cycle 2 2 2 1 7 (by decide) (by decide) (by decide)
    (by decide) (by norm_num [cycleLength])
  have h13 := stateAfter_later_cycle 2 2 2 2 0 (by decide) (by decide) (by decide)
    (by decide) (by norm_num [cycleLength])
  norm_num [boundary, cycleLength, Finset.sum_range_succ] at h1 h4 h5 h6 h12 h13
  exact ⟨h1, h4, h5, h6, h12, h13⟩

theorem trace_outputs (lam : ℝ) :
    returnedMultiplier 2 2 2 4 = 0 ∧
    returnedMultiplier 2 2 2 5 = 1 ∧
    returnedMultiplier 2 2 2 12 = cosineMultiplier (7 / 8) ∧
    returnedMultiplier 2 2 2 13 = 1 ∧
    currentDecay lam 2 2 2 5 = sourceNormalizedDecay lam 2 4 ∧
    currentDecay lam 2 2 2 13 = sourceNormalizedDecay lam 2 8 := by
  rw [currentDecay_eq lam 2 2 2 5 (by decide), currentDecay_eq lam 2 2 2 13 (by decide),
    returnedMultiplier_eq 2 2 2 4 (by decide), returnedMultiplier_eq 2 2 2 5 (by decide),
    returnedMultiplier_eq 2 2 2 12 (by decide), returnedMultiplier_eq 2 2 2 13 (by decide),
    trace_states.2.1, trace_states.2.2.1, trace_states.2.2.2.2.1, trace_states.2.2.2.2.2]
  simp [cosineMultiplier_one, cosineMultiplier_zero]

theorem returnedMultiplier_bounds (N T0 m c : ℕ) (hc : 0 < c) :
    0 ≤ returnedMultiplier N T0 m c ∧ returnedMultiplier N T0 m c ≤ 1 := by
  rw [returnedMultiplier_eq N T0 m c hc]
  exact cosineMultiplier_bounds _

theorem restart_in_later_cycle_iff (N T0 m i k : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hi : 0 < i)
    (hk : k < cycleLength T0 m i * N) :
    restartAt N T0 m (boundary T0 m i * N + 1 + k) ↔ k = 0 := by
  rw [restartAt_iff_phase_zero N T0 m _ hN hT hm (by omega),
    stateAfter_later_cycle N T0 m i k hN hT hm hi hk]
  have hd : (cycleLength T0 m i : ℝ) * N ≠ 0 :=
    ne_of_gt (mul_pos (by exact_mod_cast cycleLength_pos T0 m i hT hm) (by exact_mod_cast hN))
  change (k : ℝ) / ((cycleLength T0 m i : ℝ) * N) = 0 ↔ k = 0
  simp [div_eq_zero_iff, hd]

/-- Only completed epochs within the supplied horizon are eligible positions.
This does not prescribe the source's checkpoint selection or saving policy. -/
theorem checkpoint_epoch_eligibility (N T0 m E e : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) :
    (1 ≤ e ∧ e ≤ E ∧ restartAt N T0 m (e * N + 1)) ↔
      ∃ i, 0 < i ∧ boundary T0 m i ≤ E ∧ e = boundary T0 m i := by
  rw [epoch_end_before_restart_iff N T0 m e hN hT hm]
  constructor
  · rintro ⟨_, he, i, hi, rfl⟩
    exact ⟨i, hi, he, rfl⟩
  · rintro ⟨i, hi, he, rfl⟩
    have := boundary_ge_index T0 m i hT hm
    exact ⟨by omega, he, i, hi, rfl⟩

theorem restart_decay_from_initial (lam : ℝ) (N T0 m i : ℕ)
    (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) (hi : 0 < i) :
    currentDecay lam N T0 m (boundary T0 m i * N + 1) =
      sourceNormalizedDecay lam N T0 / Real.sqrt ((m : ℝ) ^ i) := by
  rw [(restart_output lam N T0 m i hN hT hm hi).2]
  simp only [cycleLength, Nat.cast_mul, Nat.cast_pow]
  exact sourceNormalizedDecay_scale lam N T0 ((m : ℝ) ^ i)
    (by exact_mod_cast hN) (by exact_mod_cast hT) (pow_pos (by exact_mod_cast hm) _)

end ScheduleRun
end AdamW
