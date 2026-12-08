import AdamW.ExperimentComparisons
import AdamW.PaperSurfaces.S3Cifar

/-!
# Appendix D: raw and normalized weight decay across CIFAR-10 budgets

TeX line 984 says that results "with Adam and SGD suggest" that the number of
epochs affects the "basin of optimal hyperparameters". Lines 985 to 988 add
that weight-decay values should decrease for longer runs, and that the optimal
normalized values observed for short and long runs are similar. This module
addresses exact global minima of the plotted AdamW surfaces only; it does not
cover the broader optimizer attribution or define that basin or similarity.
The plotted object is the first two rows of the figure `sfig_2` (see
`S3Cifar` for the identification and the prose's figure and equation
references): AdamW on CIFAR-10 after 25, 100 and 400 epochs, raw and normalized,
30 nodes per panel.

From the per-node reported-observation premises over one designated run
collection per panel, `reported_normalization_cifar` constructs the six complete
score tables, each entry the designated quantity of its own node meaning. It
retains every tied global minimizer over all 30 rate/decay cells with the existing
`minimizers`, and derives the sets that contain the decay coordinate of every
retained minimizer. No minimum value or minimizer identity is assumed, and the
full tables are kept.

Possible sets. `possibleMinimizers R` collects the cells whose lower reading end is
at most the upper end of every other cell. Its exact meaning
(`mem_possibleMinimizers_iff`): a cell is in it iff it is a global minimizer of
some admitted table. `possibleDecays R`, the decay indices of these cells, has the
corresponding exact meaning (`mem_possibleDecays_iff`). Every retained minimizer
of every admitted table lies in them (`minimizers_subset_possible`). The witness
tables (`favoringCell`) are admitted candidates, not historical executions.

Results, recomputed from the 180 readings by closed finite checks:

* raw decay of retained minimizers: {1/2000, 1/1000} at 25 epochs, {1/4000} at
  100 and {1/8000, 1/4000} at 400. Strict decrease from 25 to 100 and from 25 to
  400 holds for all retained minimizers; from 100 to 400 the raw decay does not
  increase. A strict decrease from 100 to 400 does not follow
  (`raw_100_400_strict_not_entailed`).
* normalized decay of retained minimizers: {1/20} at 25 epochs, and {1/20, 1/10}
  at both 100 and 400. It never decreases from 25 epochs. Neither equality nor
  strict increase from 25 to 100 or 400 follows, and no order between 100 and 400
  follows (`norm_*_not_determined`). Overlapping sets are not a claim that the
  normalized optimum is invariant.

No criterion for "similar", "significant" or "better" is introduced. These
are test-error minima over each reported finite grid, not established stable
or population-optimal settings, and the 25-epoch raw grid has an optimum at
its largest tested decay. Each column is interpreted as a separate run horizon,
not a checkpoint on one common longer run. The cosine pattern does not specify
all periods or exclude restarts by itself.

The non-entailments negate universal comparisons over all admitted tables and
all pairs of retained minimizers. They do not assert a historical change in
the optimum. Their scope is the widened interval constraints; no independence
model for measurement noise is imposed. In particular the possible normalized
value 1/10 at 400 epochs depends on the allowed reading uncertainty, so its
possibility is not evidence of an observed shift. Narrower colour-band readings
are not substituted for the adopted widened bounds. No equality of effective
decay, reduction of error, or stability under repeated runs is established.
This unit does not address the ImageNet32x32 or SGDW transfer statements.
-/

namespace AdamW.ReportedNormalizationCifar

open AdamW.Execution AdamW.Execution.Paper.Surfaces
open AdamW.ExperimentComparisons

/-! ## Possible global minimizers of a complete reading table -/

/-- The cells of a complete reading table whose lower reading end is at most the
upper end of every other cell. Exact meaning: `mem_possibleMinimizers_iff`. -/
def possibleMinimizers {m n : ℕ} (R : Fin m → Fin n → Reading) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun c => ∀ e : Fin m × Fin n, e ≠ c → (R c.1 c.2).lower ≤ (R e.1 e.2).upper

theorem mem_possibleMinimizers {m n : ℕ} (R : Fin m → Fin n → Reading) (c : Fin m × Fin n) :
    c ∈ possibleMinimizers R ↔
      ∀ e : Fin m × Fin n, e ≠ c → (R c.1 c.2).lower ≤ (R e.1 e.2).upper := by
  unfold possibleMinimizers
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ c, h⟩⟩

/-- Outer bound: every retained (tied) global minimizer of every admitted table is a
possible cell. -/
theorem minimizers_subset_possible {m n : ℕ} (R : Fin m → Fin n → Reading)
    (score : Fin m → Fin n → ℚ) (hadm : ∀ a d, (R a d).Admits (score a d)) :
    minimizers Finset.univ (fun c : Fin m × Fin n => score c.1 c.2) ⊆ possibleMinimizers R := by
  intro c hc
  rw [mem_minimizers_iff] at hc
  rw [mem_possibleMinimizers]
  intro e _
  have h1 : (R c.1 c.2).lower ≤ score c.1 c.2 := (hadm c.1 c.2).1
  have h2 : score c.1 c.2 ≤ score e.1 e.2 := hc.2 e (Finset.mem_univ e)
  have h3 : score e.1 e.2 ≤ (R e.1 e.2).upper := (hadm e.1 e.2).2
  linarith

/-- The admitted table that takes the lower reading end at the cell `c` and the
upper end at every other cell. -/
def favoringCell {m n : ℕ} (R : Fin m → Fin n → Reading) (c : Fin m × Fin n) (a : Fin m)
    (d : Fin n) : ℚ :=
  if (a, d) = c then (R a d).lower else (R a d).upper

theorem admitted_favoringCell {m n : ℕ} (R : Fin m → Fin n → Reading) (c : Fin m × Fin n) :
    ∀ a d, (R a d).Admits (favoringCell R c a d) := by
  intro a d
  unfold favoringCell
  split_ifs
  · exact ⟨le_rfl, (R a d).lower_le_upper⟩
  · exact ⟨(R a d).lower_le_upper, le_rfl⟩

/-- A possible cell is a global minimizer of the admitted table favoring it. -/
theorem mem_minimizers_favoringCell {m n : ℕ} (R : Fin m → Fin n → Reading)
    {c : Fin m × Fin n} (hc : c ∈ possibleMinimizers R) :
    c ∈ minimizers Finset.univ (fun e : Fin m × Fin n => favoringCell R c e.1 e.2) := by
  rw [mem_possibleMinimizers] at hc
  rw [mem_minimizers_iff]
  refine ⟨Finset.mem_univ c, fun e _ => ?_⟩
  show favoringCell R c c.1 c.2 ≤ favoringCell R c e.1 e.2
  by_cases he : e = c
  · subst he
    exact le_rfl
  · have hself : favoringCell R c c.1 c.2 = (R c.1 c.2).lower := by
      unfold favoringCell
      exact if_pos rfl
    have hother : favoringCell R c e.1 e.2 = (R e.1 e.2).upper := by
      unfold favoringCell
      exact if_neg he
    rw [hself, hother]
    exact hc e he

/-- Exact meaning: a cell is possible iff it is a global minimizer of some admitted
table. -/
theorem mem_possibleMinimizers_iff {m n : ℕ} (R : Fin m → Fin n → Reading)
    (c : Fin m × Fin n) :
    c ∈ possibleMinimizers R ↔
      ∃ score : Fin m → Fin n → ℚ, (∀ a d, (R a d).Admits (score a d)) ∧
        c ∈ minimizers Finset.univ (fun e : Fin m × Fin n => score e.1 e.2) := by
  constructor
  · intro hc
    exact ⟨favoringCell R c, admitted_favoringCell R c, mem_minimizers_favoringCell R hc⟩
  · rintro ⟨score, hadm, hc⟩
    exact minimizers_subset_possible R score hadm hc

/-- The decay indices of the possible cells. Exact meaning:
`mem_possibleDecays_iff`. -/
def possibleDecays {m n : ℕ} (R : Fin m → Fin n → Reading) : Finset (Fin n) :=
  (possibleMinimizers R).image Prod.snd

/-- Exact meaning: a decay index is possible iff it is the decay index of a global
minimizer of some admitted table. -/
theorem mem_possibleDecays_iff {m n : ℕ} (R : Fin m → Fin n → Reading) (j : Fin n) :
    j ∈ possibleDecays R ↔
      ∃ score : Fin m → Fin n → ℚ, (∀ a d, (R a d).Admits (score a d)) ∧
        ∃ c ∈ minimizers Finset.univ (fun e : Fin m × Fin n => score e.1 e.2), c.2 = j := by
  unfold possibleDecays
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, hc, hj⟩
    obtain ⟨score, hadm, hmin⟩ := (mem_possibleMinimizers_iff R c).mp hc
    exact ⟨score, hadm, c, hmin, hj⟩
  · rintro ⟨score, hadm, c, hmin, hj⟩
    exact ⟨c, minimizers_subset_possible R score hadm hmin, hj⟩

/-- Every retained global minimizer of every admitted table has a possible decay
index. -/
theorem minimizer_decay_mem {m n : ℕ} (R : Fin m → Fin n → Reading)
    (score : Fin m → Fin n → ℚ) (hadm : ∀ a d, (R a d).Admits (score a d))
    {c : Fin m × Fin n}
    (hc : c ∈ minimizers Finset.univ (fun e : Fin m × Fin n => score e.1 e.2)) :
    c.2 ∈ possibleDecays R :=
  Finset.mem_image.mpr ⟨c, minimizers_subset_possible R score hadm hc, rfl⟩

/-- A relation between the decay indices of retained minimizers of two complete
reading tables does not follow from the readings when it fails for one pair of
possible cells: the tables favoring those cells are admitted and retain them as
global minimizers. -/
theorem not_entailed_of_possible {m n : ℕ} (R R' : Fin m → Fin n → Reading)
    (P : Fin n → Fin n → Prop) {c c' : Fin m × Fin n}
    (hc : c ∈ possibleMinimizers R) (hc' : c' ∈ possibleMinimizers R') (hP : ¬ P c.2 c'.2) :
    ¬ ∀ s s' : Fin m → Fin n → ℚ, (∀ a d, (R a d).Admits (s a d)) →
      (∀ a d, (R' a d).Admits (s' a d)) →
      ∀ e ∈ minimizers Finset.univ (fun x : Fin m × Fin n => s x.1 x.2),
      ∀ e' ∈ minimizers Finset.univ (fun x : Fin m × Fin n => s' x.1 x.2), P e.2 e'.2 := by
  intro h
  exact hP (h (favoringCell R c) (favoringCell R' c') (admitted_favoringCell R c)
    (admitted_favoringCell R' c') c (mem_minimizers_favoringCell R hc) c'
    (mem_minimizers_favoringCell R' hc'))

/-- A complete 6 x 5 table has a retained global minimizer. -/
theorem minimizers_nonempty_cells (score : Fin 6 → Fin 5 → ℚ) :
    (minimizers Finset.univ (fun c : Fin 6 × Fin 5 => score c.1 c.2)).Nonempty :=
  (minimizers_nonempty_iff _ _).mpr ⟨(0, 0), Finset.mem_univ _⟩

/-! ## The six complete reading tables (closed finite checks) -/

theorem raw25_possibleDecays : possibleDecays (S3Cifar.rawReadings 0) = {3, 4} := by
  decide +kernel

theorem raw100_possibleDecays : possibleDecays (S3Cifar.rawReadings 1) = {2} := by
  decide +kernel

theorem raw400_possibleDecays : possibleDecays (S3Cifar.rawReadings 2) = {1, 2} := by
  decide +kernel

theorem norm25_possibleDecays : possibleDecays (S3Cifar.normReadings 0) = {2} := by
  decide +kernel

theorem norm100_possibleDecays : possibleDecays (S3Cifar.normReadings 1) = {2, 3} := by
  decide +kernel

theorem norm400_possibleDecays : possibleDecays (S3Cifar.normReadings 2) = {2, 3} := by
  decide +kernel

theorem raw25_values : ∀ i : Fin 5, i ∈ ({3, 4} : Finset (Fin 5)) →
    S3Cifar.rawDecay i = 1 / 2000 ∨ S3Cifar.rawDecay i = 1 / 1000 := by
  decide +kernel

theorem raw100_values : ∀ i : Fin 5, i ∈ ({2} : Finset (Fin 5)) →
    S3Cifar.rawDecay i = 1 / 4000 := by
  decide +kernel

theorem raw400_values : ∀ i : Fin 5, i ∈ ({1, 2} : Finset (Fin 5)) →
    S3Cifar.rawDecay i = 1 / 8000 ∨ S3Cifar.rawDecay i = 1 / 4000 := by
  decide +kernel

theorem raw_25_100_check : ∀ i j : Fin 5, i ∈ ({3, 4} : Finset (Fin 5)) →
    j ∈ ({2} : Finset (Fin 5)) → S3Cifar.rawDecay j < S3Cifar.rawDecay i := by
  decide +kernel

theorem raw_25_400_check : ∀ i k : Fin 5, i ∈ ({3, 4} : Finset (Fin 5)) →
    k ∈ ({1, 2} : Finset (Fin 5)) → S3Cifar.rawDecay k < S3Cifar.rawDecay i := by
  decide +kernel

theorem raw_100_400_check : ∀ j k : Fin 5, j ∈ ({2} : Finset (Fin 5)) →
    k ∈ ({1, 2} : Finset (Fin 5)) → S3Cifar.rawDecay k ≤ S3Cifar.rawDecay j := by
  decide +kernel

theorem norm25_values : ∀ i : Fin 5, i ∈ ({2} : Finset (Fin 5)) →
    S3Cifar.normDecay i = 1 / 20 := by
  decide +kernel

theorem norm_late_values : ∀ i : Fin 5, i ∈ ({2, 3} : Finset (Fin 5)) →
    S3Cifar.normDecay i = 1 / 20 ∨ S3Cifar.normDecay i = 1 / 10 := by
  decide +kernel

theorem norm_25_late_check : ∀ i j : Fin 5, i ∈ ({2} : Finset (Fin 5)) →
    j ∈ ({2, 3} : Finset (Fin 5)) → S3Cifar.normDecay i ≤ S3Cifar.normDecay j := by
  decide +kernel

theorem normDecay_three_ne_two : S3Cifar.normDecay 3 ≠ S3Cifar.normDecay 2 := by
  decide +kernel

theorem normDecay_three_not_le_two : ¬ S3Cifar.normDecay 3 ≤ S3Cifar.normDecay 2 := by
  decide +kernel

/-- Possible cells used by the witnesses below, each a closed check of the
defining condition over all 30 cells. -/
theorem raw100_possible_32 :
    ((3, 2) : Fin 6 × Fin 5) ∈ possibleMinimizers (S3Cifar.rawReadings 1) :=
  (mem_possibleMinimizers _ _).mpr (by decide +kernel)

theorem raw400_possible_22 :
    ((2, 2) : Fin 6 × Fin 5) ∈ possibleMinimizers (S3Cifar.rawReadings 2) :=
  (mem_possibleMinimizers _ _).mpr (by decide +kernel)

theorem norm25_possible_22 :
    ((2, 2) : Fin 6 × Fin 5) ∈ possibleMinimizers (S3Cifar.normReadings 0) :=
  (mem_possibleMinimizers _ _).mpr (by decide +kernel)

theorem norm100_possible_22 :
    ((2, 2) : Fin 6 × Fin 5) ∈ possibleMinimizers (S3Cifar.normReadings 1) :=
  (mem_possibleMinimizers _ _).mpr (by decide +kernel)

theorem norm100_possible_33 :
    ((3, 3) : Fin 6 × Fin 5) ∈ possibleMinimizers (S3Cifar.normReadings 1) :=
  (mem_possibleMinimizers _ _).mpr (by decide +kernel)

theorem norm400_possible_42 :
    ((4, 2) : Fin 6 × Fin 5) ∈ possibleMinimizers (S3Cifar.normReadings 2) :=
  (mem_possibleMinimizers _ _).mpr (by decide +kernel)

theorem norm400_possible_33 :
    ((3, 3) : Fin 6 × Fin 5) ∈ possibleMinimizers (S3Cifar.normReadings 2) :=
  (mem_possibleMinimizers _ _).mpr (by decide +kernel)

/-! ## Cross-budget findings for every admitted triple of tables -/

/-- Raw-decay findings for complete tables at 25, 100 and 400 epochs. Each table
retains a global minimizer, and every retained minimizer's raw decay lies in the
stated set. The raw decay strictly decreases from 25 to 100 and from 25 to 400
epochs and does not increase from 100 to 400 epochs, for every combination of
retained minimizers. -/
def RawFindings (s25 s100 s400 : Fin 6 → Fin 5 → ℚ) : Prop :=
  (minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s25 c.1 c.2)).Nonempty ∧
  (minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s100 c.1 c.2)).Nonempty ∧
  (minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s400 c.1 c.2)).Nonempty ∧
  (∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s25 c.1 c.2),
    S3Cifar.rawDecay c.2 = 1 / 2000 ∨ S3Cifar.rawDecay c.2 = 1 / 1000) ∧
  (∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s100 c.1 c.2),
    S3Cifar.rawDecay c.2 = 1 / 4000) ∧
  (∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s400 c.1 c.2),
    S3Cifar.rawDecay c.2 = 1 / 8000 ∨ S3Cifar.rawDecay c.2 = 1 / 4000) ∧
  (∀ c25 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s25 c.1 c.2),
    ∀ c100 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s100 c.1 c.2),
      S3Cifar.rawDecay c100.2 < S3Cifar.rawDecay c25.2) ∧
  (∀ c25 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s25 c.1 c.2),
    ∀ c400 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s400 c.1 c.2),
      S3Cifar.rawDecay c400.2 < S3Cifar.rawDecay c25.2) ∧
  (∀ c100 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s100 c.1 c.2),
    ∀ c400 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s400 c.1 c.2),
      S3Cifar.rawDecay c400.2 ≤ S3Cifar.rawDecay c100.2)

/-- Normalized-decay findings for complete tables at 25, 100 and 400 epochs. Each
table retains a global minimizer, and every retained minimizer's normalized decay
lies in the stated set. The normalized decay at 100 and at 400 epochs is never
below its value at 25 epochs. -/
def NormFindings (s25 s100 s400 : Fin 6 → Fin 5 → ℚ) : Prop :=
  (minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s25 c.1 c.2)).Nonempty ∧
  (minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s100 c.1 c.2)).Nonempty ∧
  (minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s400 c.1 c.2)).Nonempty ∧
  (∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s25 c.1 c.2),
    S3Cifar.normDecay c.2 = 1 / 20) ∧
  (∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s100 c.1 c.2),
    S3Cifar.normDecay c.2 = 1 / 20 ∨ S3Cifar.normDecay c.2 = 1 / 10) ∧
  (∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s400 c.1 c.2),
    S3Cifar.normDecay c.2 = 1 / 20 ∨ S3Cifar.normDecay c.2 = 1 / 10) ∧
  (∀ c25 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s25 c.1 c.2),
    ∀ c100 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s100 c.1 c.2),
      S3Cifar.normDecay c25.2 ≤ S3Cifar.normDecay c100.2) ∧
  (∀ c25 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s25 c.1 c.2),
    ∀ c400 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s400 c.1 c.2),
      S3Cifar.normDecay c25.2 ≤ S3Cifar.normDecay c400.2)

theorem rawFindings_of_admitted (s25 s100 s400 : Fin 6 → Fin 5 → ℚ)
    (h25 : ∀ a d, (S3Cifar.rawReadings 0 a d).Admits (s25 a d))
    (h100 : ∀ a d, (S3Cifar.rawReadings 1 a d).Admits (s100 a d))
    (h400 : ∀ a d, (S3Cifar.rawReadings 2 a d).Admits (s400 a d)) :
    RawFindings s25 s100 s400 := by
  have m25 : ∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s25 c.1 c.2),
      c.2 ∈ ({3, 4} : Finset (Fin 5)) := by
    intro c hc
    have h := minimizer_decay_mem (S3Cifar.rawReadings 0) s25 h25 hc
    rwa [raw25_possibleDecays] at h
  have m100 : ∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s100 c.1 c.2),
      c.2 ∈ ({2} : Finset (Fin 5)) := by
    intro c hc
    have h := minimizer_decay_mem (S3Cifar.rawReadings 1) s100 h100 hc
    rwa [raw100_possibleDecays] at h
  have m400 : ∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s400 c.1 c.2),
      c.2 ∈ ({1, 2} : Finset (Fin 5)) := by
    intro c hc
    have h := minimizer_decay_mem (S3Cifar.rawReadings 2) s400 h400 hc
    rwa [raw400_possibleDecays] at h
  exact ⟨minimizers_nonempty_cells s25, minimizers_nonempty_cells s100,
    minimizers_nonempty_cells s400,
    fun c hc => raw25_values c.2 (m25 c hc),
    fun c hc => raw100_values c.2 (m100 c hc),
    fun c hc => raw400_values c.2 (m400 c hc),
    fun c hc c' hc' => raw_25_100_check c.2 c'.2 (m25 c hc) (m100 c' hc'),
    fun c hc c' hc' => raw_25_400_check c.2 c'.2 (m25 c hc) (m400 c' hc'),
    fun c hc c' hc' => raw_100_400_check c.2 c'.2 (m100 c hc) (m400 c' hc')⟩

theorem normFindings_of_admitted (s25 s100 s400 : Fin 6 → Fin 5 → ℚ)
    (h25 : ∀ a d, (S3Cifar.normReadings 0 a d).Admits (s25 a d))
    (h100 : ∀ a d, (S3Cifar.normReadings 1 a d).Admits (s100 a d))
    (h400 : ∀ a d, (S3Cifar.normReadings 2 a d).Admits (s400 a d)) :
    NormFindings s25 s100 s400 := by
  have m25 : ∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s25 c.1 c.2),
      c.2 ∈ ({2} : Finset (Fin 5)) := by
    intro c hc
    have h := minimizer_decay_mem (S3Cifar.normReadings 0) s25 h25 hc
    rwa [norm25_possibleDecays] at h
  have m100 : ∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s100 c.1 c.2),
      c.2 ∈ ({2, 3} : Finset (Fin 5)) := by
    intro c hc
    have h := minimizer_decay_mem (S3Cifar.normReadings 1) s100 h100 hc
    rwa [norm100_possibleDecays] at h
  have m400 : ∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s400 c.1 c.2),
      c.2 ∈ ({2, 3} : Finset (Fin 5)) := by
    intro c hc
    have h := minimizer_decay_mem (S3Cifar.normReadings 2) s400 h400 hc
    rwa [norm400_possibleDecays] at h
  exact ⟨minimizers_nonempty_cells s25, minimizers_nonempty_cells s100,
    minimizers_nonempty_cells s400,
    fun c hc => norm25_values c.2 (m25 c hc),
    fun c hc => norm_late_values c.2 (m100 c hc),
    fun c hc => norm_late_values c.2 (m400 c hc),
    fun c hc c' hc' => norm_25_late_check c.2 c'.2 (m25 c hc) (m100 c' hc'),
    fun c hc c' hc' => norm_25_late_check c.2 c'.2 (m25 c hc) (m400 c' hc')⟩

/-! ## What the readings do not determine -/

/-- A strict raw decrease from 100 to 400 epochs does not follow from the readings.
Bounded witness: the admitted table favoring learning-rate index 3 and decay index
2 at 100 epochs, and the one favoring learning-rate index 2 and decay index 2 at
400 epochs. Both retain a global minimizer at raw decay 1/4000. The witness tables
are admitted candidates within the reading intervals, hence within 0 to 100
percent, not historical executions. -/
theorem raw_100_400_strict_not_entailed :
    ¬ ∀ s100 s400 : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.rawReadings 1 a d).Admits (s100 a d)) →
      (∀ a d, (S3Cifar.rawReadings 2 a d).Admits (s400 a d)) →
      ∀ c100 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s100 c.1 c.2),
      ∀ c400 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s400 c.1 c.2),
        S3Cifar.rawDecay c400.2 < S3Cifar.rawDecay c100.2 :=
  not_entailed_of_possible (S3Cifar.rawReadings 1) (S3Cifar.rawReadings 2)
    (fun j k => S3Cifar.rawDecay k < S3Cifar.rawDecay j) raw100_possible_32 raw400_possible_22
    (lt_irrefl _)

/-- From 25 to 100 epochs the readings determine neither that the normalized decay
of the retained minimizers is unchanged (witness: 1/20 at 25 epochs, 1/10 at 100)
nor that it strictly increases (witness: 1/20 at both). -/
theorem norm_25_100_not_determined :
    (¬ ∀ s25 s100 : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.normReadings 0 a d).Admits (s25 a d)) →
      (∀ a d, (S3Cifar.normReadings 1 a d).Admits (s100 a d)) →
      ∀ c25 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s25 c.1 c.2),
      ∀ c100 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s100 c.1 c.2),
        S3Cifar.normDecay c100.2 = S3Cifar.normDecay c25.2) ∧
    (¬ ∀ s25 s100 : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.normReadings 0 a d).Admits (s25 a d)) →
      (∀ a d, (S3Cifar.normReadings 1 a d).Admits (s100 a d)) →
      ∀ c25 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s25 c.1 c.2),
      ∀ c100 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s100 c.1 c.2),
        S3Cifar.normDecay c25.2 < S3Cifar.normDecay c100.2) :=
  ⟨not_entailed_of_possible (S3Cifar.normReadings 0) (S3Cifar.normReadings 1)
      (fun i j => S3Cifar.normDecay j = S3Cifar.normDecay i) norm25_possible_22
      norm100_possible_33 normDecay_three_ne_two,
    not_entailed_of_possible (S3Cifar.normReadings 0) (S3Cifar.normReadings 1)
      (fun i j => S3Cifar.normDecay i < S3Cifar.normDecay j) norm25_possible_22
      norm100_possible_22 (lt_irrefl _)⟩

/-- From 25 to 400 epochs the readings determine neither that the normalized decay
of the retained minimizers is unchanged (witness: 1/20 at 25 epochs, 1/10 at 400)
nor that it strictly increases (witness: 1/20 at both). -/
theorem norm_25_400_not_determined :
    (¬ ∀ s25 s400 : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.normReadings 0 a d).Admits (s25 a d)) →
      (∀ a d, (S3Cifar.normReadings 2 a d).Admits (s400 a d)) →
      ∀ c25 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s25 c.1 c.2),
      ∀ c400 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s400 c.1 c.2),
        S3Cifar.normDecay c400.2 = S3Cifar.normDecay c25.2) ∧
    (¬ ∀ s25 s400 : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.normReadings 0 a d).Admits (s25 a d)) →
      (∀ a d, (S3Cifar.normReadings 2 a d).Admits (s400 a d)) →
      ∀ c25 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s25 c.1 c.2),
      ∀ c400 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s400 c.1 c.2),
        S3Cifar.normDecay c25.2 < S3Cifar.normDecay c400.2) :=
  ⟨not_entailed_of_possible (S3Cifar.normReadings 0) (S3Cifar.normReadings 2)
      (fun i k => S3Cifar.normDecay k = S3Cifar.normDecay i) norm25_possible_22
      norm400_possible_33 normDecay_three_ne_two,
    not_entailed_of_possible (S3Cifar.normReadings 0) (S3Cifar.normReadings 2)
      (fun i k => S3Cifar.normDecay i < S3Cifar.normDecay k) norm25_possible_22
      norm400_possible_42 (lt_irrefl _)⟩

/-- Between 100 and 400 epochs the readings determine no order of the normalized
decay of the retained minimizers: witnesses 1/20 at 100 with 1/10 at 400, and 1/10
at 100 with 1/20 at 400. -/
theorem norm_100_400_not_determined :
    (¬ ∀ s100 s400 : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.normReadings 1 a d).Admits (s100 a d)) →
      (∀ a d, (S3Cifar.normReadings 2 a d).Admits (s400 a d)) →
      ∀ c100 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s100 c.1 c.2),
      ∀ c400 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s400 c.1 c.2),
        S3Cifar.normDecay c400.2 ≤ S3Cifar.normDecay c100.2) ∧
    (¬ ∀ s100 s400 : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.normReadings 1 a d).Admits (s100 a d)) →
      (∀ a d, (S3Cifar.normReadings 2 a d).Admits (s400 a d)) →
      ∀ c100 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s100 c.1 c.2),
      ∀ c400 ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => s400 c.1 c.2),
        S3Cifar.normDecay c100.2 ≤ S3Cifar.normDecay c400.2) :=
  ⟨not_entailed_of_possible (S3Cifar.normReadings 1) (S3Cifar.normReadings 2)
      (fun j k => S3Cifar.normDecay k ≤ S3Cifar.normDecay j) norm100_possible_22
      norm400_possible_33 normDecay_three_not_le_two,
    not_entailed_of_possible (S3Cifar.normReadings 1) (S3Cifar.normReadings 2)
      (fun j k => S3Cifar.normDecay j ≤ S3Cifar.normDecay k) norm100_possible_33
      norm400_possible_42 normDecay_three_not_le_two⟩

/-! ## From the reported-observation premises -/

/-- Complete tables from cellwise reported-observation premises over one designated
run collection per budget: every entry is the designated quantity of its own node
meaning and is admitted by its own reading. -/
theorem tables_of_reportedHolds (observation : Fin 3 → Fin 6 → Fin 5 → ReportedObservation)
    (runs : Fin 3 → DesignatedRuns)
    (h : ∀ t a d, ReportedHolds (observation t a d) (runs t).runs) :
    ∃ score : Fin 3 → Fin 6 → Fin 5 → ℚ, ∀ t a d,
      (observation t a d).meaning.quantity (runs t).runs = some (score t a d) ∧
        (observation t a d).reading.Admits (score t a d) := by
  classical
  exact ⟨fun t a d => Classical.choose (h t a d), fun t a d => Classical.choose_spec (h t a d)⟩

/-- The terminal reading of Appendix D's CIFAR-10 normalization comparison. The
premises are the 180 node observations, one designated run collection per panel
(`raw t` and `norm t` for the budgets 25, 100 and 400 epochs; the 100-epoch raw
observations are `S3C100Raw.observation`). The conclusion constructs the six
complete score tables, each entry the designated quantity of its node meaning and
admitted by its reading, together with the raw and normalized findings over all
retained global minimizers. What the readings leave undetermined is stated by
`raw_100_400_strict_not_entailed` and the `norm_*_not_determined` theorems. -/
theorem reported_normalization_cifar (raw norm : Fin 3 → DesignatedRuns)
    (hraw : ∀ t a d, ReportedHolds (S3Cifar.rawObservation t a d) (raw t).runs)
    (hnorm : ∀ t a d, ReportedHolds (S3Cifar.normObservation t a d) (norm t).runs) :
    ∃ rawScore normScore : Fin 3 → Fin 6 → Fin 5 → ℚ,
      (∀ t a d, (S3Cifar.rawObservation t a d).meaning.quantity (raw t).runs =
          some (rawScore t a d) ∧ (S3Cifar.rawReadings t a d).Admits (rawScore t a d)) ∧
      (∀ t a d, (S3Cifar.normObservation t a d).meaning.quantity (norm t).runs =
          some (normScore t a d) ∧ (S3Cifar.normReadings t a d).Admits (normScore t a d)) ∧
      RawFindings (rawScore 0) (rawScore 1) (rawScore 2) ∧
      NormFindings (normScore 0) (normScore 1) (normScore 2) := by
  obtain ⟨rawScore, hr⟩ := tables_of_reportedHolds S3Cifar.rawObservation raw hraw
  obtain ⟨normScore, hn⟩ := tables_of_reportedHolds S3Cifar.normObservation norm hnorm
  have hra : ∀ t a d, (S3Cifar.rawReadings t a d).Admits (rawScore t a d) := by
    intro t a d
    have h := (hr t a d).2
    rw [S3Cifar.rawObservation_reading] at h
    exact h
  have hna : ∀ t a d, (S3Cifar.normReadings t a d).Admits (normScore t a d) :=
    fun t a d => (hn t a d).2
  exact ⟨rawScore, normScore, fun t a d => ⟨(hr t a d).1, hra t a d⟩,
    fun t a d => ⟨(hn t a d).1, hna t a d⟩,
    rawFindings_of_admitted (rawScore 0) (rawScore 1) (rawScore 2) (hra 0) (hra 1) (hra 2),
    normFindings_of_admitted (normScore 0) (normScore 1) (normScore 2) (hna 0) (hna 1) (hna 2)⟩

end AdamW.ReportedNormalizationCifar
