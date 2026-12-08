import AdamW.ReportedSupplement2
import AdamW.ReportedNormalizationCifar
import AdamW.PaperSurfaces.S3ImageNet

/-!
# Appendix D: transfer of the normalized decay to ImageNet32x32, and AdamW against SGDW

TeX lines 989 to 992 state that the best normalized weight-decay values observed
on CIFAR-10 "represented nearly optimal values for ImageNet32x32" (SuppFigure
`sfig_2`), and that the optimal normalized values "were also very similar (e.g.,
λ_norm = 0.025 and λ_norm = 0.05) across SGDW and AdamW". This module formalizes
the finite consequences of the plotted panels (`S3Cifar`, `S3ImageNet`). It
defines no criterion for "nearly optimal" or "very similar".

1. Complete tables. From the per-node reported-observation premises over one
   designated run collection per panel, the source tables (three CIFAR-10
   normalized panels) and the target tables (three AdamW and three SGDW
   ImageNet32x32 panels) are constructed, each entry the designated quantity of
   its own node meaning. Every tied global minimizer is retained with the existing
   `minimizers`, and every one has a decay in the possible set recomputed from
   all 42 readings (`possibleDecays`, with its exact admitted-table meaning in
   `ReportedNormalizationCifar`).
2. Transfer of the actual minimizing decay. For every retained global minimizer
   of every designated CIFAR-10 normalized table, its normalized decay is 1/20 or
   1/10, and 1/20 at 25 epochs (`normFindings_of_admitted`). That value, not a
   chosen one, is located on the ImageNet axis by value: index 4 for 1/20 and
   index 5 for 1/10. No learning-rate index is transferred.
3. Target excess (`transferExcess`). For a target table and decay index `j`, it is
   the minimum over the target learning rates at `j` minus the minimum over the
   full target grid. It reselects the target learning rate using the plotted test
   errors; it is not a training-only or deployment protocol. Sound bounds use all
   42 readings and the shared-cell dependence: the grid minimum lies either in
   column `j`, giving excess 0, or outside it. The following bounds concern only
   the AdamW target panels, in Top-5 percentage points; no SGDW transfer-excess
   bound is asserted:

   | Decay | 1 epoch | 16 epochs | 64 epochs |
   |---|---|---|---|
   | 1/20 | [0, 15/8] | [0, 25/32] | [0, 9/32] |
   | 1/10 | [15/16, 105/16] | [75/32, 55/16] | [27/32, 45/32] |

   The checks module shows that both ends of each interval are attained by
   admitted full tables (`ReportedSurface.favoring`, `ReportedSurface.disfavoring`).
   The reported-input table's upper end 45/16 for 1/20 at 1 epoch is sound but not
   attained: it subtracts a lower end belonging to the selected column itself.
   The positive lower ends at 1/10 show that overlapping possibility sets are no
   unrestricted transfer guarantee. No CIFAR-10 and ImageNet32x32 errors are
   subtracted.
4. AdamW against SGDW. Both full surfaces are retained at every budget with their
   possible decay sets. Equality for every pair of retained minimizers across
   the two optimizers does not follow from intersecting sets
   (`cross_optimizer_not_entailed`). The counterexample does not assert that the
   actual minimizing sets are disjoint. The printed examples 0.025 and 0.05 are
   not assigned to an optimizer.

Excluded from this unit, and unresolved:

* the unplotted raw-decay ImageNet32x32 experiment;
* the "roughly 5 times too large" performance statement;
* unspecified run comparisons for "normalizing improves performance";
* population or causal conclusions;
* replication and execution certification.
-/

namespace AdamW.ReportedNormalizationTransfer

open AdamW.Execution AdamW.Execution.Paper.Surfaces
open AdamW.ExperimentComparisons AdamW.ReportedNormalizationCifar

/-! ## Target excess of a decay column -/

theorem targetRates_nonempty : (Finset.univ : Finset (Fin 6)).Nonempty :=
  ⟨0, Finset.mem_univ _⟩

theorem targetCells_nonempty : (Finset.univ : Finset (Fin 6 × Fin 7)).Nonempty :=
  ⟨(0, 0), Finset.mem_univ _⟩

/-- The target excess of decay index `j` on a complete target table: the minimum
over the target learning rates at `j` minus the minimum over the full target grid,
both with the existing `minimum`. -/
def transferExcess (s : Fin 6 → Fin 7 → ℚ) (j : Fin 7) : ℚ :=
  minimum Finset.univ (fun a : Fin 6 => s a j) targetRates_nonempty -
    minimum Finset.univ (fun c : Fin 6 × Fin 7 => s c.1 c.2) targetCells_nonempty

/-- The column minimum is never below the grid minimum. -/
theorem transferExcess_nonneg (s : Fin 6 → Fin 7 → ℚ) (j : Fin 7) : 0 ≤ transferExcess s j := by
  unfold transferExcess
  have h : minimum Finset.univ (fun c : Fin 6 × Fin 7 => s c.1 c.2) targetCells_nonempty ≤
      minimum Finset.univ (fun a : Fin 6 => s a j) targetRates_nonempty :=
    ReportedSupplement2.le_minimum_of_bound _ _ _ (fun a _ =>
      minimum_le Finset.univ (fun c : Fin 6 × Fin 7 => s c.1 c.2) targetCells_nonempty
        (Finset.mem_univ (a, j)))
  linarith

/-- Upper bound for an admitted table. If the reading at learning-rate index `a₀`
in column `j` has upper end at most `u`, and every cell outside column `j` has lower
end at least `l`, the excess is at most `max 0 (u - l)`. If the grid minimum is in
column `j` the excess is zero; otherwise it is at least `l`. -/
theorem transferExcess_le {R : Fin 6 → Fin 7 → Reading} {s : Fin 6 → Fin 7 → ℚ}
    (hadm : ∀ a d, (R a d).Admits (s a d)) (j : Fin 7) (u l : ℚ) (a₀ : Fin 6)
    (hu : (R a₀ j).upper ≤ u)
    (hl : ∀ c : Fin 6 × Fin 7, c.2 ≠ j → l ≤ (R c.1 c.2).lower) :
    transferExcess s j ≤ max 0 (u - l) := by
  unfold transferExcess
  have hcol : minimum Finset.univ (fun a : Fin 6 => s a j) targetRates_nonempty ≤ s a₀ j :=
    minimum_le Finset.univ (fun a : Fin 6 => s a j) targetRates_nonempty (Finset.mem_univ a₀)
  have hsu : s a₀ j ≤ (R a₀ j).upper := (hadm a₀ j).2
  obtain ⟨c, -, hc⟩ :=
    minimum_attained Finset.univ (fun c : Fin 6 × Fin 7 => s c.1 c.2) targetCells_nonempty
  have hc' : s c.1 c.2 =
      minimum Finset.univ (fun c : Fin 6 × Fin 7 => s c.1 c.2) targetCells_nonempty := hc
  have h0 : (0 : ℚ) ≤ max 0 (u - l) := le_max_left _ _
  have hmax : u - l ≤ max 0 (u - l) := le_max_right _ _
  by_cases hcj : c.2 = j
  · have hle : minimum Finset.univ (fun a : Fin 6 => s a j) targetRates_nonempty ≤ s c.1 c.2 := by
      rw [hcj]
      exact minimum_le Finset.univ (fun a : Fin 6 => s a j) targetRates_nonempty
        (Finset.mem_univ c.1)
    linarith
  · have hlow : l ≤ s c.1 c.2 := le_trans (hl c hcj) (hadm c.1 c.2).1
    linarith

/-- Lower bound for an admitted table. If every reading in column `j` has lower end
at least `l` and the reading of some cell `c₀` has upper end at most `u`, the
excess is at least `l - u`. -/
theorem le_transferExcess {R : Fin 6 → Fin 7 → Reading} {s : Fin 6 → Fin 7 → ℚ}
    (hadm : ∀ a d, (R a d).Admits (s a d)) (j : Fin 7) (l u : ℚ)
    (hl : ∀ a : Fin 6, l ≤ (R a j).lower) (c₀ : Fin 6 × Fin 7)
    (hu : (R c₀.1 c₀.2).upper ≤ u) :
    l - u ≤ transferExcess s j := by
  unfold transferExcess
  have hcol : l ≤ minimum Finset.univ (fun a : Fin 6 => s a j) targetRates_nonempty :=
    ReportedSupplement2.le_minimum_of_bound _ _ _ (fun a _ => le_trans (hl a) (hadm a j).1)
  have hgrid : minimum Finset.univ (fun c : Fin 6 × Fin 7 => s c.1 c.2) targetCells_nonempty ≤
      s c₀.1 c₀.2 :=
    minimum_le Finset.univ (fun c : Fin 6 × Fin 7 => s c.1 c.2) targetCells_nonempty
      (Finset.mem_univ c₀)
  have hsu : s c₀.1 c₀.2 ≤ (R c₀.1 c₀.2).upper := (hadm c₀.1 c₀.2).2
  linarith

/-! ## The six AdamW excess intervals (closed finite checks of the readings) -/

theorem adamw1_excess20 (s : Fin 6 → Fin 7 → ℚ)
    (hadm : ∀ a d, (S3ImageNet.adamwReadings 0 a d).Admits (s a d)) :
    0 ≤ transferExcess s 4 ∧ transferExcess s 4 ≤ 15 / 8 :=
  ⟨transferExcess_nonneg s 4,
    le_trans (transferExcess_le hadm 4 (955 / 16) (925 / 16) 1 (by decide +kernel)
      (by decide +kernel)) (max_le (by norm_num) (by norm_num))⟩

theorem adamw16_excess20 (s : Fin 6 → Fin 7 → ℚ)
    (hadm : ∀ a d, (S3ImageNet.adamwReadings 1 a d).Admits (s a d)) :
    0 ≤ transferExcess s 4 ∧ transferExcess s 4 ≤ 25 / 32 :=
  ⟨transferExcess_nonneg s 4,
    le_trans (transferExcess_le hadm 4 (375 / 16) (725 / 32) 1 (by decide +kernel)
      (by decide +kernel)) (max_le (by norm_num) (by norm_num))⟩

theorem adamw64_excess20 (s : Fin 6 → Fin 7 → ℚ)
    (hadm : ∀ a d, (S3ImageNet.adamwReadings 2 a d).Admits (s a d)) :
    0 ≤ transferExcess s 4 ∧ transferExcess s 4 ≤ 9 / 32 :=
  ⟨transferExcess_nonneg s 4,
    le_trans (transferExcess_le hadm 4 (151 / 8) (595 / 32) 2 (by decide +kernel)
      (by decide +kernel)) (max_le (by norm_num) (by norm_num))⟩

theorem adamw1_excess10 (s : Fin 6 → Fin 7 → ℚ)
    (hadm : ∀ a d, (S3ImageNet.adamwReadings 0 a d).Admits (s a d)) :
    15 / 16 ≤ transferExcess s 5 ∧ transferExcess s 5 ≤ 105 / 16 :=
  ⟨le_trans (by norm_num)
      (le_transferExcess hadm 5 (485 / 8) (955 / 16) (by decide +kernel) (1, 4) (by decide +kernel)),
    le_trans (transferExcess_le hadm 5 (1015 / 16) (455 / 8) 1 (by decide +kernel)
      (by decide +kernel)) (max_le (by norm_num) (by norm_num))⟩

theorem adamw16_excess10 (s : Fin 6 → Fin 7 → ℚ)
    (hadm : ∀ a d, (S3ImageNet.adamwReadings 1 a d).Admits (s a d)) :
    75 / 32 ≤ transferExcess s 5 ∧ transferExcess s 5 ≤ 55 / 16 :=
  ⟨le_trans (by norm_num)
      (le_transferExcess hadm 5 (815 / 32) (185 / 8) (by decide +kernel) (1, 3) (by decide +kernel)),
    le_trans (transferExcess_le hadm 5 (835 / 32) (725 / 32) 1 (by decide +kernel)
      (by decide +kernel)) (max_le (by norm_num) (by norm_num))⟩

theorem adamw64_excess10 (s : Fin 6 → Fin 7 → ℚ)
    (hadm : ∀ a d, (S3ImageNet.adamwReadings 2 a d).Admits (s a d)) :
    27 / 32 ≤ transferExcess s 5 ∧ transferExcess s 5 ≤ 45 / 32 :=
  ⟨le_trans (by norm_num)
      (le_transferExcess hadm 5 (631 / 32) (151 / 8) (by decide +kernel) (2, 3) (by decide +kernel)),
    le_trans (transferExcess_le hadm 5 20 (595 / 32) 1 (by decide +kernel)
      (by decide +kernel)) (max_le (by norm_num) (by norm_num))⟩

/-! ## Possible decay sets of the six ImageNet32x32 panels (closed finite checks) -/

theorem adamw1_possibleDecays : possibleDecays (S3ImageNet.adamwReadings 0) = {1, 2, 3, 4} := by
  decide +kernel

theorem adamw16_possibleDecays : possibleDecays (S3ImageNet.adamwReadings 1) = {2, 3, 4} := by
  decide +kernel

theorem adamw64_possibleDecays : possibleDecays (S3ImageNet.adamwReadings 2) = {2, 3, 4} := by
  decide +kernel

theorem sgdw1_possibleDecays : possibleDecays (S3ImageNet.sgdwReadings 0) = {1, 2, 3, 4, 5} := by
  decide +kernel

theorem sgdw16_possibleDecays : possibleDecays (S3ImageNet.sgdwReadings 1) = {2, 3, 4} := by
  decide +kernel

theorem sgdw64_possibleDecays : possibleDecays (S3ImageNet.sgdwReadings 2) = {3, 4} := by
  decide +kernel

/-! ## Transfer of the actual minimizing CIFAR-10 decay -/

/-- The transfer of a CIFAR-10 normalized decay value `v` to the AdamW target tables:
the ImageNet32x32 decay index carrying the same value, and the excess of that column
at the three target budgets. Only the two values the CIFAR-10 surfaces can select
are covered. -/
def TransferredExcess (target : Fin 3 → Fin 6 → Fin 7 → ℚ) (v : ℚ) : Prop :=
  ∃ j : Fin 7, S3ImageNet.decay j = v ∧
    ((j = 4 ∧ 0 ≤ transferExcess (target 0) j ∧ transferExcess (target 0) j ≤ 15 / 8 ∧
        0 ≤ transferExcess (target 1) j ∧ transferExcess (target 1) j ≤ 25 / 32 ∧
        0 ≤ transferExcess (target 2) j ∧ transferExcess (target 2) j ≤ 9 / 32) ∨
      (j = 5 ∧ 15 / 16 ≤ transferExcess (target 0) j ∧ transferExcess (target 0) j ≤ 105 / 16 ∧
        75 / 32 ≤ transferExcess (target 1) j ∧ transferExcess (target 1) j ≤ 55 / 16 ∧
        27 / 32 ≤ transferExcess (target 2) j ∧ transferExcess (target 2) j ≤ 45 / 32))

theorem transferredExcess_20 (target : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (h : ∀ u a d, (S3ImageNet.adamwReadings u a d).Admits (target u a d)) :
    TransferredExcess target (1 / 20) := by
  obtain ⟨l0, u0⟩ := adamw1_excess20 (target 0) (h 0)
  obtain ⟨l1, u1⟩ := adamw16_excess20 (target 1) (h 1)
  obtain ⟨l2, u2⟩ := adamw64_excess20 (target 2) (h 2)
  exact ⟨4, by decide +kernel, Or.inl ⟨rfl, l0, u0, l1, u1, l2, u2⟩⟩

theorem transferredExcess_10 (target : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (h : ∀ u a d, (S3ImageNet.adamwReadings u a d).Admits (target u a d)) :
    TransferredExcess target (1 / 10) := by
  obtain ⟨l0, u0⟩ := adamw1_excess10 (target 0) (h 0)
  obtain ⟨l1, u1⟩ := adamw16_excess10 (target 1) (h 1)
  obtain ⟨l2, u2⟩ := adamw64_excess10 (target 2) (h 2)
  exact ⟨5, by decide +kernel, Or.inr ⟨rfl, l0, u0, l1, u1, l2, u2⟩⟩

/-- Transfer findings for complete source tables (CIFAR-10 normalized, 25, 100 and 400
epochs) and complete AdamW target tables (ImageNet32x32, 1, 16 and 64 epochs). Every
retained global minimizer of every source table has normalized decay 1/20 or 1/10,
and 1/20 at 25 epochs. Its own value, transferred by value, has the stated target
excess at every target budget. -/
def TransferFindings (cifar : Fin 3 → Fin 6 → Fin 5 → ℚ) (target : Fin 3 → Fin 6 → Fin 7 → ℚ) :
    Prop :=
  (∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => cifar 0 c.1 c.2),
    S3Cifar.normDecay c.2 = 1 / 20 ∧ TransferredExcess target (S3Cifar.normDecay c.2)) ∧
  (∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => cifar 1 c.1 c.2),
    (S3Cifar.normDecay c.2 = 1 / 20 ∨ S3Cifar.normDecay c.2 = 1 / 10) ∧
      TransferredExcess target (S3Cifar.normDecay c.2)) ∧
  (∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => cifar 2 c.1 c.2),
    (S3Cifar.normDecay c.2 = 1 / 20 ∨ S3Cifar.normDecay c.2 = 1 / 10) ∧
      TransferredExcess target (S3Cifar.normDecay c.2))

theorem transferFindings_of_admitted (cifar : Fin 3 → Fin 6 → Fin 5 → ℚ)
    (target : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (hc : ∀ t a d, (S3Cifar.normReadings t a d).Admits (cifar t a d))
    (ht : ∀ u a d, (S3ImageNet.adamwReadings u a d).Admits (target u a d)) :
    TransferFindings cifar target := by
  obtain ⟨-, -, -, h25, h100, h400, -, -⟩ :=
    normFindings_of_admitted (cifar 0) (cifar 1) (cifar 2) (hc 0) (hc 1) (hc 2)
  have t20 := transferredExcess_20 target ht
  have t10 := transferredExcess_10 target ht
  have pick : ∀ v : ℚ, (v = 1 / 20 ∨ v = 1 / 10) → TransferredExcess target v := by
    rintro v (hv | hv)
    · rw [hv]
      exact t20
    · rw [hv]
      exact t10
  refine ⟨fun c hcm => ?_, fun c hcm => ?_, fun c hcm => ?_⟩
  · have hv := h25 c hcm
    exact ⟨hv, pick _ (Or.inl hv)⟩
  · have hv := h100 c hcm
    exact ⟨hv, pick _ hv⟩
  · have hv := h400 c hcm
    exact ⟨hv, pick _ hv⟩

/-! ## ImageNet32x32 surfaces and the cross-optimizer comparison -/

/-- Findings for the complete AdamW and SGDW target tables at all three budgets. Each
retains a global minimizer, and every retained minimizer's decay index lies in
the possible set of its own readings. -/
def ImageNetFindings (adamw sgdw : Fin 3 → Fin 6 → Fin 7 → ℚ) : Prop :=
  ∀ u : Fin 3,
    (minimizers Finset.univ (fun c : Fin 6 × Fin 7 => adamw u c.1 c.2)).Nonempty ∧
    (minimizers Finset.univ (fun c : Fin 6 × Fin 7 => sgdw u c.1 c.2)).Nonempty ∧
    (∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 7 => adamw u c.1 c.2),
      c.2 ∈ possibleDecays (S3ImageNet.adamwReadings u)) ∧
    (∀ c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 7 => sgdw u c.1 c.2),
      c.2 ∈ possibleDecays (S3ImageNet.sgdwReadings u))

theorem imageNetFindings_of_admitted (adamw sgdw : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (ha : ∀ u a d, (S3ImageNet.adamwReadings u a d).Admits (adamw u a d))
    (hs : ∀ u a d, (S3ImageNet.sgdwReadings u a d).Admits (sgdw u a d)) :
    ImageNetFindings adamw sgdw := fun u =>
  ⟨(minimizers_nonempty_iff _ _).mpr ⟨(0, 0), Finset.mem_univ _⟩,
    (minimizers_nonempty_iff _ _).mpr ⟨(0, 0), Finset.mem_univ _⟩,
    fun _ hc => minimizer_decay_mem (S3ImageNet.adamwReadings u) (adamw u) (ha u) hc,
    fun _ hc => minimizer_decay_mem (S3ImageNet.sgdwReadings u) (sgdw u) (hs u) hc⟩

/-- Possible cells used as cross-optimizer witnesses, each a closed check of the
defining condition over all 42 cells. -/
theorem adamw1_possible_11 :
    ((1, 1) : Fin 6 × Fin 7) ∈ possibleMinimizers (S3ImageNet.adamwReadings 0) :=
  (mem_possibleMinimizers _ _).mpr (by decide +kernel)

theorem sgdw1_possible_04 :
    ((0, 4) : Fin 6 × Fin 7) ∈ possibleMinimizers (S3ImageNet.sgdwReadings 0) :=
  (mem_possibleMinimizers _ _).mpr (by decide +kernel)

theorem adamw16_possible_22 :
    ((2, 2) : Fin 6 × Fin 7) ∈ possibleMinimizers (S3ImageNet.adamwReadings 1) :=
  (mem_possibleMinimizers _ _).mpr (by decide +kernel)

theorem sgdw16_possible_04 :
    ((0, 4) : Fin 6 × Fin 7) ∈ possibleMinimizers (S3ImageNet.sgdwReadings 1) :=
  (mem_possibleMinimizers _ _).mpr (by decide +kernel)

theorem adamw64_possible_32 :
    ((3, 2) : Fin 6 × Fin 7) ∈ possibleMinimizers (S3ImageNet.adamwReadings 2) :=
  (mem_possibleMinimizers _ _).mpr (by decide +kernel)

theorem sgdw64_possible_14 :
    ((1, 4) : Fin 6 × Fin 7) ∈ possibleMinimizers (S3ImageNet.sgdwReadings 2) :=
  (mem_possibleMinimizers _ _).mpr (by decide +kernel)

theorem decay_witness_values :
    S3ImageNet.decay 1 ≠ S3ImageNet.decay 4 ∧ S3ImageNet.decay 2 ≠ S3ImageNet.decay 4 := by
  decide +kernel

/-- The readings do not imply equality of decay values for every pair of retained
AdamW and SGDW minimizers, at any of the three budgets. The statement negates the
universal proposition over all admitted pairs of tables and all pairs of retained
minimizers. One witnessing pair has decays 1/160 and 1/20 at 1 epoch, and 1/80 and
1/20 at 16 and 64 epochs. The constructed tables can have tied minimizers and
overlapping optimal-decay sets; no disjointness or uniqueness is asserted.
These are admitted rational tables, not historical executions. -/
theorem cross_optimizer_not_entailed :
    (¬ ∀ sA sS : Fin 6 → Fin 7 → ℚ,
      (∀ a d, (S3ImageNet.adamwReadings 0 a d).Admits (sA a d)) →
      (∀ a d, (S3ImageNet.sgdwReadings 0 a d).Admits (sS a d)) →
      ∀ cA ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 7 => sA c.1 c.2),
      ∀ cS ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 7 => sS c.1 c.2),
        S3ImageNet.decay cA.2 = S3ImageNet.decay cS.2) ∧
    (¬ ∀ sA sS : Fin 6 → Fin 7 → ℚ,
      (∀ a d, (S3ImageNet.adamwReadings 1 a d).Admits (sA a d)) →
      (∀ a d, (S3ImageNet.sgdwReadings 1 a d).Admits (sS a d)) →
      ∀ cA ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 7 => sA c.1 c.2),
      ∀ cS ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 7 => sS c.1 c.2),
        S3ImageNet.decay cA.2 = S3ImageNet.decay cS.2) ∧
    (¬ ∀ sA sS : Fin 6 → Fin 7 → ℚ,
      (∀ a d, (S3ImageNet.adamwReadings 2 a d).Admits (sA a d)) →
      (∀ a d, (S3ImageNet.sgdwReadings 2 a d).Admits (sS a d)) →
      ∀ cA ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 7 => sA c.1 c.2),
      ∀ cS ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 7 => sS c.1 c.2),
        S3ImageNet.decay cA.2 = S3ImageNet.decay cS.2) :=
  ⟨not_entailed_of_possible (S3ImageNet.adamwReadings 0) (S3ImageNet.sgdwReadings 0)
      (fun i k => S3ImageNet.decay i = S3ImageNet.decay k) adamw1_possible_11 sgdw1_possible_04
      decay_witness_values.1,
    not_entailed_of_possible (S3ImageNet.adamwReadings 1) (S3ImageNet.sgdwReadings 1)
      (fun i k => S3ImageNet.decay i = S3ImageNet.decay k) adamw16_possible_22 sgdw16_possible_04
      decay_witness_values.2,
    not_entailed_of_possible (S3ImageNet.adamwReadings 2) (S3ImageNet.sgdwReadings 2)
      (fun i k => S3ImageNet.decay i = S3ImageNet.decay k) adamw64_possible_32 sgdw64_possible_14
      decay_witness_values.2⟩

/-! ## From the reported-observation premises -/

/-- Complete 6 x 7 tables from cellwise premises over one designated run collection
per budget. Each budget uses `ReportedSupplement2.table_of_reportedHolds`. -/
theorem targetTables_of_reportedHolds (observation : Fin 3 → Fin 6 → Fin 7 → ReportedObservation)
    (runs : Fin 3 → DesignatedRuns) (h : ∀ u a d, ReportedHolds (observation u a d) (runs u).runs) :
    ∃ score : Fin 3 → Fin 6 → Fin 7 → ℚ, ∀ u a d,
      (observation u a d).meaning.quantity (runs u).runs = some (score u a d) ∧
        (observation u a d).reading.Admits (score u a d) := by
  choose score hscore using fun u =>
    ReportedSupplement2.table_of_reportedHolds (observation u) (runs u) (h u)
  exact ⟨score, hscore⟩

/-- The terminal reading of Appendix D's transfer and cross-optimizer statements.

Premises: the 90 CIFAR-10 normalized node observations and the 252 ImageNet32x32
node observations, one designated run collection per panel.

Conclusion:
* the nine complete score tables, each entry the designated quantity of its node
  meaning and admitted by its reading;
* the ImageNet32x32 findings (retained minimizers and possible decay sets of all
  six panels);
* the transfer findings: the actual minimizing CIFAR-10 decays and their AdamW
  target excess at every budget.

What the readings leave undetermined across optimizers is stated by
`cross_optimizer_not_entailed`. -/
theorem reported_normalization_transfer (cifarNorm adamw sgdw : Fin 3 → DesignatedRuns)
    (hc : ∀ t a d, ReportedHolds (S3Cifar.normObservation t a d) (cifarNorm t).runs)
    (ha : ∀ u a d, ReportedHolds (S3ImageNet.adamwObservation u a d) (adamw u).runs)
    (hs : ∀ u a d, ReportedHolds (S3ImageNet.sgdwObservation u a d) (sgdw u).runs) :
    ∃ (cifarScore : Fin 3 → Fin 6 → Fin 5 → ℚ) (adamwScore sgdwScore : Fin 3 → Fin 6 → Fin 7 → ℚ),
      (∀ t a d, (S3Cifar.normObservation t a d).meaning.quantity (cifarNorm t).runs =
          some (cifarScore t a d) ∧ (S3Cifar.normReadings t a d).Admits (cifarScore t a d)) ∧
      (∀ u a d, (S3ImageNet.adamwObservation u a d).meaning.quantity (adamw u).runs =
          some (adamwScore u a d) ∧ (S3ImageNet.adamwReadings u a d).Admits (adamwScore u a d)) ∧
      (∀ u a d, (S3ImageNet.sgdwObservation u a d).meaning.quantity (sgdw u).runs =
          some (sgdwScore u a d) ∧ (S3ImageNet.sgdwReadings u a d).Admits (sgdwScore u a d)) ∧
      ImageNetFindings adamwScore sgdwScore ∧
      TransferFindings cifarScore adamwScore := by
  obtain ⟨cifarScore, hcs⟩ := tables_of_reportedHolds S3Cifar.normObservation cifarNorm hc
  obtain ⟨adamwScore, has⟩ := targetTables_of_reportedHolds S3ImageNet.adamwObservation adamw ha
  obtain ⟨sgdwScore, hss⟩ := targetTables_of_reportedHolds S3ImageNet.sgdwObservation sgdw hs
  have hcr : ∀ t a d, (S3Cifar.normReadings t a d).Admits (cifarScore t a d) :=
    fun t a d => (hcs t a d).2
  have har : ∀ u a d, (S3ImageNet.adamwReadings u a d).Admits (adamwScore u a d) :=
    fun u a d => (has u a d).2
  have hsr : ∀ u a d, (S3ImageNet.sgdwReadings u a d).Admits (sgdwScore u a d) :=
    fun u a d => (hss u a d).2
  exact ⟨cifarScore, adamwScore, sgdwScore,
    fun t a d => ⟨(hcs t a d).1, hcr t a d⟩,
    fun u a d => ⟨(has u a d).1, har u a d⟩,
    fun u a d => ⟨(hss u a d).1, hsr u a d⟩,
    imageNetFindings_of_admitted adamwScore sgdwScore har hsr,
    transferFindings_of_admitted cifarScore adamwScore hcr har⟩

end AdamW.ReportedNormalizationTransfer
