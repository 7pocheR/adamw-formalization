import AdamW.EmpiricalConfigurationOrder
import AdamW.EmpiricalConfigurationRanksChecks

/-! Synthetic order realizations, including the already accepted complete
original paired inputs. No historical tie-breaking rule is supplied. -/

namespace AdamW.EmpiricalConfigurationOrder.Checks

open EmpiricalConfigurationRanks
open EmpiricalConfigurationRanks.Checks
open EmpiricalPairedComparison.Checks (originalInput)

/-- A tied block strictly between a better and a worse cell. -/
def middleScores (cell : Cell 1 4) : Rat :=
  if cell.2 = 0 then 0 else if cell.2 = 3 then 2 else 1

theorem middle_tie_counts :
    lowerCount middleScores (0, 1) = 1 ∧
      upperCount middleScores (0, 1) = 3 ∧ tieCount middleScores (0, 1) = 2 := by
  decide +kernel

theorem middle_tie_realizes_both :
    (∃ order : Ordering middleScores, position order (0, 1) = 2) ∧
      (∃ order : Ordering middleScores, position order (0, 1) = 3) := by
  constructor
  · exact realize middleScores (0, 1) 2 (by decide +kernel)
  · exact realize middleScores (0, 1) 3 (by decide +kernel)

theorem middle_tie_excludes_outside :
    ∀ order : Ordering middleScores,
      position order (0, 1) ≠ 1 ∧ position order (0, 1) ≠ 4 := by
  intro order
  have interval := position_mem order (0, 1)
  constructor
  · intro same
    rw [same] at interval
    exact (by decide +kernel : 1 ∉ positions middleScores (0, 1)) interval
  · intro same
    rw [same] at interval
    exact (by decide +kernel : 4 ∉ positions middleScores (0, 1)) interval

theorem middle_boundary_changes_membership :
    (∃ order : Ordering middleScores, position order (0, 1) ≤ 2) ∧
      (∃ order : Ordering middleScores, 2 < position order (0, 1)) :=
  (boundary_iff_orders middleScores (0, 1) 2).mp (by decide +kernel)

theorem strict_scores_force_positions (order : Ordering middleScores) :
    position order (0, 0) < position order (0, 1) ∧
      position order (0, 1) < position order (0, 3) := by
  constructor
  · exact position_lt_of_score_lt order _ _ (by decide +kernel)
  · exact position_lt_of_score_lt order _ _ (by decide +kernel)

theorem zero_k_in_no_order :
    ¬ ∃ order : Ordering middleScores, position order (0, 1) ≤ 0 := by
  rw [← possible_iff_order]
  decide +kernel

theorem oversized_k_in_every_order :
    ∀ order : Ordering middleScores, position order (0, 1) ≤ 7 :=
  (guaranteed_iff_orders middleScores (0, 1) 7).mp (by decide +kernel)

theorem empty_domain_has_an_order :
    Nonempty (Ordering (fun cell : Cell 0 3 => Fin.elim0 cell.1)) :=
  ordering_nonempty _

/-- The twelve-way boundary example retains its complete original-input
acceptance, and the last indexed cell can occupy either extreme position. -/
theorem original_twelve_way_extremes :
    importRanks tieInput .top1 = some tieRanked ∧
      (∃ order : Ordering tieRanked.scores, position order (0, 11) = 1) ∧
      (∃ order : Ordering tieRanked.scores, position order (0, 11) = 12) := by
  refine ⟨tied_import, ?_, ?_⟩
  · exact realize tieRanked.scores (0, 11) 1 (by decide +kernel)
  · exact realize tieRanked.scores (0, 11) 12 (by decide +kernel)

/-- The same original configuration may be inside or outside the first ten
under valid orderings; no arbitrary ten tied winners are supplied. -/
theorem original_twelve_way_first_ten :
    (∃ order : Ordering tieRanked.scores, position order (0, 11) ≤ 10) ∧
      (∃ order : Ordering tieRanked.scores, 10 < position order (0, 11)) :=
  (boundary_iff_orders tieRanked.scores (0, 11) 10).mp (by decide +kernel)

/-- In the seven-plus-one original batch example, every rounded ordering puts
the first configuration second, but an exact-score ordering can put it first. -/
theorem original_rounded_vs_exact_order :
    importRanks (originalInput false .finalEligible) .top1 = some roundedRanked ∧
      (∀ order : Ordering roundedRanked.scores, position order (0, 0) = 2) ∧
      (∃ order : Ordering
        (fun cell => (roundedRanked.selected.report .top1 cell).exact),
        position order (0, 0) = 1) := by
  refine ⟨rounded_import, ?_, ?_⟩
  · intro order
    have interval := (mem_positions _ _ _).mp (position_mem order (0, 0))
    have lower : lowerCount roundedRanked.scores (0, 0) = 1 := by decide +kernel
    have upper : upperCount roundedRanked.scores (0, 0) = 2 := by decide +kernel
    omega
  · exact realize _ (0, 0) 1 (by decide +kernel)

theorem original_word_retained_at_realized_position :
    ∃ order : Ordering tieRanked.scores, position order (0, 11) = 12 ∧
      (tieInput.entries (0, 11, tieRanked.selected.endpoint (0, 11))).status = .complete ∧
      ∃ raw, (tieInput.entries (0, 11, tieRanked.selected.endpoint (0, 11))).payload = some raw ∧
        (tieRanked.selected.report .top1 (0, 11)).originalWord = raw.test.final .top1 ∧
        BinaryFloat.toRat (raw.test.final .top1) = some (tieRanked.scores (0, 11)) :=
  original_position_realization tieInput .top1 tieRanked tied_import (0, 11) 12
    (by decide +kernel)

/-- Ordering the accepted score table does not bypass rejection of an absent
nonselected original record. -/
theorem original_missing_record_still_rejected :
    importRanks EmpiricalPairedComparison.Checks.missingInput .top1 = none :=
  missing_nonselected_record_rejected

end AdamW.EmpiricalConfigurationOrder.Checks
