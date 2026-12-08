import AdamW.EmpiricalRoundedSlices
import AdamW.EmpiricalConfigurationRanksChecks

/-! Synthetic original-input slice queries. Prior checked projections are
reused; no paper measurements or historical selection protocol is asserted. -/

namespace AdamW.EmpiricalRoundedSlices.Checks

open ExperimentComparisons ExperimentDesign MatchedLoss
open EmpiricalPairedSelection.Checks (expected compactSelected lateFinal)
open EmpiricalPairedComparison.Checks (originalInput originalInput_selected)
open EmpiricalConfigurationRanks.Checks (tieInput tieSelected tieRanked)

def rounded : Slices (originalInput false .finalEligible) .top1 :=
  ⟨compactSelected false .finalEligible⟩

theorem rounded_import :
    importSlices (originalInput false .finalEligible) .top1 = some rounded := by
  unfold importSlices
  rw [originalInput_selected]
  rfl

/-- Exact percentages tie, but the original rounded slice has one winning
decay. The original final endpoint and its budget remain attached. -/
theorem rounded_slice_differs_from_exact :
    (importSlices (originalInput false .finalEligible) .top1).map (fun s =>
      (s.bestDecays 0,
        minimizers Finset.univ (fun b => (s.selected.report .top1 (0, b)).exact),
        s.decayMinimum 0, s.budget (0, 1), (s.selected.endpoint (0, 1)).val)) =
      some ({1}, {0, 1}, some (25 / 2 : Rat), (22 : Rat), 1) := by
  rw [rounded_import]
  simp only [Option.map_some]
  apply congrArg some
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  all_goals decide +kernel

theorem original_rate_slices :
    (importSlices (originalInput false .finalEligible) .top1).map (fun s =>
      (s.bestRates 0, s.bestRates 1, s.rateMinimum 1)) =
      some ({0}, {0}, some (25 / 2 : Rat)) := by
  rw [rounded_import]
  decide +kernel

/-- This is the retained original winning word and both computed signed
discrepancies, not an exact-count value substituted for the rounded report. -/
theorem original_word_and_discrepancies :
    (importSlices (originalInput false .finalEligible) .top1).map (fun s =>
      ((s.selected.report .top1 (0, 1)).originalWord,
        (s.selected.report .top1 (0, 1)).exact,
        (s.selected.report .top1 (0, 1)).discrepancy,
        (s.selected.report .top1 (0, 0)).discrepancy)) =
      some (lateFinal, (25 / 2 : Rat), 0, 1 / (2 ^ 48 : Rat)) := by
  rw [rounded_import]
  decide +kernel

theorem same_endpoint_exact_transfer :
    (rounded.selected.report .top1 (0, 0)).exact ≤
        (rounded.selected.report .top1 (0, 1)).exact ↔
      (rounded.selected.report .top1 (0, 0)).value -
          (rounded.selected.report .top1 (0, 1)).value ≤
        (rounded.selected.report .top1 (0, 0)).discrepancy -
          (rounded.selected.report .top1 (0, 1)).discrepancy :=
  exact_comparison_iff _ _ _ rounded_import (0, 0) (0, 1)

def tied : Slices tieInput .top1 := ⟨tieSelected⟩

theorem tied_import : importSlices tieInput .top1 = some tied := by
  have selected : tieInput.select = some tieRanked.selected :=
    EmpiricalConfigurationRanks.importRanks_sound tieInput .top1 tieRanked
      EmpiricalConfigurationRanks.Checks.tied_import
  unfold importSlices
  rw [selected]
  rfl

theorem all_twelve_original_decay_ties :
    (importSlices tieInput .top1).map (fun s =>
      ((s.bestDecays 0).card, decide (0 ∈ s.bestDecays 0), decide (11 ∈ s.bestDecays 0))) =
      some (12, true, true) := by
  rw [tied_import]
  decide +kernel

/-- The absent slot is a nonwinning configuration and a nonselected epoch.
The complete original gate still rejects the entire slice query. -/
theorem missing_nonwinner_rejected :
    importSlices EmpiricalPairedComparison.Checks.missingInput .top1 = none :=
  rejects_missing _ _ (0, 0, 0) (by decide +kernel)

def failedNonwinner : EmpiricalPairedComparison.Input expected 1 2 2 2 2 :=
  { originalInput false .finalEligible with entries i :=
      if i = (0, 0, 0) then
        ⟨.failed, some (EmpiricalPairedSelection.Checks.raw false i)⟩
      else EmpiricalPairedSelection.Checks.entries false i }

theorem failed_nonwinner_with_payload_rejected : importSlices failedNonwinner .top1 = none := by
  have rejected : failedNonwinner.select.isNone = true :=
    EmpiricalPairedSelection.Checks.original_failed_outer_entry_rejected
  cases result : failedNonwinner.select with
  | none => simp [importSlices, result]
  | some selected => simp [result] at rejected

def earlier : Slices (originalInput false (.earliestBest .top1)) .top1 :=
  ⟨compactSelected false (.earliestBest .top1)⟩

theorem earlier_import :
    importSlices (originalInput false (.earliestBest .top1)) .top1 = some earlier := by
  unfold importSlices
  rw [originalInput_selected]
  rfl

/-- Two explicitly different endpoint policies retain the same slice winner
but different budgets. No common-budget comparison follows from that winner. -/
theorem same_slice_winner_different_policy_budgets :
    ((importSlices (originalInput false (.earliestBest .top1)) .top1).map
        (fun s => (s.bestDecays 0, s.budget (0, 1))),
      (importSlices (originalInput false .finalEligible) .top1).map
        (fun s => (s.bestDecays 0, s.budget (0, 1)))) =
      (some ({1}, (21 : Rat)), some ({1}, (22 : Rat))) := by
  rw [earlier_import, rounded_import]
  decide +kernel

def noDecays : EmpiricalPairedComparison.Input expected 1 0 2 2 2 where
  startEpoch := 21
  design := (originalInput false .finalEligible).design
  grid := ExperimentDesign.Examples.grid 1 0
  sizes i := Fin.elim0 i.2.1
  method := .adamw
  convention := .normalizedDecay
  entries i := Fin.elim0 i.2.1

def noRates : EmpiricalPairedComparison.Input expected 0 1 2 2 2 where
  startEpoch := 21
  design := (originalInput false .finalEligible).design
  grid := ExperimentDesign.Examples.grid 0 1
  sizes i := Fin.elim0 i.1
  method := .adamw
  convention := .normalizedDecay
  entries i := Fin.elim0 i.1

theorem empty_decay_axis_has_no_minimum :
    (importSlices noDecays .top1).map (fun s => (s.bestDecays 0, s.decayMinimum 0)) =
      some (∅, none) := by
  decide +kernel

theorem empty_rate_axis_has_no_minimum :
    (importSlices noRates .top1).map (fun s => (s.bestRates 0, s.rateMinimum 0)) =
      some (∅, none) := by
  decide +kernel

end AdamW.EmpiricalRoundedSlices.Checks
