import AdamW.EmpiricalConfigurationRanks
import AdamW.EmpiricalPairedComparisonChecks

/-! Synthetic complete original inputs for finite configuration rank bounds.
The boundary example has twelve tied configurations and a first-ten query. -/

namespace AdamW.EmpiricalConfigurationRanks.Checks

open ExperimentComparisons ExperimentDesign MatchedLoss
open EmpiricalPairedSelection.Checks (expected compactSelected compactPair)
open EmpiricalPairedComparison.Checks (originalInput originalInput_selected)

def roundedRanked : Ranked (originalInput false .finalEligible) .top1 :=
  ⟨compactSelected false .finalEligible⟩

theorem rounded_import :
    importRanks (originalInput false .finalEligible) .top1 = some roundedRanked := by
  unfold importRanks
  rw [originalInput_selected]
  rfl

/-- Moving one error between batches of sizes seven and one preserves exact
error but changes the original rounded rank. -/
theorem original_rounded_and_exact_ranks_differ :
    (importRanks (originalInput false .finalEligible) .top1).map (fun ranked =>
      (ranked.lower (0, 0), ranked.upper (0, 0), ranked.lower (0, 1), ranked.upper (0, 1),
        ranked.firstKPossible 1,
        lowerCount (fun cell => (ranked.selected.report .top1 cell).exact) (0, 0),
        upperCount (fun cell => (ranked.selected.report .top1 cell).exact) (0, 0),
        (possible (fun cell => (ranked.selected.report .top1 cell).exact) 1).card)) =
      some (1, 2, 0, 1, {(0, 1)}, 0, 2, 2) := by
  rw [rounded_import]
  simp only [Option.map]
  apply congrArg some
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_
    (Prod.ext ?_ (Prod.ext ?_ ?_))))))
  all_goals decide +kernel

theorem possible_first_matches_imported_minimizers :
    roundedRanked.firstKPossible 1 = roundedRanked.selected.configurations .top1 :=
  roundedRanked.first_one

/-- The missing slot belongs to the nonwinning configuration and a nonselected
epoch. The complete original importer still rejects the rank query. -/
theorem missing_nonselected_record_rejected :
    importRanks EmpiricalPairedComparison.Checks.missingInput .top1 = none :=
  rejects_missing _ _ (0, 0, 0) (by decide +kernel)

def tieDesign : Design .epochs 1 where
  plan :=
    { budget := fun _ => 21
      budget_nonneg := fun _ => by decide
      budget_monotone := fun _ _ _ => le_rfl
      eligible := Finset.univ }
  horizon := 21
  horizon_nonneg := by decide
  checkpoint_le_horizon := fun _ => le_rfl
  rule := .finalEligible
  conditions := ExperimentDesign.Examples.conditions

def tieSizes : ObservationIndex 1 12 1 → Fin 2 → Nat :=
  fun _ => EmpiricalLoss.Checks.sizes

def tieRaw (i : ObservationIndex 1 12 1) : EmpiricalLossExperiment.RawObservation 2 2 :=
  { EmpiricalPairedSelection.Checks.raw false (0, 0, 0) with
    rateIndex := i.1.val, decayIndex := i.2.1.val }

def tieEntries (i : ObservationIndex 1 12 1) :
    ResultEntry (EmpiricalLossExperiment.RawObservation 2 2) := ⟨.complete, some (tieRaw i)⟩

def tieInput : EmpiricalPairedComparison.Input expected 1 12 1 2 2 where
  startEpoch := 21
  design := tieDesign
  grid := ExperimentDesign.Examples.grid 1 12
  sizes := tieSizes
  method := .adamw
  convention := .normalizedDecay
  entries := tieEntries

def tiePair : EmpiricalLossExperiment.Paired 8 6 2 := compactPair false (0, 0, 0)

theorem tie_entry (i : ObservationIndex 1 12 1) :
    EmpiricalLossExperiment.projectEntry expected i.1.val i.2.1.val (21 + i.2.2.val)
      (tieSizes i) (tieEntries i) = some tiePair := by
  rcases i with ⟨a, b, e⟩
  fin_cases a
  fin_cases e
  have training : EmpiricalLoss.projectEpoch 21 (tieSizes (0, b, 0))
      (tieRaw (0, b, 0)).training (tieRaw (0, b, 0)).lossWords (tieRaw (0, b, 0)).lossFinal =
      some tiePair.training := (Option.some_get _).symm
  have coordinates : (tieRaw (0, b, 0)).rateIndex = 0 ∧
      (tieRaw (0, b, 0)).decayIndex = b.val ∧ (tieRaw (0, b, 0)).test.epoch = 21 :=
    ⟨rfl, rfl, rfl⟩
  have test : EmpiricalSelection.projectPair expected (tieRaw (0, b, 0)).test =
      some tiePair.test := EmpiricalPairedSelection.Checks.test_compact false 21
  change EmpiricalLossExperiment.projectObservation expected 0 b.val 21
    (tieSizes (0, b, 0)) (tieRaw (0, b, 0)) = some tiePair
  rw [EmpiricalLossExperiment.projectObservation, if_pos coordinates, training]
  simp only [Bind.bind, Pure.pure, Option.bind]
  simp only [test, Bind.bind, Pure.pure, Option.bind]

theorem tie_pairs :
    EmpiricalPairedSelection.projectPairs expected 21 tieSizes tieEntries =
      some (fun _ => tiePair) := by
  have completeEntries : complete
      (EmpiricalPairedSelection.pairEntries expected 21 tieSizes tieEntries) = true := by
    apply (complete_iff _).mpr
    intro i
    simp only [EmpiricalPairedSelection.pairEntries, ResultEntry.acceptedValue,
      tieEntries, if_pos rfl]
    change (EmpiricalLossExperiment.projectEntry expected i.1.val i.2.1.val
      (21 + i.2.2.val) (tieSizes i) (tieEntries i)).isSome = true
    rw [tie_entry]
    rfl
  rw [EmpiricalPairedSelection.projectPairs, dif_pos completeEntries]
  congr 1
  funext i
  have preserved := (extract_preserves
    (EmpiricalPairedSelection.pairEntries expected 21 tieSizes tieEntries) completeEntries i).2
  exact Option.some.inj (preserved.symm.trans (tie_entry i))

def tieExperiment := EmpiricalLossExperiment.importExperiment expected 21 tieDesign
  tieInput.grid tieSizes .adamw .normalizedDecay tieEntries

private theorem tie_budgets :
    ∀ i : Fin 1, tieDesign.plan.budget i = ((21 + i.val : Nat) : Rat) := by
  intro i
  fin_cases i <;> decide +kernel

private theorem tie_projected :
    EmpiricalLossExperiment.projectedEntries expected 21 tieSizes tieEntries =
      fun _ => ⟨.complete, some tiePair.observation⟩ := by
  funext i
  unfold EmpiricalLossExperiment.projectedEntries
  rw [tie_entry]
  rfl

private theorem tie_compact_accepted :
    acceptsEntries (fun i => List.ofFn (tieSizes i))
      (fun _ : ObservationIndex 1 12 1 => (⟨.complete, some tiePair.observation⟩ :
        ResultEntry (CheckpointObservation 8 6))) = true := by
  decide +kernel

private theorem tie_projected_accepted :
    acceptsEntries (fun i => List.ofFn (tieSizes i))
      (EmpiricalLossExperiment.projectedEntries expected 21 tieSizes tieEntries) = true := by
  rw [tie_projected]
  exact tie_compact_accepted

private theorem tie_imported_eq :
    tieExperiment = some (LossExperiment.ofEntries .adamw .normalizedDecay
      (EmpiricalLossExperiment.projectedEntries expected 21 tieSizes tieEntries)
      tie_projected_accepted) := by
  unfold tieExperiment EmpiricalLossExperiment.importExperiment
  rw [if_pos tie_budgets]
  exact (LossExperiment.importEntries_eq_some_iff _ _ _ _).mpr ⟨tie_projected_accepted, rfl⟩

theorem tie_original_product_accepted : tieExperiment.isSome = true := by
  rw [tie_imported_eq]
  rfl

def tieSelected : EmpiricalPairedSelection.Selected expected tieDesign tieInput.grid tieSizes :=
  ⟨tieExperiment.get tie_original_product_accepted, fun _ => tiePair, by
    change (Finset.univ : Finset (Fin 1)).Nonempty
    decide⟩

def tieRanked : Ranked tieInput .top1 := ⟨tieSelected⟩

theorem tied_import : importRanks tieInput .top1 = some tieRanked := by
  have experiment : EmpiricalLossExperiment.importExperiment expected 21 tieDesign
      tieInput.grid tieSizes .adamw .normalizedDecay tieEntries =
      some (tieExperiment.get tie_original_product_accepted) :=
    (Option.some_get tie_original_product_accepted).symm
  have selected : tieInput.select = some tieSelected := by
    change EmpiricalPairedSelection.importSelected expected 21 tieDesign tieInput.grid
      tieSizes .adamw .normalizedDecay tieEntries = some tieSelected
    unfold EmpiricalPairedSelection.importSelected
    rw [experiment, tie_pairs]
    rfl
  unfold importRanks
  rw [selected]
  rfl

/-- No arbitrary tenth place is invented: all twelve tied cells are possible,
and none is guaranteed to appear in a size-ten selection. -/
theorem all_boundary_ties_retained :
    (importRanks tieInput .top1).map (fun ranked =>
      (ranked.lower (0, 0), ranked.upper (0, 0),
        (ranked.firstKPossible 10).card, (ranked.firstKGuaranteed 10).card,
        decide ((0, 11) ∈ ranked.firstKPossible 10))) = some (0, 12, 12, 0, true) := by
  rw [tied_import]
  decide +kernel

theorem zero_k_has_no_cells :
    tieRanked.firstKPossible 0 = ∅ ∧ tieRanked.firstKGuaranteed 0 = ∅ :=
  zero_k tieRanked.scores

theorem oversized_k_has_all_cells :
    tieRanked.firstKPossible 20 = Finset.univ ∧ tieRanked.firstKGuaranteed 20 = Finset.univ :=
  oversized_k tieRanked.scores 20 (by decide)

theorem empty_configuration_domain :
    possible (fun cell : Cell 0 3 => Fin.elim0 cell.1) 10 = ∅ ∧
      guaranteed (fun cell : Cell 0 3 => Fin.elim0 cell.1) 10 = ∅ :=
  empty_domain _ 10 (by decide)

end AdamW.EmpiricalConfigurationRanks.Checks
