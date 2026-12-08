import AdamW.EmpiricalPairedComparison

/-! Full finite slices of retained rounded reports from complete original
paired inputs. Endpoint budgets and exact references remain attached to the
same original records; no common-budget or historical protocol is inferred. -/

namespace AdamW.EmpiricalRoundedSlices

open ExperimentComparisons ExperimentDesign MatchedLoss

variable {n classes r d k trainBatches testBatches : Nat}
  {expected : EvaluationSet n classes}

/-- Keep the accepted complete selection, including its original pairs. -/
structure Slices (input : EmpiricalPairedComparison.Input expected r d k
    trainBatches testBatches) (metric : ClassificationMetric) where
  selected : EmpiricalPairedSelection.Selected expected input.design input.grid input.sizes

def importSlices (input : EmpiricalPairedComparison.Input expected r d k
    trainBatches testBatches) (metric : ClassificationMetric) : Option (Slices input metric) :=
  input.select.map fun selected => ⟨selected⟩

theorem importSlices_sound (input : EmpiricalPairedComparison.Input expected r d k
    trainBatches testBatches) (metric : ClassificationMetric) (slices : Slices input metric)
    (accepted : importSlices input metric = some slices) :
    input.select = some slices.selected := by
  unfold importSlices at accepted
  cases result : input.select with
  | none => simp [result] at accepted
  | some selected =>
      simp only [result, Option.map_some, Option.some.injEq] at accepted
      cases accepted
      rfl

namespace Slices

variable {input : EmpiricalPairedComparison.Input expected r d k trainBatches testBatches}
  {metric : ClassificationMetric}

def bestDecays (slices : Slices input metric) (a : Fin r) : Finset (Fin d) :=
  minimizers Finset.univ fun b => (slices.selected.report metric (a, b)).value

def bestRates (slices : Slices input metric) (b : Fin d) : Finset (Fin r) :=
  minimizers Finset.univ fun a => (slices.selected.report metric (a, b)).value

def decayMinimum (slices : Slices input metric) (a : Fin r) : Option Rat :=
  minimumValue Finset.univ fun b => (slices.selected.report metric (a, b)).value

def rateMinimum (slices : Slices input metric) (b : Fin d) : Option Rat :=
  minimumValue Finset.univ fun a => (slices.selected.report metric (a, b)).value

def budget (slices : Slices input metric) (cell : Fin r × Fin d) : Rat :=
  input.design.plan.budget (slices.selected.endpoint cell)

theorem mem_bestDecays (slices : Slices input metric) (a : Fin r) (b : Fin d) :
    b ∈ slices.bestDecays a ↔ ∀ other,
      (slices.selected.report metric (a, b)).value ≤
        (slices.selected.report metric (a, other)).value := by
  simp [bestDecays, IsMinimizer]

theorem mem_bestRates (slices : Slices input metric) (b : Fin d) (a : Fin r) :
    a ∈ slices.bestRates b ↔ ∀ other,
      (slices.selected.report metric (a, b)).value ≤
        (slices.selected.report metric (other, b)).value := by
  simp [bestRates, IsMinimizer]

theorem bestDecays_nonempty (slices : Slices input metric) (a : Fin r) :
    (slices.bestDecays a).Nonempty ↔ 0 < d := by
  rw [bestDecays, minimizers_nonempty_iff]
  exact ⟨fun ⟨b, _⟩ => lt_of_le_of_lt (Nat.zero_le b.val) b.isLt,
    fun h => ⟨⟨0, h⟩, Finset.mem_univ _⟩⟩

theorem bestRates_nonempty (slices : Slices input metric) (b : Fin d) :
    (slices.bestRates b).Nonempty ↔ 0 < r := by
  rw [bestRates, minimizers_nonempty_iff]
  exact ⟨fun ⟨a, _⟩ => lt_of_le_of_lt (Nat.zero_le a.val) a.isLt,
    fun h => ⟨⟨0, h⟩, Finset.mem_univ _⟩⟩

theorem bestDecays_tie (slices : Slices input metric) (a : Fin r) (b c : Fin d)
    (member : b ∈ slices.bestDecays a)
    (same : (slices.selected.report metric (a, c)).value =
      (slices.selected.report metric (a, b)).value) : c ∈ slices.bestDecays a :=
  minimizer_tie _ _ member (Finset.mem_univ _) same

theorem bestRates_tie (slices : Slices input metric) (b : Fin d) (a c : Fin r)
    (member : a ∈ slices.bestRates b)
    (same : (slices.selected.report metric (c, b)).value =
      (slices.selected.report metric (a, b)).value) : c ∈ slices.bestRates b :=
  minimizer_tie _ _ member (Finset.mem_univ _) same

theorem decayMinimum_eq_some (slices : Slices input metric) (a : Fin r) (v : Rat) :
    slices.decayMinimum a = some v ↔
      ∃ b ∈ slices.bestDecays a, (slices.selected.report metric (a, b)).value = v :=
  (minimumValue_eq_some_iff _ _ _).trans (by simp [bestDecays])

theorem rateMinimum_eq_some (slices : Slices input metric) (b : Fin d) (v : Rat) :
    slices.rateMinimum b = some v ↔
      ∃ a ∈ slices.bestRates b, (slices.selected.report metric (a, b)).value = v :=
  (minimumValue_eq_some_iff _ _ _).trans (by simp [bestRates])

theorem empty_decays {emptyInput : EmpiricalPairedComparison.Input expected r 0 k
    trainBatches testBatches} (slices : Slices emptyInput metric) (a : Fin r) :
    slices.bestDecays a = ∅ ∧ slices.decayMinimum a = none := by
  simp [bestDecays, decayMinimum]

theorem empty_rates {emptyInput : EmpiricalPairedComparison.Input expected 0 d k
    trainBatches testBatches} (slices : Slices emptyInput metric) (b : Fin d) :
    slices.bestRates b = ∅ ∧ slices.rateMinimum b = none := by
  simp [bestRates, rateMinimum]

end Slices

section Original

variable (input : EmpiricalPairedComparison.Input expected r d k trainBatches testBatches)
  (metric : ClassificationMetric) (slices : Slices input metric)
  (accepted : importSlices input metric = some slices)

include accepted

theorem original_complete (i : ObservationIndex r d k) :
    (input.entries i).status = .complete :=
  (EmpiricalPairedSelection.original_pair _ _ _ _ _ _ _ _ _
    (importSlices_sound input metric slices accepted) i).1

theorem original_selected_report (cell : Fin r × Fin d) :
    (input.entries (cell.1, cell.2, slices.selected.endpoint cell)).status = .complete ∧
      ∃ raw, (input.entries (cell.1, cell.2, slices.selected.endpoint cell)).payload = some raw ∧
        (slices.selected.report metric cell).originalWord = raw.test.final metric ∧
        BinaryFloat.toRat (raw.test.final metric) = some (slices.selected.report metric cell).value ∧
        (slices.selected.report metric cell).exact = 100 * (checkedCounts expected
          (slices.selected.experiment.observations
            (cell.1, cell.2, slices.selected.endpoint cell)).predictions).rate metric ∧
        (slices.selected.report metric cell).discrepancy =
          (slices.selected.report metric cell).value - (slices.selected.report metric cell).exact :=
  EmpiricalPairedSelection.original_test_metric _ _ _ _ _ _ _ _ _
    (importSlices_sound input metric slices accepted) _ metric

theorem original_budget (cell : Fin r × Fin d) :
    slices.budget cell = ((input.startEpoch + (slices.selected.endpoint cell).val : Nat) : Rat) := by
  have imported := (EmpiricalPairedSelection.importSelected_sound _ _ _ _ _ _ _ _ _
    (importSlices_sound input metric slices accepted)).1
  exact (EmpiricalLossExperiment.importExperiment_entries _ _ _ _ _ _ _ _ _ imported).1 _

omit accepted in
theorem endpoint_preserved (cell : Fin r × Fin d) :
    EmpiricalPairedSelection.endpointIndex input.design.rule input.design.plan.eligible
      (fun i => slices.selected.pairs (cell.1, cell.2, i)) =
        some (slices.selected.endpoint cell) :=
  EmpiricalPairedSelection.chosenEndpoint_returned _ _ _ _

theorem discrepancy (cell : Fin r × Fin d) :
    (slices.selected.report metric cell).discrepancy =
      (slices.selected.report metric cell).value - (slices.selected.report metric cell).exact := by
  obtain ⟨_, raw, _, _, _, _, h⟩ := original_selected_report input metric slices accepted cell
  exact h

/-- Exact comparison at these same endpoints subtracts the two computed signed
discrepancies. No small-error or equal-budget premise is inserted. -/
theorem exact_comparison_iff (left right : Fin r × Fin d) :
    (slices.selected.report metric left).exact ≤ (slices.selected.report metric right).exact ↔
      (slices.selected.report metric left).value - (slices.selected.report metric right).value ≤
        (slices.selected.report metric left).discrepancy -
          (slices.selected.report metric right).discrepancy := by
  have hl := discrepancy input metric slices accepted left
  have hr := discrepancy input metric slices accepted right
  constructor <;> intro h <;> linarith

theorem bestDecay_exact_bound (a : Fin r) (b : Fin d)
    (member : b ∈ slices.bestDecays a) (other : Fin d) :
    (slices.selected.report metric (a, b)).exact ≤
      (slices.selected.report metric (a, other)).exact +
        (slices.selected.report metric (a, other)).discrepancy -
          (slices.selected.report metric (a, b)).discrepancy := by
  have order := (Slices.mem_bestDecays slices a b).mp member other
  have hl := discrepancy input metric slices accepted (a, b)
  have hr := discrepancy input metric slices accepted (a, other)
  linarith

theorem bestRate_exact_bound (b : Fin d) (a : Fin r)
    (member : a ∈ slices.bestRates b) (other : Fin r) :
    (slices.selected.report metric (a, b)).exact ≤
      (slices.selected.report metric (other, b)).exact +
        (slices.selected.report metric (other, b)).discrepancy -
          (slices.selected.report metric (a, b)).discrepancy := by
  have order := (Slices.mem_bestRates slices b a).mp member other
  have hl := discrepancy input metric slices accepted (a, b)
  have hr := discrepancy input metric slices accepted (other, b)
  linarith

theorem exact_decay_minimizer_iff (a : Fin r) (b : Fin d) :
    IsMinimizer Finset.univ (fun other => (slices.selected.report metric (a, other)).exact) b ↔
      ∀ other, (slices.selected.report metric (a, b)).value -
        (slices.selected.report metric (a, other)).value ≤
          (slices.selected.report metric (a, b)).discrepancy -
            (slices.selected.report metric (a, other)).discrepancy := by
  simp only [IsMinimizer, Finset.mem_univ, true_and, forall_const]
  exact forall_congr' fun other => exact_comparison_iff input metric slices accepted (a, b) (a, other)

theorem exact_rate_minimizer_iff (b : Fin d) (a : Fin r) :
    IsMinimizer Finset.univ (fun other => (slices.selected.report metric (other, b)).exact) a ↔
      ∀ other, (slices.selected.report metric (a, b)).value -
        (slices.selected.report metric (other, b)).value ≤
          (slices.selected.report metric (a, b)).discrepancy -
            (slices.selected.report metric (other, b)).discrepancy := by
  simp only [IsMinimizer, Finset.mem_univ, true_and, forall_const]
  exact forall_congr' fun other => exact_comparison_iff input metric slices accepted (a, b) (other, b)

end Original

theorem rejects_missing (input : EmpiricalPairedComparison.Input expected r d k
    trainBatches testBatches) (metric : ClassificationMetric) (i : ObservationIndex r d k)
    (missing : (input.entries i).payload = none) : importSlices input metric = none := by
  rw [importSlices, input.rejects_missing i missing]
  rfl

end AdamW.EmpiricalRoundedSlices
