import AdamW.MatchedLoss
import AdamW.ExperimentSelection

/-! Matched-loss comparisons restricted to configurations selected on the same
paired experiment. Every eligible checkpoint of every tied selected
configuration remains available for loss matching. No empirical advantage or
native loss-arithmetic agreement is assumed or inferred by this constructor. -/

namespace AdamW.MatchedLoss

open ExperimentComparisons ExperimentDesign ExperimentSelection

variable {n classes k r d : Nat} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {grid : ParameterGrid r d}
  {batchSizes : ObservationIndex r d k → List Nat}

def selectedSide (e : LossExperiment s design grid batchSizes)
    (h : design.plan.eligible.Nonempty) (configurationMetric : ClassificationMetric) :
    ComparisonSide s r d k where
  unit := unit
  design := design
  grid := grid
  batchSizes := batchSizes
  data := e
  configurations := (selectedGridSummary e.toExperiment h configurationMetric configurationMetric).cells

theorem selectedSide_configurations (e : LossExperiment s design grid batchSizes)
    (h : design.plan.eligible.Nonempty) (cm rm : ClassificationMetric) :
    (selectedSide e h cm).configurations = (selectedGridSummary e.toExperiment h cm rm).cells := rfl

theorem selectedSide_observations (e : LossExperiment s design grid batchSizes)
    (h : design.plan.eligible.Nonempty) (cm : ClassificationMetric) :
    (selectedSide e h cm).data.observations = e.observations := rfl

/-- Configuration selection uses the selected endpoint. Loss matching still
uses all declared eligible checkpoints inside each selected configuration. -/
theorem mem_selectedSide_iff (e : LossExperiment s design grid batchSizes)
    (h : design.plan.eligible.Nonempty) (cm : ClassificationMetric)
    (i : ObservationIndex r d k) :
    i ∈ eligibleIndices (selectedSide e h cm) ↔
      IsMinimizer Finset.univ (fun cell => (e.toExperiment.report h cm cell).rate)
        (i.1, i.2.1) ∧ i.2.2 ∈ design.plan.eligible := by
  rw [mem_eligibleIndices_iff]
  exact and_congr ((selectedGridSummary e.toExperiment h cm cm).mem_cells_iff _) Iff.rfl

theorem selectedSide_keeps_checkpoint (e : LossExperiment s design grid batchSizes)
    (h : design.plan.eligible.Nonempty) (cm rm : ClassificationMetric)
    (cell : Fin r × Fin d) (selected : cell ∈ (selectedGridSummary e.toExperiment h cm rm).cells)
    (i : Fin k) (eligible : i ∈ design.plan.eligible) :
    (cell.1, cell.2, i) ∈ eligibleIndices (selectedSide e h cm) := by
  rw [mem_eligibleIndices_iff]
  exact ⟨selected, eligible⟩

theorem selectedSide_nonempty_iff (e : LossExperiment s design grid batchSizes)
    (h : design.plan.eligible.Nonempty) (cm : ClassificationMetric) :
    (eligibleIndices (selectedSide e h cm)).Nonempty ↔
      (Finset.univ : Finset (Fin r × Fin d)).Nonempty := by
  let q := selectedGridSummary e.toExperiment h cm cm
  constructor
  · rintro ⟨i, hi⟩
    have hc : (i.1, i.2.1) ∈ q.cells := ((mem_eligibleIndices_iff _ _).mp hi).1
    exact q.cells_nonempty_iff.mp ⟨_, hc⟩
  · intro full
    obtain ⟨cell, selected⟩ := q.cells_nonempty_iff.mpr full
    obtain ⟨i, eligible⟩ := h
    exact ⟨(cell.1, cell.2, i), (mem_eligibleIndices_iff _ _).mpr ⟨selected, eligible⟩⟩

section Paired

variable {kB rB dB kC rC dC : Nat} {uB uC : BudgetUnit}
  {designB : Design uB kB} {designC : Design uC kC}
  {gridB : ParameterGrid rB dB} {gridC : ParameterGrid rC dC}
  {sizesB : ObservationIndex rB dB kB → List Nat}
  {sizesC : ObservationIndex rC dC kC → List Nat}

theorem selected_matchedPairs_iff
    (baseline : LossExperiment s designB gridB sizesB)
    (candidate : LossExperiment s designC gridC sizesC)
    (hB : designB.plan.eligible.Nonempty) (hC : designC.plan.eligible.Nonempty)
    (cmB cmC : ClassificationMetric) (tolerance : Rat)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    pair ∈ matchedPairs (selectedSide baseline hB cmB) (selectedSide candidate hC cmC) tolerance ↔
      (IsMinimizer Finset.univ (fun cell => (baseline.toExperiment.report hB cmB cell).rate)
        (pair.1.1, pair.1.2.1) ∧ pair.1.2.2 ∈ designB.plan.eligible) ∧
      (IsMinimizer Finset.univ (fun cell => (candidate.toExperiment.report hC cmC cell).rate)
        (pair.2.1, pair.2.2.1) ∧ pair.2.2.2 ∈ designC.plan.eligible) ∧
      |candidate.loss pair.2 - baseline.loss pair.1| ≤ tolerance := by
  rw [mem_matchedPairs_iff, mem_selectedSide_iff, mem_selectedSide_iff]
  rfl

end Paired

end AdamW.MatchedLoss
