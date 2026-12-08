import AdamW.EmpiricalPairedComparison

/-! Finite rank intervals on original rounded selected reports. Strictly lower
and no-greater counts expose every boundary tie without assigning a historical
tie order or threshold. Import derives the reports from complete original data. -/

namespace AdamW.EmpiricalConfigurationRanks

open ExperimentComparisons ExperimentDesign MatchedLoss

abbrev Cell (r d : Nat) := Fin r × Fin d

variable {r d : Nat}

def strictlySmaller (scores : Cell r d → Rat) (cell : Cell r d) : Finset (Cell r d) :=
  Finset.univ.filter fun other => scores other < scores cell

def noGreater (scores : Cell r d → Rat) (cell : Cell r d) : Finset (Cell r d) :=
  Finset.univ.filter fun other => scores other ≤ scores cell

def tied (scores : Cell r d → Rat) (cell : Cell r d) : Finset (Cell r d) :=
  Finset.univ.filter fun other => scores other = scores cell

def lowerCount (scores : Cell r d → Rat) (cell : Cell r d) : Nat :=
  (strictlySmaller scores cell).card

def upperCount (scores : Cell r d → Rat) (cell : Cell r d) : Nat :=
  (noGreater scores cell).card

def tieCount (scores : Cell r d → Rat) (cell : Cell r d) : Nat := (tied scores cell).card

/-- The full tied rank interval uses one-based ranks. -/
def positions (scores : Cell r d → Rat) (cell : Cell r d) : Finset Nat :=
  (Finset.range (upperCount scores cell + 1)).filter fun q => lowerCount scores cell + 1 ≤ q

def possible (scores : Cell r d → Rat) (k : Nat) : Finset (Cell r d) :=
  Finset.univ.filter fun cell => lowerCount scores cell < k

def guaranteed (scores : Cell r d → Rat) (k : Nat) : Finset (Cell r d) :=
  Finset.univ.filter fun cell => upperCount scores cell ≤ k

@[simp] theorem mem_possible (scores : Cell r d → Rat) (k : Nat) (cell : Cell r d) :
    cell ∈ possible scores k ↔ lowerCount scores cell < k := by simp [possible]

@[simp] theorem mem_guaranteed (scores : Cell r d → Rat) (k : Nat) (cell : Cell r d) :
    cell ∈ guaranteed scores k ↔ upperCount scores cell ≤ k := by simp [guaranteed]

theorem count_split (scores : Cell r d → Rat) (cell : Cell r d) :
    upperCount scores cell = lowerCount scores cell + tieCount scores cell := by
  have split : noGreater scores cell = strictlySmaller scores cell ∪ tied scores cell := by
    ext other
    simp only [noGreater, strictlySmaller, tied, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union]
    constructor
    · exact lt_or_eq_of_le
    · rintro (less | same)
      · exact le_of_lt less
      · exact le_of_eq same
  have apart : Disjoint (strictlySmaller scores cell) (tied scores cell) := by
    apply Finset.disjoint_left.mpr
    intro other less same
    exact (ne_of_lt (Finset.mem_filter.mp less).2) (Finset.mem_filter.mp same).2
  unfold upperCount lowerCount tieCount
  rw [split, Finset.card_union_of_disjoint apart]

theorem tieCount_pos (scores : Cell r d → Rat) (cell : Cell r d) :
    0 < tieCount scores cell := by
  apply Finset.card_pos.mpr
  exact ⟨cell, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

theorem lower_lt_upper (scores : Cell r d → Rat) (cell : Cell r d) :
    lowerCount scores cell < upperCount scores cell := by
  have split := count_split scores cell
  have positive := tieCount_pos scores cell
  omega

theorem upper_le_total (scores : Cell r d → Rat) (cell : Cell r d) :
    upperCount scores cell ≤ r * d := by
  have subset : noGreater scores cell ⊆ Finset.univ := Finset.filter_subset _ _
  have bound := Finset.card_le_card subset
  simpa only [upperCount, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using bound

theorem rank_span (scores : Cell r d → Rat) (cell : Cell r d) :
    upperCount scores cell - lowerCount scores cell = tieCount scores cell := by
  have split := count_split scores cell
  omega

theorem mem_positions (scores : Cell r d → Rat) (cell : Cell r d) (q : Nat) :
    q ∈ positions scores cell ↔ lowerCount scores cell + 1 ≤ q ∧ q ≤ upperCount scores cell := by
  simp only [positions, Finset.mem_filter, Finset.mem_range]
  omega

theorem positions_nonempty (scores : Cell r d → Rat) (cell : Cell r d) :
    (positions scores cell).Nonempty := by
  refine ⟨upperCount scores cell, (mem_positions _ _ _).mpr ⟨?_, le_rfl⟩⟩
  have lower := lower_lt_upper scores cell
  omega

/-- At least one rank in the tied interval is within the first k. -/
theorem possible_iff_position (scores : Cell r d → Rat) (cell : Cell r d) (k : Nat) :
    cell ∈ possible scores k ↔ ∃ q ∈ positions scores cell, q ≤ k := by
  rw [mem_possible]
  constructor
  · intro lower
    refine ⟨lowerCount scores cell + 1, (mem_positions _ _ _).mpr ⟨le_rfl, ?_⟩, ?_⟩
    · have bound := lower_lt_upper scores cell
      omega
    · omega
  · rintro ⟨q, member, bound⟩
    have interval := (mem_positions _ _ _).mp member
    omega

/-- Every rank in the tied interval is within the first k. -/
theorem guaranteed_iff_positions (scores : Cell r d → Rat) (cell : Cell r d) (k : Nat) :
    cell ∈ guaranteed scores k ↔ ∀ q ∈ positions scores cell, q ≤ k := by
  rw [mem_guaranteed]
  constructor
  · intro bound q member
    exact le_trans ((mem_positions _ _ _).mp member).2 bound
  · intro all
    apply all (upperCount scores cell)
    apply (mem_positions _ _ _).mpr
    have lower := lower_lt_upper scores cell
    exact ⟨by omega, le_rfl⟩

theorem counts_eq_of_tie (scores : Cell r d → Rat) (a b : Cell r d)
    (same : scores a = scores b) :
    lowerCount scores a = lowerCount scores b ∧ upperCount scores a = upperCount scores b := by
  simp only [lowerCount, upperCount, strictlySmaller, noGreater, same, and_self]

theorem tie_membership (scores : Cell r d → Rat) (a b : Cell r d)
    (same : scores a = scores b) (k : Nat) :
    (a ∈ possible scores k ↔ b ∈ possible scores k) ∧
      (a ∈ guaranteed scores k ↔ b ∈ guaranteed scores k) := by
  obtain ⟨lower, upper⟩ := counts_eq_of_tie scores a b same
  simp only [mem_possible, mem_guaranteed, lower, upper, iff_self, and_self]

theorem guaranteed_subset_possible (scores : Cell r d → Rat) (k : Nat) :
    guaranteed scores k ⊆ possible scores k := by
  intro cell member
  have upper := (mem_guaranteed _ _ _).mp member
  apply (mem_possible _ _ _).mpr
  exact lt_of_lt_of_le (lower_lt_upper scores cell) upper

theorem possible_one_iff_minimizer (scores : Cell r d → Rat) (cell : Cell r d) :
    cell ∈ possible scores 1 ↔ IsMinimizer Finset.univ scores cell := by
  rw [mem_possible]
  constructor
  · intro rank
    refine ⟨Finset.mem_univ _, fun other _member => ?_⟩
    apply le_of_not_gt
    intro less
    have positive : 0 < lowerCount scores cell := Finset.card_pos.mpr
      ⟨other, Finset.mem_filter.mpr ⟨Finset.mem_univ _, less⟩⟩
    omega
  · intro minimum
    by_contra notRank
    have positive : 0 < (strictlySmaller scores cell).card := by
      change 0 < lowerCount scores cell
      omega
    obtain ⟨other, member⟩ := Finset.card_pos.mp positive
    exact (not_lt_of_ge (minimum.2 other (Finset.mem_univ _))) (Finset.mem_filter.mp member).2

theorem possible_one (scores : Cell r d → Rat) :
    possible scores 1 = minimizers Finset.univ scores := by
  ext cell
  rw [possible_one_iff_minimizer, mem_minimizers_iff]

theorem guaranteed_one_unique_rank (scores : Cell r d → Rat) (cell : Cell r d)
    (member : cell ∈ guaranteed scores 1) :
    IsMinimizer Finset.univ scores cell ∧ tieCount scores cell = 1 := by
  have bound := (mem_guaranteed _ _ _).mp member
  have split := count_split scores cell
  have positive := tieCount_pos scores cell
  refine ⟨(possible_one_iff_minimizer _ _).mp
    (guaranteed_subset_possible scores 1 member), ?_⟩
  omega

theorem zero_k (scores : Cell r d → Rat) :
    possible scores 0 = ∅ ∧ guaranteed scores 0 = ∅ := by
  constructor
  · simp [possible]
  · ext cell
    constructor
    · intro member
      have upper := (mem_guaranteed _ _ _).mp member
      have lower := lower_lt_upper scores cell
      omega
    · intro member
      simp at member

theorem oversized_k (scores : Cell r d → Rat) (k : Nat) (large : r * d ≤ k) :
    possible scores k = Finset.univ ∧ guaranteed scores k = Finset.univ := by
  constructor
  · ext cell
    simp only [Finset.mem_univ, iff_true]
    apply (mem_possible _ _ _).mpr
    exact lt_of_lt_of_le (lower_lt_upper scores cell) (le_trans (upper_le_total scores cell) large)
  · ext cell
    simp only [Finset.mem_univ, iff_true]
    exact (mem_guaranteed _ _ _).mpr (le_trans (upper_le_total scores cell) large)

theorem empty_domain (scores : Cell r d → Rat) (k : Nat) (empty : r * d = 0) :
    possible scores k = ∅ ∧ guaranteed scores k = ∅ := by
  have card : (Finset.univ : Finset (Cell r d)).card = 0 := by
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using empty
  have univEmpty := Finset.card_eq_zero.mp card
  simp only [possible, guaranteed, univEmpty, Finset.filter_empty, and_self]

variable {n classes epochs trainBatches testBatches : Nat}
  {expected : EvaluationSet n classes}

/-- Retains the complete accepted paired selection; every rank is computed
from its original rounded selected report. -/
structure Ranked (input : EmpiricalPairedComparison.Input expected r d epochs
    trainBatches testBatches) (metric : ClassificationMetric) where
  selected : EmpiricalPairedSelection.Selected expected input.design input.grid input.sizes

def importRanks (input : EmpiricalPairedComparison.Input expected r d epochs
    trainBatches testBatches) (metric : ClassificationMetric) : Option (Ranked input metric) :=
  input.select.map fun selected => ⟨selected⟩

theorem importRanks_sound (input : EmpiricalPairedComparison.Input expected r d epochs
    trainBatches testBatches) (metric : ClassificationMetric) (ranked : Ranked input metric)
    (accepted : importRanks input metric = some ranked) :
    input.select = some ranked.selected := by
  unfold importRanks at accepted
  cases result : input.select with
  | none => simp [result] at accepted
  | some selected =>
      simp only [result, Option.map_some, Option.some.injEq] at accepted
      cases accepted
      rfl

namespace Ranked

variable {input : EmpiricalPairedComparison.Input expected r d epochs trainBatches testBatches}
  {metric : ClassificationMetric}

def scores (ranked : Ranked input metric) (cell : Cell r d) : Rat :=
  (ranked.selected.report metric cell).value

def lower (ranked : Ranked input metric) (cell : Cell r d) : Nat :=
  lowerCount ranked.scores cell

def upper (ranked : Ranked input metric) (cell : Cell r d) : Nat :=
  upperCount ranked.scores cell

def firstKPossible (ranked : Ranked input metric) (k : Nat) : Finset (Cell r d) :=
  possible ranked.scores k

def firstKGuaranteed (ranked : Ranked input metric) (k : Nat) : Finset (Cell r d) :=
  guaranteed ranked.scores k

theorem first_one (ranked : Ranked input metric) :
    ranked.firstKPossible 1 = ranked.selected.configurations metric :=
  possible_one ranked.scores

end Ranked

section Original

variable (input : EmpiricalPairedComparison.Input expected r d epochs trainBatches testBatches)
  (metric : ClassificationMetric) (ranked : Ranked input metric)
  (accepted : importRanks input metric = some ranked)

include accepted

theorem original_selected_report (cell : Cell r d) :
    (input.entries (cell.1, cell.2, ranked.selected.endpoint cell)).status = .complete ∧
      ∃ raw, (input.entries (cell.1, cell.2, ranked.selected.endpoint cell)).payload = some raw ∧
        (ranked.selected.report metric cell).originalWord = raw.test.final metric ∧
        BinaryFloat.toRat (raw.test.final metric) = some (ranked.scores cell) ∧
        (ranked.selected.report metric cell).exact =
          100 * (checkedCounts expected
            (ranked.selected.experiment.observations
              (cell.1, cell.2, ranked.selected.endpoint cell)).predictions).rate metric ∧
        (ranked.selected.report metric cell).discrepancy =
          ranked.scores cell - (ranked.selected.report metric cell).exact :=
  EmpiricalPairedSelection.original_test_metric _ _ _ _ _ _ _ _ _
    (importRanks_sound input metric ranked accepted) _ metric

theorem original_complete (i : ObservationIndex r d epochs) :
    (input.entries i).status = .complete :=
  (EmpiricalPairedSelection.original_pair _ _ _ _ _ _ _ _ _
    (importRanks_sound input metric ranked accepted) i).1

end Original

theorem rejects_missing (input : EmpiricalPairedComparison.Input expected r d epochs
    trainBatches testBatches) (metric : ClassificationMetric) (i : ObservationIndex r d epochs)
    (missing : (input.entries i).payload = none) : importRanks input metric = none := by
  rw [importRanks, EmpiricalPairedComparison.Input.rejects_missing input i missing]
  rfl

end AdamW.EmpiricalConfigurationRanks
