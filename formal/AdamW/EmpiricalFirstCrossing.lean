import AdamW.EmpiricalPairedComparison

/-! Finite attainment queries over complete original paired captures. Targets
are exact rational percentages compared with decoded rounded metric values.
Configuration selection retains every tie; a crossing uses that configuration's
whole eligible curve. Epoch-budget ratios are computed only after both curves
attain and the candidate budget is positive. These are supplied-data queries,
not native threshold instructions or assertions about historical speedups. -/

namespace AdamW.EmpiricalFirstCrossing

open ExperimentComparisons ExperimentDesign MatchedLoss EmpiricalPairedSelection
open EmpiricalPairedComparison (Input)

variable {n classes r d k trainBatches testBatches : Nat}
  {expected : EvaluationSet n classes}
  {design : Design .epochs k} {grid : ParameterGrid r d}
  {sizes : ObservationIndex r d k → Fin trainBatches → Nat}

def measurement (selected : Selected expected design grid sizes)
    (cell : Fin r × Fin d) (metric : ClassificationMetric) (i : Fin k) :
    MetricArithmetic.Result :=
  (selected.pairs (cell.1, cell.2, i)).test.metric metric

def crossings (selected : Selected expected design grid sizes)
    (cell : Fin r × Fin d) (metric : ClassificationMetric) (target : Rat) :
    Finset (Fin k) :=
  design.plan.eligible.filter fun i => (measurement selected cell metric i).value ≤ target

@[simp] theorem mem_crossings_iff (selected : Selected expected design grid sizes)
    (cell : Fin r × Fin d) (metric : ClassificationMetric) (target : Rat) (i : Fin k) :
    i ∈ crossings selected cell metric target ↔
      i ∈ design.plan.eligible ∧ (measurement selected cell metric i).value ≤ target :=
  Finset.mem_filter

def first (selected : Selected expected design grid sizes)
    (cell : Fin r × Fin d) (metric : ClassificationMetric) (target : Rat) :
    Option (Fin k) := firstIndex (crossings selected cell metric target)

theorem first_eq_some_iff (selected : Selected expected design grid sizes)
    (cell : Fin r × Fin d) (metric : ClassificationMetric) (target : Rat) (i : Fin k) :
    first selected cell metric target = some i ↔
      i ∈ design.plan.eligible ∧ (measurement selected cell metric i).value ≤ target ∧
        ∀ j ∈ design.plan.eligible, (measurement selected cell metric j).value ≤ target → i ≤ j := by
  simp [first, firstIndex_eq_some_iff, and_assoc]

theorem first_eq_none_iff (selected : Selected expected design grid sizes)
    (cell : Fin r × Fin d) (metric : ClassificationMetric) (target : Rat) :
    first selected cell metric target = none ↔
      ∀ i ∈ design.plan.eligible, target < (measurement selected cell metric i).value := by
  simp [first, crossings, Finset.filter_eq_empty_iff, not_le]

theorem first_budget_minimal (selected : Selected expected design grid sizes)
    (cell : Fin r × Fin d) (metric : ClassificationMetric) (target : Rat)
    {i j : Fin k} (found : first selected cell metric target = some i)
    (eligible : j ∈ design.plan.eligible)
    (attained : (measurement selected cell metric j).value ≤ target) :
    design.plan.budget i ≤ design.plan.budget j :=
  design.plan.budget_monotone
    (((first_eq_some_iff _ _ _ _ _).mp found).2.2 j eligible attained)

/-- Equal-budget attaining checkpoints are retained even when their indices
differ. Strictly increasing epoch budgets are a later importer consequence. -/
def firstBudgetTies (selected : Selected expected design grid sizes)
    (cell : Fin r × Fin d) (metric : ClassificationMetric) (target : Rat) : Finset (Fin k) :=
  match first selected cell metric target with
  | none => ∅
  | some i => (crossings selected cell metric target).filter fun j =>
      design.plan.budget j = design.plan.budget i

theorem mem_firstBudgetTies_iff (selected : Selected expected design grid sizes)
    (cell : Fin r × Fin d) (metric : ClassificationMetric) (target : Rat) (j : Fin k) :
    j ∈ firstBudgetTies selected cell metric target ↔
      j ∈ design.plan.eligible ∧ (measurement selected cell metric j).value ≤ target ∧
        ∀ m ∈ design.plan.eligible, (measurement selected cell metric m).value ≤ target →
          design.plan.budget j ≤ design.plan.budget m := by
  cases found : first selected cell metric target with
  | none =>
      have absent := (first_eq_none_iff _ _ _ _).mp found
      simp only [firstBudgetTies, found, Finset.notMem_empty, false_iff]
      rintro ⟨eligible, attained, _⟩
      exact (not_lt_of_ge attained) (absent j eligible)
  | some i =>
      have hit := (first_eq_some_iff _ _ _ _ _).mp found
      simp only [firstBudgetTies, found, Finset.mem_filter, mem_crossings_iff]
      constructor
      · rintro ⟨⟨eligible, attained⟩, same⟩
        refine ⟨eligible, attained, fun m hm ht => ?_⟩
        rw [same]
        exact first_budget_minimal _ _ _ _ found hm ht
      · rintro ⟨eligible, attained, minimal⟩
        exact ⟨⟨eligible, attained⟩, le_antisymm (minimal i hit.1 hit.2.1)
          (first_budget_minimal _ _ _ _ found eligible attained)⟩

structure Crossing (k : Nat) where
  index : Fin k
  budget : Rat
  metric : MetricArithmetic.Result
  deriving DecidableEq, Repr

/-- Query parameters are retained in the type. Original-input coherence follows
from a successful `query`, not from constructing this low-level value alone. -/
structure Table (input : Input expected r d k trainBatches testBatches)
    (configurationMetric reportMetric : ClassificationMetric) (target : Rat) where
  selected : Selected expected input.design input.grid input.sizes

namespace Table

variable {input : Input expected r d k trainBatches testBatches}
  {configurationMetric reportMetric : ClassificationMetric} {target : Rat}

def configurations (table : Table input configurationMetric reportMetric target) :
    Finset (Fin r × Fin d) := table.selected.configurations configurationMetric

def lookup (table : Table input configurationMetric reportMetric target)
    (cell : Fin r × Fin d) : Option (Crossing k) :=
  if cell ∈ table.configurations then
    (first table.selected cell reportMetric target).map fun i =>
      ⟨i, input.design.plan.budget i, measurement table.selected cell reportMetric i⟩
  else none

theorem lookup_sound (table : Table input configurationMetric reportMetric target)
    (cell : Fin r × Fin d) (result : Crossing k)
    (accepted : table.lookup cell = some result) :
    cell ∈ table.configurations ∧
      first table.selected cell reportMetric target = some result.index ∧
      result.budget = input.design.plan.budget result.index ∧
      result.metric = measurement table.selected cell reportMetric result.index := by
  unfold lookup at accepted
  split_ifs at accepted with chosen
  cases found : first table.selected cell reportMetric target with
  | none => simp [found] at accepted
  | some i =>
      simp only [found, Option.map_some, Option.some.injEq] at accepted
      cases accepted
      exact ⟨chosen, rfl, rfl, rfl⟩

theorem lookup_none_iff (table : Table input configurationMetric reportMetric target)
    (cell : Fin r × Fin d) :
    table.lookup cell = none ↔ cell ∉ table.configurations ∨
      ∀ i ∈ input.design.plan.eligible,
        target < (measurement table.selected cell reportMetric i).value := by
  by_cases chosen : cell ∈ table.configurations
  · simp [lookup, chosen, first_eq_none_iff]
  · simp [lookup, chosen]

theorem lookup_budget_minimal (table : Table input configurationMetric reportMetric target)
    (cell : Fin r × Fin d) (result : Crossing k)
    (accepted : table.lookup cell = some result) (j : Fin k)
    (eligible : j ∈ input.design.plan.eligible)
    (attained : (measurement table.selected cell reportMetric j).value ≤ target) :
    result.budget ≤ input.design.plan.budget j := by
  obtain ⟨_, found, budget, _⟩ := lookup_sound table cell result accepted
  rw [budget]
  exact first_budget_minimal _ _ _ _ found eligible attained

end Table

def query (input : Input expected r d k trainBatches testBatches)
    (configurationMetric reportMetric : ClassificationMetric) (target : Rat) :
    Option (Table input configurationMetric reportMetric target) :=
  input.select.map fun selected => ⟨selected⟩

theorem query_sound (input : Input expected r d k trainBatches testBatches)
    (configurationMetric reportMetric : ClassificationMetric) (target : Rat)
    (table : Table input configurationMetric reportMetric target)
    (accepted : query input configurationMetric reportMetric target = some table) :
    input.select = some table.selected := by
  unfold query at accepted
  cases selected : input.select with
  | none => simp [selected] at accepted
  | some value =>
      simp only [selected, Option.map_some, Option.some.injEq] at accepted
      cases accepted
      rfl

theorem query_rejects_missing (input : Input expected r d k trainBatches testBatches)
    (configurationMetric reportMetric : ClassificationMetric) (target : Rat)
    (i : ObservationIndex r d k) (missing : (input.entries i).payload = none) :
    query input configurationMetric reportMetric target = none := by
  simp [query, input.rejects_missing i missing]

/-- The numerical threshold, earliest eligible index, exact count reference and
original final word all follow from the complete input query and this lookup. -/
theorem query_original_first (input : Input expected r d k trainBatches testBatches)
    (configurationMetric reportMetric : ClassificationMetric) (target : Rat)
    (table : Table input configurationMetric reportMetric target)
    (accepted : query input configurationMetric reportMetric target = some table)
    (cell : Fin r × Fin d) (result : Crossing k)
    (found : table.lookup cell = some result) :
    cell ∈ table.configurations ∧ result.index ∈ input.design.plan.eligible ∧
      result.metric.value ≤ target ∧
      (∀ j ∈ input.design.plan.eligible,
        (measurement table.selected cell reportMetric j).value ≤ target → result.index ≤ j) ∧
      result.budget = ((input.startEpoch + result.index.val : Nat) : Rat) ∧
      ∃ raw, (input.entries (cell.1, cell.2, result.index)).status = .complete ∧
        (input.entries (cell.1, cell.2, result.index)).payload = some raw ∧
        result.metric.originalWord = raw.test.final reportMetric ∧
        BinaryFloat.toRat (raw.test.final reportMetric) = some result.metric.value ∧
        result.metric.exact = 100 * (checkedCounts expected
          (table.selected.experiment.observations (cell.1, cell.2, result.index)).predictions).rate
            reportMetric ∧
        result.metric.discrepancy = result.metric.value - result.metric.exact := by
  have imported := query_sound _ _ _ _ _ accepted
  obtain ⟨chosen, firstFound, budget, metric⟩ := table.lookup_sound cell result found
  have hit := (first_eq_some_iff _ _ _ _ _).mp firstFound
  have experiment := (importSelected_sound _ _ _ _ _ _ _ _ _ imported).1
  have epochBudget :=
    (EmpiricalLossExperiment.importExperiment_entries _ _ _ _ _ _ _ _ _ experiment).1 result.index
  obtain ⟨status, raw, payload, word, value, exactRate, discrepancy⟩ :=
    original_test_metric _ _ _ _ _ _ _ _ _ imported (cell.1, cell.2, result.index) reportMetric
  refine ⟨chosen, hit.1, ?_, hit.2.2, budget.trans epochBudget,
    raw, status, payload, ?_, ?_, ?_, ?_⟩
  · simpa only [metric] using hit.2.1
  · simpa only [metric, measurement] using word
  · simpa only [metric, measurement] using value
  · simpa only [metric, measurement] using exactRate
  · simpa only [metric, measurement] using discrepancy

/-- Every original reading has an exact-reference threshold equivalence,
including entries outside the selected configuration and eligible subsets. -/
theorem query_threshold_iff (input : Input expected r d k trainBatches testBatches)
    (configurationMetric reportMetric : ClassificationMetric) (target : Rat)
    (table : Table input configurationMetric reportMetric target)
    (accepted : query input configurationMetric reportMetric target = some table)
    (cell : Fin r × Fin d) (i : Fin k) :
    (measurement table.selected cell reportMetric i).value ≤ target ↔
      (measurement table.selected cell reportMetric i).exact ≤
        target - (measurement table.selected cell reportMetric i).discrepancy := by
  have imported := query_sound _ _ _ _ _ accepted
  obtain ⟨_, raw, _, _, _, _, discrepancy⟩ :=
    original_test_metric _ _ _ _ _ _ _ _ _ imported (cell.1, cell.2, i) reportMetric
  change (measurement table.selected cell reportMetric i).discrepancy =
    (measurement table.selected cell reportMetric i).value -
      (measurement table.selected cell reportMetric i).exact at discrepancy
  rw [discrepancy]
  constructor <;> intro h <;> linarith

/-- The exact-reference threshold is shifted by the measured signed rounding
discrepancy. No bound on that discrepancy is added as a premise. -/
theorem query_exact_bound (input : Input expected r d k trainBatches testBatches)
    (configurationMetric reportMetric : ClassificationMetric) (target : Rat)
    (table : Table input configurationMetric reportMetric target)
    (accepted : query input configurationMetric reportMetric target = some table)
    (cell : Fin r × Fin d) (result : Crossing k)
    (found : table.lookup cell = some result) :
    result.metric.exact ≤ target - result.metric.discrepancy := by
  obtain ⟨_, _, attained, _, _, raw, _, _, _, _, _, discrepancy⟩ :=
    query_original_first _ _ _ _ _ accepted _ _ found
  linarith

structure Speedup (baselineCheckpoints candidateCheckpoints : Nat) where
  baseline : Crossing baselineCheckpoints
  candidate : Crossing candidateCheckpoints
  deriving DecidableEq, Repr

/-- This is an epoch-budget ratio of attained checkpoints, not wall-clock
speed or a statement about the time spent searching the grids. -/
def Speedup.factor {kB kC : Nat} (result : Speedup kB kC) : Rat :=
  result.baseline.budget / result.candidate.budget

section Comparison

variable {rB dB kB trainB testB rC dC kC trainC testC : Nat}
  {baseline : Input expected rB dB kB trainB testB}
  {candidate : Input expected rC dC kC trainC testC}
  {baselineMetric candidateMetric reportMetric : ClassificationMetric} {target : Rat}

/-- Every pair of tied selected configurations can be queried. Failure to
attain on either side or a zero candidate budget produces no ratio. -/
def compareTables (b : Table baseline baselineMetric reportMetric target)
    (c : Table candidate candidateMetric reportMetric target)
    (baselineCell : Fin rB × Fin dB) (candidateCell : Fin rC × Fin dC) :
    Option (Speedup kB kC) := do
  let br ← b.lookup baselineCell
  let cr ← c.lookup candidateCell
  if 0 < cr.budget then some ⟨br, cr⟩ else none

theorem compareTables_sound (b : Table baseline baselineMetric reportMetric target)
    (c : Table candidate candidateMetric reportMetric target)
    (baselineCell : Fin rB × Fin dB) (candidateCell : Fin rC × Fin dC)
    (result : Speedup kB kC)
    (accepted : compareTables b c baselineCell candidateCell = some result) :
    b.lookup baselineCell = some result.baseline ∧
      c.lookup candidateCell = some result.candidate ∧ 0 < result.candidate.budget := by
  unfold compareTables at accepted
  cases hb : b.lookup baselineCell with
  | none => simp [hb] at accepted
  | some br =>
      simp only [hb, Option.bind_some] at accepted
      cases hc : c.lookup candidateCell with
      | none => simp [hc] at accepted
      | some cr =>
          simp only [hc, Option.bind_some] at accepted
          change (if 0 < cr.budget then some (Speedup.mk br cr) else none) =
            some result at accepted
          split_ifs at accepted with positive
          cases Option.some.inj accepted
          exact ⟨rfl, rfl, positive⟩

def compareInputs (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric reportMetric : ClassificationMetric) (target : Rat)
    (baselineCell : Fin rB × Fin dB) (candidateCell : Fin rC × Fin dC) :
    Option (Speedup kB kC) := do
  let b ← query baseline baselineMetric reportMetric target
  let c ← query candidate candidateMetric reportMetric target
  compareTables b c baselineCell candidateCell

/-- A successful ratio entails both complete original imports and actual
attainment lookups on their selected configuration sets. -/
theorem compareInputs_sound (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric reportMetric : ClassificationMetric) (target : Rat)
    (baselineCell : Fin rB × Fin dB) (candidateCell : Fin rC × Fin dC)
    (result : Speedup kB kC)
    (accepted : compareInputs baseline candidate baselineMetric candidateMetric reportMetric target
      baselineCell candidateCell = some result) :
    ∃ b : Table baseline baselineMetric reportMetric target,
    ∃ c : Table candidate candidateMetric reportMetric target,
      query baseline baselineMetric reportMetric target = some b ∧
      query candidate candidateMetric reportMetric target = some c ∧
      b.lookup baselineCell = some result.baseline ∧
      c.lookup candidateCell = some result.candidate ∧ 0 < result.candidate.budget := by
  unfold compareInputs at accepted
  cases hb : query baseline baselineMetric reportMetric target with
  | none => simp [hb] at accepted
  | some b =>
      simp only [hb, Option.bind_some] at accepted
      cases hc : query candidate candidateMetric reportMetric target with
      | none => simp [hc] at accepted
      | some c =>
          simp only [hc, Option.bind_some] at accepted
          exact ⟨b, c, rfl, rfl, compareTables_sound _ _ _ _ _ accepted⟩

/-- The comparison factor is an exact rational endpoint. An asserted factor
threshold is equivalent to this checked budget inequality, without a
qualitative speedup premise. -/
theorem compareInputs_factor_iff (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric reportMetric : ClassificationMetric) (target : Rat)
    (baselineCell : Fin rB × Fin dB) (candidateCell : Fin rC × Fin dC)
    (result : Speedup kB kC)
    (accepted : compareInputs baseline candidate baselineMetric candidateMetric reportMetric target
      baselineCell candidateCell = some result) (factor : Rat) :
    factor ≤ result.factor ↔ factor * result.candidate.budget ≤ result.baseline.budget := by
  obtain ⟨b, c, _, _, _, _, positive⟩ := compareInputs_sound _ _ _ _ _ _ _ _ _ accepted
  exact le_div_iff₀ positive

theorem compareInputs_epoch_ratio (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric reportMetric : ClassificationMetric) (target : Rat)
    (baselineCell : Fin rB × Fin dB) (candidateCell : Fin rC × Fin dC)
    (result : Speedup kB kC)
    (accepted : compareInputs baseline candidate baselineMetric candidateMetric reportMetric target
      baselineCell candidateCell = some result) :
    result.factor = ((baseline.startEpoch + result.baseline.index.val : Nat) : Rat) /
      ((candidate.startEpoch + result.candidate.index.val : Nat) : Rat) ∧
      0 < candidate.startEpoch + result.candidate.index.val ∧ 0 ≤ result.factor := by
  obtain ⟨b, c, hb, hc, lb, lc, positive⟩ := compareInputs_sound _ _ _ _ _ _ _ _ _ accepted
  have bb := (query_original_first _ _ _ _ _ hb _ _ lb).2.2.2.2.1
  have cb := (query_original_first _ _ _ _ _ hc _ _ lc).2.2.2.2.1
  have candidatePositive : 0 < candidate.startEpoch + result.candidate.index.val := by
    rw [cb] at positive
    exact_mod_cast positive
  refine ⟨by simp only [Speedup.factor, bb, cb], candidatePositive, ?_⟩
  simp only [Speedup.factor, bb, cb]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem compareInputs_rejects_left (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric reportMetric : ClassificationMetric) (target : Rat)
    (baselineCell : Fin rB × Fin dB) (candidateCell : Fin rC × Fin dC)
    (i : ObservationIndex rB dB kB) (missing : (baseline.entries i).payload = none) :
    compareInputs baseline candidate baselineMetric candidateMetric reportMetric target
      baselineCell candidateCell = none := by
  simp [compareInputs, query_rejects_missing _ _ _ _ i missing]

theorem compareInputs_rejects_right (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric reportMetric : ClassificationMetric) (target : Rat)
    (baselineCell : Fin rB × Fin dB) (candidateCell : Fin rC × Fin dC)
    (i : ObservationIndex rC dC kC) (missing : (candidate.entries i).payload = none) :
    compareInputs baseline candidate baselineMetric candidateMetric reportMetric target
      baselineCell candidateCell = none := by
  simp [compareInputs, query_rejects_missing _ _ _ _ i missing]

end Comparison

end AdamW.EmpiricalFirstCrossing
