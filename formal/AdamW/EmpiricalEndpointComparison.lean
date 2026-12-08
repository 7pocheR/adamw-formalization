import AdamW.EmpiricalPairedComparison

/-! Terminal numerical comparisons from two complete original paired inputs.
Rounded metrics determine endpoints and all tied configurations. Reports retain
both original metric words, exact count references and signed discrepancies.
Relative improvement is a fraction and requires a positive rounded baseline.
The optional budget guard checks every retained configuration pair. -/

namespace AdamW.EmpiricalEndpointComparison

open ExperimentComparisons ExperimentDesign MatchedLoss EmpiricalPairedSelection
open EmpiricalPairedComparison (Input)

variable {n classes rB dB kB trainB testB rC dC kC trainC testC : Nat}
  {expected : EvaluationSet n classes}

structure Report (kB kC : Nat) where
  baselineIndex : Fin kB
  candidateIndex : Fin kC
  baselineBudget : Rat
  candidateBudget : Rat
  baseline : MetricArithmetic.Result
  candidate : MetricArithmetic.Result
  deriving DecidableEq, Repr

namespace Report

def difference (report : Report kB kC) : Rat :=
  report.candidate.value - report.baseline.value

def exactDifference (report : Report kB kC) : Rat :=
  report.candidate.exact - report.baseline.exact

def roundingDifference (report : Report kB kC) : Rat :=
  report.candidate.discrepancy - report.baseline.discrepancy

/-- A fraction, so 15 percent relative improvement is the threshold 15/100. -/
def relative (report : Report kB kC) : Option Rat :=
  if 0 < report.baseline.value then
    some ((report.baseline.value - report.candidate.value) / report.baseline.value)
  else none

theorem relative_some_iff (report : Report kB kC) (q : Rat) :
    report.relative = some q ↔ 0 < report.baseline.value ∧
      q = (report.baseline.value - report.candidate.value) / report.baseline.value := by
  by_cases positive : 0 < report.baseline.value <;> simp [relative, positive, eq_comm]

theorem relative_none_iff (report : Report kB kC) :
    report.relative = none ↔ report.baseline.value ≤ 0 := by
  simp [relative]

/-- The factor threshold is a numerical inequality, with no qualitative premise. -/
theorem relative_threshold_iff (report : Report kB kC) (q threshold : Rat)
    (accepted : report.relative = some q) :
    threshold ≤ q ↔ report.candidate.value ≤ (1 - threshold) * report.baseline.value := by
  obtain ⟨positive, value⟩ := (relative_some_iff report q).mp accepted
  rw [value, le_div_iff₀ positive]
  constructor <;> intro h <;> nlinarith

theorem relative_positive_iff (report : Report kB kC) (q : Rat)
    (accepted : report.relative = some q) :
    0 < q ↔ report.difference < 0 := by
  obtain ⟨positive, value⟩ := (relative_some_iff report q).mp accepted
  rw [value, div_pos_iff]
  simp only [show ¬ report.baseline.value < 0 by linarith, positive,
    and_true, and_false, or_false, difference]
  constructor <;> intro h <;> linarith

end Report

/-- Low-level values gain original-input coherence from successful `query`. -/
structure Table (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric reportMetric : ClassificationMetric) where
  baseline : Selected expected baseline.design baseline.grid baseline.sizes
  candidate : Selected expected candidate.design candidate.grid candidate.sizes

variable {baseline : Input expected rB dB kB trainB testB}
  {candidate : Input expected rC dC kC trainC testC}
  {baselineMetric candidateMetric reportMetric : ClassificationMetric}

namespace Table

def pairs (table : Table baseline candidate baselineMetric candidateMetric reportMetric) :
    Finset ((Fin rB × Fin dB) × (Fin rC × Fin dC)) :=
  (table.baseline.configurations baselineMetric).product
    (table.candidate.configurations candidateMetric)

theorem mem_pairs_iff (table : Table baseline candidate baselineMetric candidateMetric reportMetric)
    (pair : (Fin rB × Fin dB) × (Fin rC × Fin dC)) :
    pair ∈ table.pairs ↔
      IsMinimizer Finset.univ (fun cell => (table.baseline.report baselineMetric cell).value) pair.1 ∧
      IsMinimizer Finset.univ (fun cell => (table.candidate.report candidateMetric cell).value) pair.2 := by
  simp only [pairs, Finset.product_eq_sprod, Finset.mem_product, Selected.configurations_iff]

def report (table : Table baseline candidate baselineMetric candidateMetric reportMetric)
    (pair : (Fin rB × Fin dB) × (Fin rC × Fin dC)) : Report kB kC where
  baselineIndex := table.baseline.endpoint pair.1
  candidateIndex := table.candidate.endpoint pair.2
  baselineBudget := baseline.design.plan.budget (table.baseline.endpoint pair.1)
  candidateBudget := candidate.design.plan.budget (table.candidate.endpoint pair.2)
  baseline := table.baseline.report reportMetric pair.1
  candidate := table.candidate.report reportMetric pair.2

def sameBudgets (table : Table baseline candidate baselineMetric candidateMetric reportMetric) : Bool :=
  decide (∀ pair ∈ table.pairs,
    (table.report pair).baselineBudget = (table.report pair).candidateBudget)

end Table

def query (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric reportMetric : ClassificationMetric) :
    Option (Table baseline candidate baselineMetric candidateMetric reportMetric) := do
  let b ← baseline.select
  let c ← candidate.select
  pure ⟨b, c⟩

theorem query_sound (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric reportMetric : ClassificationMetric)
    (table : Table baseline candidate baselineMetric candidateMetric reportMetric)
    (accepted : query baseline candidate baselineMetric candidateMetric reportMetric = some table) :
    baseline.select = some table.baseline ∧ candidate.select = some table.candidate := by
  unfold query at accepted
  cases hb : baseline.select with
  | none => simp [hb] at accepted
  | some b =>
      cases hc : candidate.select with
      | none => simp [hb, hc] at accepted
      | some c =>
          simp only [hb, hc, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at accepted
          cases accepted
          exact ⟨rfl, rfl⟩

/-- Both sides must import completely even if the retained pair set is empty. -/
theorem query_rejects_left (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric reportMetric : ClassificationMetric)
    (i : ObservationIndex rB dB kB) (missing : (baseline.entries i).payload = none) :
    query baseline candidate baselineMetric candidateMetric reportMetric = none := by
  simp [query, baseline.rejects_missing i missing]

theorem query_rejects_right (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric reportMetric : ClassificationMetric)
    (i : ObservationIndex rC dC kC) (missing : (candidate.entries i).payload = none) :
    query baseline candidate baselineMetric candidateMetric reportMetric = none := by
  simp [query, candidate.rejects_missing i missing]

section Original

variable {r d k trainBatches testBatches : Nat}

theorem endpoint_original (input : Input expected r d k trainBatches testBatches)
    (selected : Selected expected input.design input.grid input.sizes)
    (accepted : input.select = some selected) (metric : ClassificationMetric)
    (cell : Fin r × Fin d) :
    (input.entries (cell.1, cell.2, selected.endpoint cell)).status = .complete ∧
      ∃ raw, (input.entries (cell.1, cell.2, selected.endpoint cell)).payload = some raw ∧
        (selected.report metric cell).originalWord = raw.test.final metric ∧
        BinaryFloat.toRat (raw.test.final metric) = some (selected.report metric cell).value ∧
        (selected.report metric cell).exact = 100 * (checkedCounts expected
          (selected.experiment.observations (cell.1, cell.2, selected.endpoint cell)).predictions).rate metric ∧
        (selected.report metric cell).discrepancy =
          (selected.report metric cell).value - (selected.report metric cell).exact :=
  original_test_metric _ _ _ _ _ _ _ _ _ accepted (cell.1, cell.2, selected.endpoint cell) metric

theorem endpoint_discrepancy (input : Input expected r d k trainBatches testBatches)
    (selected : Selected expected input.design input.grid input.sizes)
    (accepted : input.select = some selected) (metric : ClassificationMetric)
    (cell : Fin r × Fin d) :
    (selected.report metric cell).discrepancy =
      (selected.report metric cell).value - (selected.report metric cell).exact := by
  obtain ⟨_, raw, _, _, _, _, discrepancy⟩ := endpoint_original input selected accepted metric cell
  exact discrepancy

end Original

theorem query_difference (table : Table baseline candidate baselineMetric candidateMetric reportMetric)
    (accepted : query baseline candidate baselineMetric candidateMetric reportMetric = some table)
    (pair : (Fin rB × Fin dB) × (Fin rC × Fin dC)) :
    (table.report pair).difference =
      (table.report pair).exactDifference + (table.report pair).roundingDifference := by
  obtain ⟨hb, hc⟩ := query_sound _ _ _ _ _ _ accepted
  have b := endpoint_discrepancy baseline table.baseline hb reportMetric pair.1
  have c := endpoint_discrepancy candidate table.candidate hc reportMetric pair.2
  dsimp only [Table.report, Report.difference, Report.exactDifference, Report.roundingDifference]
  linarith

/-- A negative rounded difference transfers to the exact count reference only
after subtracting the two computed discrepancies. -/
theorem query_exact_improvement_iff
    (table : Table baseline candidate baselineMetric candidateMetric reportMetric)
    (accepted : query baseline candidate baselineMetric candidateMetric reportMetric = some table)
    (pair : (Fin rB × Fin dB) × (Fin rC × Fin dC)) :
    (table.report pair).exactDifference < 0 ↔
      (table.report pair).difference < (table.report pair).roundingDifference := by
  rw [query_difference table accepted pair]
  constructor <;> intro h <;> linarith

def querySameBudget (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric reportMetric : ClassificationMetric) :
    Option (Table baseline candidate baselineMetric candidateMetric reportMetric) := do
  let table ← query baseline candidate baselineMetric candidateMetric reportMetric
  if table.sameBudgets then some table else none

theorem querySameBudget_sound
    (table : Table baseline candidate baselineMetric candidateMetric reportMetric)
    (accepted : querySameBudget baseline candidate baselineMetric candidateMetric reportMetric = some table) :
    query baseline candidate baselineMetric candidateMetric reportMetric = some table ∧
      ∀ pair ∈ table.pairs,
        (table.report pair).baselineBudget = (table.report pair).candidateBudget := by
  unfold querySameBudget at accepted
  cases hq : query baseline candidate baselineMetric candidateMetric reportMetric with
  | none => simp [hq] at accepted
  | some t =>
      simp only [hq, Bind.bind, Option.bind] at accepted
      split_ifs at accepted with same
      cases Option.some.inj accepted
      exact ⟨rfl, of_decide_eq_true same⟩

end AdamW.EmpiricalEndpointComparison
