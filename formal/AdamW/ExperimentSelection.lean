import AdamW.ExperimentEndpoints

/-!
Finite coordinate alternatives and configuration selection on checked, selected
prediction surfaces. Domains and metrics are explicit; supplied experiments do
not establish execution provenance or population conclusions.
-/

namespace AdamW.ExperimentSelection

open ExperimentComparisons ExperimentDesign ExperimentEndpoints

structure CoordinateQuery {n classes : ℕ} (s : EvaluationSet n classes)
    (k r d : ℕ) where
  origin : ExperimentContext s k r d
  metric : ClassificationMetric
  learningRates : Finset (Fin r)
  decays : Finset (Fin d)
  baseRate : Fin r
  baseDecay : Fin d

namespace CoordinateQuery

variable {n classes k r d : ℕ} {s : EvaluationSet n classes}

def rateAlternatives (q : CoordinateQuery s k r d) := q.learningRates.erase q.baseRate
def decayAlternatives (q : CoordinateQuery s k r d) := q.decays.erase q.baseDecay
def reports (q : CoordinateQuery s k r d) := q.origin.report q.metric
def error (q : CoordinateQuery s k r d) (a : Fin r) (b : Fin d) : ℚ :=
  q.origin.surface.rate q.metric a b
def rateChanges (q : CoordinateQuery s k r d) (a : Fin r) : ℚ :=
  q.error a q.baseDecay - q.error q.baseRate q.baseDecay
def decayChanges (q : CoordinateQuery s k r d) (b : Fin d) : ℚ :=
  q.error q.baseRate b - q.error q.baseRate q.baseDecay
def jointChanges (q : CoordinateQuery s k r d) (cell : Fin r × Fin d) : ℚ :=
  q.error cell.1 cell.2 - q.error q.baseRate q.baseDecay

def improvingJointPairs (q : CoordinateQuery s k r d) : Finset (Fin r × Fin d) :=
  (q.rateAlternatives ×ˢ q.decayAlternatives).filter fun cell =>
    q.error cell.1 cell.2 < q.error q.baseRate q.baseDecay

def check (q : CoordinateQuery s k r d) : Bool :=
  decide (q.baseRate ∈ q.learningRates ∧ q.baseDecay ∈ q.decays ∧
    (∀ a ∈ q.rateAlternatives, 0 < q.rateChanges a) ∧
    (∀ b ∈ q.decayAlternatives, 0 < q.decayChanges b) ∧
    q.improvingJointPairs.Nonempty)

theorem reports_endpoint (q : CoordinateQuery s k r d) (cell : Fin r × Fin d) :
    endpoint q.origin.design.rule q.metric (q.origin.experiment.curves cell.1 cell.2) =
      some (q.reports cell) := q.origin.report_endpoint _ _

theorem exact_gaps (q : CoordinateQuery s k r d) (a : Fin r) (b : Fin d) :
    q.rateChanges a = (q.reports (a, q.baseDecay)).rate -
      (q.reports (q.baseRate, q.baseDecay)).rate ∧
    q.decayChanges b = (q.reports (q.baseRate, b)).rate -
      (q.reports (q.baseRate, q.baseDecay)).rate ∧
    q.jointChanges (a, b) = (q.reports (a, b)).rate -
      (q.reports (q.baseRate, q.baseDecay)).rate := ⟨rfl, rfl, rfl⟩

@[simp] theorem mem_improvingJointPairs_iff (q : CoordinateQuery s k r d)
    (cell : Fin r × Fin d) :
    cell ∈ q.improvingJointPairs ↔
      cell.1 ∈ q.rateAlternatives ∧ cell.2 ∈ q.decayAlternatives ∧
      q.jointChanges cell < 0 := by
  simp [improvingJointPairs, jointChanges, sub_neg, and_assoc]

theorem check_iff (q : CoordinateQuery s k r d) :
    q.check = true ↔ q.baseRate ∈ q.learningRates ∧ q.baseDecay ∈ q.decays ∧
      (∀ a ∈ q.rateAlternatives, 0 < q.rateChanges a) ∧
      (∀ b ∈ q.decayAlternatives, 0 < q.decayChanges b) ∧
      ∃ a ∈ q.rateAlternatives, ∃ b ∈ q.decayAlternatives, q.jointChanges (a, b) < 0 := by
  simp only [check, decide_eq_true_eq]
  have he : q.improvingJointPairs.Nonempty ↔
      ∃ a ∈ q.rateAlternatives, ∃ b ∈ q.decayAlternatives, q.jointChanges (a, b) < 0 := by
    constructor
    · rintro ⟨⟨a, b⟩, hm⟩
      obtain ⟨ha, hb, hg⟩ := (q.mem_improvingJointPairs_iff _).mp hm
      exact ⟨a, ha, b, hb, hg⟩
    · rintro ⟨a, ha, b, hb, hg⟩
      exact ⟨(a, b), (q.mem_improvingJointPairs_iff _).mpr ⟨ha, hb, hg⟩⟩
  rw [he]

theorem empty_alternatives (q : CoordinateQuery s k r d)
    (h : q.rateAlternatives = ∅ ∨ q.decayAlternatives = ∅) :
    q.improvingJointPairs = ∅ ∧ q.check = false := by
  have he : q.improvingJointPairs = ∅ := by
    rcases h with h | h <;> simp [improvingJointPairs, h]
  exact ⟨he, by simp [check, he]⟩

theorem empty_domain (q : CoordinateQuery s k r d)
    (h : q.learningRates = ∅ ∨ q.decays = ∅) : q.check = false := by
  rcases h with h | h <;> simp [check, h]

theorem missing_base (q : CoordinateQuery s k r d)
    (h : q.baseRate ∉ q.learningRates ∨ q.baseDecay ∉ q.decays) : q.check = false := by
  rcases h with h | h <;> simp [check, h]

/-- Strict comparison on the declared set gives a singleton minimizer on that set only. -/
private theorem singleton_minimizers {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (f : ι → ℚ) (a₀ : ι) (h₀ : a₀ ∈ A)
    (h : ∀ a ∈ A.erase a₀, 0 < f a - f a₀) : minimizers A f = {a₀} := by
  ext a
  rw [mem_minimizers_iff, Finset.mem_singleton]
  constructor
  · intro hm
    by_contra hn
    exact (not_lt_of_ge (hm.2 a₀ h₀))
      (sub_pos.mp (h a (Finset.mem_erase.mpr ⟨hn, hm.1⟩)))
  · intro heq
    subst a
    refine ⟨h₀, fun b hb => ?_⟩
    by_cases he : b = a₀
    · simp [he]
    · exact le_of_lt (sub_pos.mp (h b (Finset.mem_erase.mpr ⟨he, hb⟩)))

theorem restricted_axis_minimizers (q : CoordinateQuery s k r d) (h : q.check = true) :
    minimizers q.learningRates (fun a => q.error a q.baseDecay) = {q.baseRate} ∧
    minimizers q.decays (fun b => q.error q.baseRate b) = {q.baseDecay} := by
  obtain ⟨ha, hb, hr, hd, _⟩ := q.check_iff.mp h
  exact ⟨singleton_minimizers _ _ _ ha hr, singleton_minimizers _ _ _ hb hd⟩

theorem base_not_grid_minimizer (q : CoordinateQuery s k r d) (h : q.check = true) :
    (q.baseRate, q.baseDecay) ∉ q.origin.surface.gridMinimizers q.metric := by
  obtain ⟨_, _, _, _, a, _, b, _, hg⟩ := q.check_iff.mp h
  intro hm
  have he := ((mem_minimizers_iff _ _ _).mp hm).2 (a, b) (Finset.mem_univ _)
  exact (not_lt_of_ge he) (sub_neg.mp hg)

theorem full_grid_consequences (q : CoordinateQuery s k r d) (h : q.check = true)
    (hA : q.learningRates = Finset.univ) (hD : q.decays = Finset.univ) :
    learningRateMinimizers q.origin.surface q.metric q.baseDecay = {q.baseRate} ∧
    q.origin.surface.sliceMinimizers q.metric q.baseRate = {q.baseDecay} ∧
    (q.baseRate, q.baseDecay) ∉ q.origin.surface.gridMinimizers q.metric := by
  obtain ⟨ha, hd⟩ := q.restricted_axis_minimizers h
  rw [hA] at ha
  rw [hD] at hd
  exact ⟨ha, hd, q.base_not_grid_minimizer h⟩

end CoordinateQuery

section Constructors

variable {n classes k r d : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {grid : ParameterGrid r d}

def coordinateQuery (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (metric : ClassificationMetric) (A : Finset (Fin r)) (D : Finset (Fin d))
    (a₀ : Fin r) (d₀ : Fin d) : CoordinateQuery s k r d :=
  ⟨experimentContext e h, metric, A, D, a₀, d₀⟩

theorem coordinateQuery_preserves (e : Experiment s design grid)
    (h : design.plan.eligible.Nonempty) (metric : ClassificationMetric)
    (A : Finset (Fin r)) (D : Finset (Fin d)) (a₀ : Fin r) (d₀ : Fin d) :
    let q := coordinateQuery e h metric A D a₀ d₀
    q.origin = experimentContext e h ∧ q.learningRates = A ∧ q.decays = D ∧
    q.baseRate = a₀ ∧ q.baseDecay = d₀ ∧ q.reports = e.report h metric :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Constructors

/-- Only original inputs are stored. The minimum, cells and reports are computed. -/
structure SelectedGridSummary {n classes : ℕ} (s : EvaluationSet n classes)
    (k r d : ℕ) where
  origin : ExperimentContext s k r d
  configurationMetric : ClassificationMetric
  reportedMetric : ClassificationMetric

namespace SelectedGridSummary

variable {n classes k r d : ℕ} {s : EvaluationSet n classes}

def minimum (q : SelectedGridSummary s k r d) : Option ℚ :=
  q.origin.surface.gridMinimum q.configurationMetric
def cells (q : SelectedGridSummary s k r d) : Finset (Fin r × Fin d) :=
  q.origin.surface.gridMinimizers q.configurationMetric
def reports (q : SelectedGridSummary s k r d) (cell : {i // i ∈ q.cells}) : EndpointReport k :=
  q.origin.report q.reportedMetric cell.val

theorem mem_cells_iff (q : SelectedGridSummary s k r d) (cell : Fin r × Fin d) :
    cell ∈ q.cells ↔ IsMinimizer Finset.univ
      (fun i => (q.origin.report q.configurationMetric i).rate) cell :=
  mem_minimizers_iff _ _ _

theorem minimum_eq_some_iff (q : SelectedGridSummary s k r d) (v : ℚ) :
    q.minimum = some v ↔ ∃ cell ∈ q.cells,
      (q.origin.report q.configurationMetric cell).rate = v :=
  Surface.gridMinimum_eq_some_iff _ _ _

@[simp] theorem minimum_none_iff (q : SelectedGridSummary s k r d) :
    q.minimum = none ↔ (Finset.univ : Finset (Fin r × Fin d)) = ∅ :=
  minimumValue_eq_none_iff _ _

theorem cells_nonempty_iff (q : SelectedGridSummary s k r d) :
    q.cells.Nonempty ↔ (Finset.univ : Finset (Fin r × Fin d)).Nonempty :=
  minimizers_nonempty_iff _ _

theorem cells_empty_iff (q : SelectedGridSummary s k r d) :
    q.cells = ∅ ↔ q.minimum = none := by
  rw [minimum_none_iff, ← Finset.not_nonempty_iff_eq_empty,
    ← Finset.not_nonempty_iff_eq_empty, cells_nonempty_iff]

theorem all_ties (q : SelectedGridSummary s k r d) {a b : Fin r × Fin d}
    (ha : a ∈ q.cells)
    (he : (q.origin.report q.configurationMetric b).rate =
      (q.origin.report q.configurationMetric a).rate) : b ∈ q.cells :=
  minimizer_tie _ _ ha (Finset.mem_univ _) he

theorem cells_at_minimum (q : SelectedGridSummary s k r d) {v : ℚ}
    (hv : q.minimum = some v) (cell : Fin r × Fin d) :
    cell ∈ q.cells ↔ (q.origin.report q.configurationMetric cell).rate = v :=
  gridMinimum_witness_iff _ _ hv _

theorem reports_preserved (q : SelectedGridSummary s k r d) (cell : {i // i ∈ q.cells}) :
    q.reports cell = q.origin.report q.reportedMetric cell.val ∧
    (q.reports cell).checkpoint =
      (q.origin.report q.configurationMetric cell.val).checkpoint ∧
    (q.reports cell).budget = (q.origin.report q.configurationMetric cell.val).budget ∧
    (q.reports cell).reportedMetric = q.reportedMetric ∧
    (q.reports cell).rate = (checkedCounts s
      ((q.origin.experiment.curves cell.val.1 cell.val.2).predictions
        (q.reports cell).checkpoint)).rate q.reportedMetric := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem reports_endpoint (q : SelectedGridSummary s k r d) (cell : {i // i ∈ q.cells}) :
    endpoint q.origin.design.rule q.reportedMetric
      (q.origin.experiment.curves cell.val.1 cell.val.2) = some (q.reports cell) ∧
    (q.reports cell).checkpoint ∈ q.origin.design.plan.eligible ∧
    (q.reports cell).budget ≤ q.origin.design.horizon :=
  ⟨q.origin.report_endpoint _ _,
    q.origin.experiment.checkpoint_eligible q.origin.eligible_nonempty _ _,
    q.origin.experiment.report_budget_le_horizon q.origin.eligible_nonempty _ _⟩

end SelectedGridSummary

section GridConstructors

variable {n classes k r d : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {grid : ParameterGrid r d}

def selectedGridSummary (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (configurationMetric reportedMetric : ClassificationMetric) : SelectedGridSummary s k r d :=
  ⟨experimentContext e h, configurationMetric, reportedMetric⟩

theorem selectedGridSummary_preserves (e : Experiment s design grid)
    (h : design.plan.eligible.Nonempty) (cm rm : ClassificationMetric) :
    (selectedGridSummary e h cm rm).origin = experimentContext e h ∧
    (selectedGridSummary e h cm rm).configurationMetric = cm ∧
    (selectedGridSummary e h cm rm).reportedMetric = rm := ⟨rfl, rfl, rfl⟩

/-- Rejects missing checkpoint eligibility and an empty configuration domain. -/
def trySelectedGridSummary (e : Experiment s design grid) (cm rm : ClassificationMetric) :
    Option (SelectedGridSummary s k r d) :=
  if h : design.plan.eligible.Nonempty then
    if (Finset.univ : Finset (Fin r × Fin d)).Nonempty then
      some (selectedGridSummary e h cm rm) else none
  else none

theorem trySelectedGridSummary_eq_some_iff (e : Experiment s design grid)
    (cm rm : ClassificationMetric) (result : SelectedGridSummary s k r d) :
    trySelectedGridSummary e cm rm = some result ↔
      ∃ h : design.plan.eligible.Nonempty,
        (Finset.univ : Finset (Fin r × Fin d)).Nonempty ∧
        selectedGridSummary e h cm rm = result := by
  by_cases h : design.plan.eligible.Nonempty
  · by_cases hg : (Finset.univ : Finset (Fin r × Fin d)).Nonempty <;>
      simp [trySelectedGridSummary, h, hg]
  · simp [trySelectedGridSummary, h]

@[simp] theorem trySelectedGridSummary_none_iff (e : Experiment s design grid)
    (cm rm : ClassificationMetric) :
    trySelectedGridSummary e cm rm = none ↔ design.plan.eligible = ∅ ∨
      (Finset.univ : Finset (Fin r × Fin d)) = ∅ := by
  by_cases h : design.plan.eligible.Nonempty
  · simp [trySelectedGridSummary, h, h.ne_empty, Finset.not_nonempty_iff_eq_empty]
  · simp [trySelectedGridSummary, Finset.not_nonempty_iff_eq_empty.mp h]

end GridConstructors

structure SelectedComparison {n classes : ℕ} (s : EvaluationSet n classes)
    (kB rB dB kC rC dC : ℕ) where
  baselineOrigin : ExperimentContext s kB rB dB
  candidateOrigin : ExperimentContext s kC rC dC
  baselineMetric : ClassificationMetric
  candidateMetric : ClassificationMetric
  reportedMetric : ClassificationMetric

structure SelectedPairReport (kB rB dB kC rC dC : ℕ) where
  baselineCell : Fin rB × Fin dB
  candidateCell : Fin rC × Fin dC
  baseline : EndpointReport kB
  candidate : EndpointReport kC
  difference : ℚ
  relative : Option ℚ
  deriving DecidableEq, Repr

namespace SelectedComparison

variable {n classes kB rB dB kC rC dC : ℕ} {s : EvaluationSet n classes}

def baseline (q : SelectedComparison s kB rB dB kC rC dC) : SelectedGridSummary s kB rB dB :=
  ⟨q.baselineOrigin, q.baselineMetric, q.reportedMetric⟩
def candidate (q : SelectedComparison s kB rB dB kC rC dC) : SelectedGridSummary s kC rC dC :=
  ⟨q.candidateOrigin, q.candidateMetric, q.reportedMetric⟩
def pairs (q : SelectedComparison s kB rB dB kC rC dC) := q.baseline.cells ×ˢ q.candidate.cells

/-- Reports are indexed by retained pairs, not by an arbitrary numerical record. -/
def reports (q : SelectedComparison s kB rB dB kC rC dC) (pair : {p // p ∈ q.pairs}) :
    SelectedPairReport kB rB dB kC rC dC :=
  let b := q.baselineOrigin.report q.reportedMetric pair.val.1
  let c := q.candidateOrigin.report q.reportedMetric pair.val.2
  ⟨pair.val.1, pair.val.2, b, c, c.rate - b.rate,
    if 0 < b.rate then some (relativeImprovement b.rate c.rate) else none⟩

@[simp] theorem mem_pairs_iff (q : SelectedComparison s kB rB dB kC rC dC)
    (pair : (Fin rB × Fin dB) × (Fin rC × Fin dC)) :
    pair ∈ q.pairs ↔ pair.1 ∈ q.baseline.cells ∧ pair.2 ∈ q.candidate.cells :=
  Finset.mem_product

theorem mem_pairs_minimizers (q : SelectedComparison s kB rB dB kC rC dC)
    (pair : (Fin rB × Fin dB) × (Fin rC × Fin dC)) :
    pair ∈ q.pairs ↔
      IsMinimizer Finset.univ (fun i => (q.baselineOrigin.report q.baselineMetric i).rate) pair.1 ∧
      IsMinimizer Finset.univ (fun i => (q.candidateOrigin.report q.candidateMetric i).rate) pair.2 := by
  rw [mem_pairs_iff, q.baseline.mem_cells_iff, q.candidate.mem_cells_iff]
  rfl

theorem pairs_nonempty_iff (q : SelectedComparison s kB rB dB kC rC dC) :
    q.pairs.Nonempty ↔ (Finset.univ : Finset (Fin rB × Fin dB)).Nonempty ∧
      (Finset.univ : Finset (Fin rC × Fin dC)).Nonempty := by
  rw [pairs, Finset.nonempty_product, q.baseline.cells_nonempty_iff,
    q.candidate.cells_nonempty_iff]

theorem pairs_empty_iff (q : SelectedComparison s kB rB dB kC rC dC) :
    q.pairs = ∅ ↔ q.baseline.minimum = none ∨ q.candidate.minimum = none := by
  rw [pairs, Finset.product_eq_empty, q.baseline.cells_empty_iff, q.candidate.cells_empty_iff]

theorem all_ties (q : SelectedComparison s kB rB dB kC rC dC)
    {p t : (Fin rB × Fin dB) × (Fin rC × Fin dC)} (hp : p ∈ q.pairs)
    (hb : (q.baselineOrigin.report q.baselineMetric t.1).rate =
      (q.baselineOrigin.report q.baselineMetric p.1).rate)
    (hc : (q.candidateOrigin.report q.candidateMetric t.2).rate =
      (q.candidateOrigin.report q.candidateMetric p.2).rate) : t ∈ q.pairs := by
  obtain ⟨hpb, hpc⟩ := q.mem_pairs_iff _ |>.mp hp
  exact (q.mem_pairs_iff _).mpr ⟨q.baseline.all_ties hpb hb, q.candidate.all_ties hpc hc⟩

theorem reports_preserved (q : SelectedComparison s kB rB dB kC rC dC)
    (p : {p // p ∈ q.pairs}) :
    (q.reports p).baselineCell = p.val.1 ∧ (q.reports p).candidateCell = p.val.2 ∧
    (q.reports p).baseline = q.baseline.reports ⟨p.val.1, (q.mem_pairs_iff _).mp p.property |>.1⟩ ∧
    (q.reports p).candidate = q.candidate.reports ⟨p.val.2, (q.mem_pairs_iff _).mp p.property |>.2⟩ ∧
    (q.reports p).difference = (q.reports p).candidate.rate - (q.reports p).baseline.rate :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem relative_eq_some_iff (q : SelectedComparison s kB rB dB kC rC dC)
    (p : {p // p ∈ q.pairs}) (v : ℚ) :
    (q.reports p).relative = some v ↔ 0 < (q.reports p).baseline.rate ∧
      relativeImprovement (q.reports p).baseline.rate (q.reports p).candidate.rate = v := by
  simp [reports]

theorem relative_none_iff (q : SelectedComparison s kB rB dB kC rC dC)
    (p : {p // p ∈ q.pairs}) :
    (q.reports p).relative = none ↔ ¬ 0 < (q.reports p).baseline.rate := by
  simp [reports]

theorem relative_positive_iff (q : SelectedComparison s kB rB dB kC rC dC)
    (p : {p // p ∈ q.pairs}) {v : ℚ} (hv : (q.reports p).relative = some v) :
    0 < v ↔ (q.reports p).difference < 0 := by
  obtain ⟨hb, rfl⟩ := (q.relative_eq_some_iff p v).mp hv
  rw [relativeImprovement_pos_iff _ _ hb]
  exact sub_neg.symm

theorem difference_observed_iff (q : SelectedComparison s kB rB dB kC rC dC)
    (p : {p // p ∈ q.pairs}) :
    (q.reports p).difference < 0 ↔ ObservedImprovement q.reportedMetric s
      ((q.baselineOrigin.experiment.curves p.val.1.1 p.val.1.2).predictions
        (q.reports p).baseline.checkpoint)
      ((q.candidateOrigin.experiment.curves p.val.2.1 p.val.2.2).predictions
        (q.reports p).candidate.checkpoint) := sub_neg

theorem reports_endpoints (q : SelectedComparison s kB rB dB kC rC dC)
    (p : {p // p ∈ q.pairs}) :
    endpoint q.baselineOrigin.design.rule q.reportedMetric
      (q.baselineOrigin.experiment.curves p.val.1.1 p.val.1.2) =
        some (q.reports p).baseline ∧
    endpoint q.candidateOrigin.design.rule q.reportedMetric
      (q.candidateOrigin.experiment.curves p.val.2.1 p.val.2.2) =
        some (q.reports p).candidate :=
  ⟨q.baselineOrigin.report_endpoint _ _, q.candidateOrigin.report_endpoint _ _⟩

end SelectedComparison

section ComparisonConstructors

variable {n classes kB rB dB kC rC dC : ℕ} {uB uC : BudgetUnit}
  {s : EvaluationSet n classes} {designB : Design uB kB} {designC : Design uC kC}
  {gridB : ParameterGrid rB dB} {gridC : ParameterGrid rC dC}

def comparisonAt (baseline : Experiment s designB gridB) (candidate : Experiment s designC gridC)
    (hB : designB.plan.eligible.Nonempty) (hC : designC.plan.eligible.Nonempty)
    (cmB cmC rm : ClassificationMetric) : SelectedComparison s kB rB dB kC rC dC :=
  ⟨experimentContext baseline hB, experimentContext candidate hC, cmB, cmC, rm⟩

theorem comparisonAt_preserves (baseline : Experiment s designB gridB)
    (candidate : Experiment s designC gridC)
    (hB : designB.plan.eligible.Nonempty) (hC : designC.plan.eligible.Nonempty)
    (cmB cmC rm : ClassificationMetric) :
    let q := comparisonAt baseline candidate hB hC cmB cmC rm
    q.baselineOrigin = experimentContext baseline hB ∧
    q.candidateOrigin = experimentContext candidate hC ∧
    q.baselineMetric = cmB ∧ q.candidateMetric = cmC ∧ q.reportedMetric = rm :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def selectedComparison (baseline : Experiment s designB gridB)
    (candidate : Experiment s designC gridC) (cmB cmC rm : ClassificationMetric) :
    Option (SelectedComparison s kB rB dB kC rC dC) :=
  if hB : designB.plan.eligible.Nonempty then
    if hC : designC.plan.eligible.Nonempty then
      if (Finset.univ : Finset (Fin rB × Fin dB)).Nonempty ∧
          (Finset.univ : Finset (Fin rC × Fin dC)).Nonempty then
        some (comparisonAt baseline candidate hB hC cmB cmC rm) else none
    else none
  else none

theorem selectedComparison_eq_some_iff (baseline : Experiment s designB gridB)
    (candidate : Experiment s designC gridC) (cmB cmC rm : ClassificationMetric)
    (result : SelectedComparison s kB rB dB kC rC dC) :
    selectedComparison baseline candidate cmB cmC rm = some result ↔
      ∃ (hB : designB.plan.eligible.Nonempty) (hC : designC.plan.eligible.Nonempty),
        (Finset.univ : Finset (Fin rB × Fin dB)).Nonempty ∧
        (Finset.univ : Finset (Fin rC × Fin dC)).Nonempty ∧
        comparisonAt baseline candidate hB hC cmB cmC rm = result := by
  by_cases hB : designB.plan.eligible.Nonempty
  · by_cases hC : designC.plan.eligible.Nonempty
    · by_cases hb : (Finset.univ : Finset (Fin rB × Fin dB)).Nonempty
      · by_cases hc : (Finset.univ : Finset (Fin rC × Fin dC)).Nonempty <;>
          simp [selectedComparison, hB, hC, hb, hc]
      · simp [selectedComparison, hB, hC, hb]
    · simp [selectedComparison, hB, hC]
  · simp [selectedComparison, hB]

@[simp] theorem selectedComparison_none_iff (baseline : Experiment s designB gridB)
    (candidate : Experiment s designC gridC) (cmB cmC rm : ClassificationMetric) :
    selectedComparison baseline candidate cmB cmC rm = none ↔
      trySelectedGridSummary baseline cmB rm = none ∨
      trySelectedGridSummary candidate cmC rm = none := by
  by_cases hB : designB.plan.eligible.Nonempty <;>
    by_cases hC : designC.plan.eligible.Nonempty <;>
    by_cases hb : (Finset.univ : Finset (Fin rB × Fin dB)).Nonempty <;>
    by_cases hc : (Finset.univ : Finset (Fin rC × Fin dC)).Nonempty <;>
    simp [selectedComparison, trySelectedGridSummary, hB, hC, hb, hc]

theorem selectedComparison_nonempty (baseline : Experiment s designB gridB)
    (candidate : Experiment s designC gridC) (cmB cmC rm : ClassificationMetric)
    {result : SelectedComparison s kB rB dB kC rC dC}
    (hs : selectedComparison baseline candidate cmB cmC rm = some result) : result.pairs.Nonempty := by
  obtain ⟨_, _, hb, hc, rfl⟩ := (selectedComparison_eq_some_iff _ _ _ _ _ _).mp hs
  exact (SelectedComparison.pairs_nonempty_iff _).mpr ⟨hb, hc⟩

/-- Success identifies the original experiments; improvement is tested for the specified pair. -/
theorem selectedComparison_observed (baseline : Experiment s designB gridB)
    (candidate : Experiment s designC gridC) (cmB cmC rm : ClassificationMetric)
    {result : SelectedComparison s kB rB dB kC rC dC}
    (hs : selectedComparison baseline candidate cmB cmC rm = some result)
    (p : {p // p ∈ result.pairs}) (hg : (result.reports p).difference < 0) :
    endpoint designB.rule rm (baseline.curves p.val.1.1 p.val.1.2) =
      some (result.reports p).baseline ∧
    endpoint designC.rule rm (candidate.curves p.val.2.1 p.val.2.2) =
      some (result.reports p).candidate ∧
    ObservedImprovement rm s
      ((baseline.curves p.val.1.1 p.val.1.2).predictions (result.reports p).baseline.checkpoint)
      ((candidate.curves p.val.2.1 p.val.2.2).predictions (result.reports p).candidate.checkpoint) := by
  obtain ⟨hB, hC, _, _, rfl⟩ := (selectedComparison_eq_some_iff _ _ _ _ _ _).mp hs
  exact ⟨(SelectedComparison.reports_endpoints _ p).1,
    (SelectedComparison.reports_endpoints _ p).2,
    (SelectedComparison.difference_observed_iff _ p).mp hg⟩

theorem scalar_failure_iff (baseline : Experiment s designB gridB)
    (candidate : Experiment s designC gridC) (metric : ClassificationMetric) :
    selectedComparison baseline candidate metric metric metric = none ↔
      bestComparison metric baseline candidate = none := by
  simp only [selectedComparison_none_iff, trySelectedGridSummary_none_iff,
    bestComparison_none_iff, Experiment.bestSummary_none_iff]

theorem scalar_specialization (baseline : Experiment s designB gridB)
    (candidate : Experiment s designC gridC) (metric : ClassificationMetric)
    {result : BestComparison rB dB kB rC dC kC}
    (hs : bestComparison metric baseline candidate = some result) :
    ∃ q, selectedComparison baseline candidate metric metric metric = some q ∧
      q.pairs = result.baseline.witnesses ×ˢ result.candidate.witnesses ∧
      q.baseline.minimum = some result.baseline.minimumRate ∧
      q.candidate.minimum = some result.candidate.minimumRate ∧
      ∀ p : {p // p ∈ q.pairs},
        (q.reports p).baseline = result.baseline.endpoints p.val.1 ∧
        (q.reports p).candidate = result.candidate.endpoints p.val.2 ∧
        (q.reports p).difference = result.difference ∧
        (q.reports p).relative = result.relative := by
  obtain ⟨hB, hC, b, c, hb, hc, rfl⟩ := bestComparison_computed metric baseline candidate hs
  let q := comparisonAt baseline candidate hB hC metric metric metric
  have hgb : (Finset.univ : Finset (Fin rB × Fin dB)).Nonempty :=
    q.baseline.cells_nonempty_iff.mp (baseline.summary_witnesses_nonempty metric hB hb)
  have hgc : (Finset.univ : Finset (Fin rC × Fin dC)).Nonempty :=
    q.candidate.cells_nonempty_iff.mp (candidate.summary_witnesses_nonempty metric hC hc)
  refine ⟨q, ?_, rfl, hb, hc, ?_⟩
  · exact (selectedComparison_eq_some_iff _ _ _ _ _ _).mpr ⟨hB, hC, hgb, hgc, rfl⟩
  · intro p
    obtain ⟨hpb, hpc⟩ := (q.mem_pairs_iff _).mp p.property
    have eb := gridMinimum_rate _ _ hb hpb
    have ec := gridMinimum_rate _ _ hc hpc
    refine ⟨rfl, rfl, ?_, ?_⟩
    · change (candidate.surface hC).rate metric p.val.2.1 p.val.2.2 -
        (baseline.surface hB).rate metric p.val.1.1 p.val.1.2 = c - b
      rw [eb, ec]
    · change (if 0 < (baseline.surface hB).rate metric p.val.1.1 p.val.1.2 then
        some (relativeImprovement ((baseline.surface hB).rate metric p.val.1.1 p.val.1.2)
          ((candidate.surface hC).rate metric p.val.2.1 p.val.2.2)) else none) =
          (if 0 < b then some (relativeImprovement b c) else none)
      rw [eb, ec]

end ComparisonConstructors

/-! Synthetic finite predictions test the queries, not the historical AdamW runs. -/
namespace Examples

open ExperimentComparisons.Examples (evaluation predictions correctRank absentRank secondRank)
open ExperimentDesign.Examples (grid finalDesign bestDesign conditions baseline candidate
  longerCandidate emptyGrid noDecays noEligible firstBest laterBest)

def coordinateExperiment : Experiment evaluation finalDesign (grid 3 3) :=
  ⟨.sgd, .l2, fun a d => ⟨fun _ => predictions
    (if a = 0 then (if d = 0 then 2 else 3)
     else if d = 0 then 3 else if a = 2 ∧ d = 2 then 2 else 1) 0⟩⟩

def fullCoordinates := coordinateQuery coordinateExperiment (by decide) .top1
  Finset.univ Finset.univ 0 0

theorem full_coordinate_values :
    fullCoordinates.check = true ∧
    fullCoordinates.rateAlternatives = {1, 2} ∧ fullCoordinates.decayAlternatives = {1, 2} ∧
    fullCoordinates.rateChanges 1 = 1 / 4 ∧ fullCoordinates.rateChanges 2 = 1 / 4 ∧
    fullCoordinates.decayChanges 1 = 1 / 4 ∧ fullCoordinates.decayChanges 2 = 1 / 4 ∧
    fullCoordinates.improvingJointPairs = {(1, 1), (1, 2), (2, 1)} ∧
    fullCoordinates.jointChanges (2, 2) = 0 := by decide +kernel

theorem full_coordinate_minimizers :
    learningRateMinimizers fullCoordinates.origin.surface .top1 0 = {0} ∧
    fullCoordinates.origin.surface.sliceMinimizers .top1 0 = {0} ∧
    (0, 0) ∉ fullCoordinates.origin.surface.gridMinimizers .top1 :=
  fullCoordinates.full_grid_consequences full_coordinate_values.1 rfl rfl

theorem full_coordinate_reports :
    fullCoordinates.reports (0, 0) = ⟨3, 4, .top1, 1 / 2⟩ ∧
    fullCoordinates.reports (1, 0) = ⟨3, 4, .top1, 3 / 4⟩ ∧
    fullCoordinates.reports (0, 1) = ⟨3, 4, .top1, 3 / 4⟩ ∧
    fullCoordinates.reports (1, 1) = ⟨3, 4, .top1, 1 / 4⟩ := by decide +kernel

def thirdRateExperiment : Experiment evaluation finalDesign (grid 3 2) :=
  ⟨.sgd, .l2, fun a d => ⟨fun _ => predictions
    (if a = 0 then (if d = 0 then 2 else 3)
     else if a = 1 then (if d = 0 then 3 else 1) else if d = 0 then 1 else 0) 0⟩⟩

def thirdRateQuery := coordinateQuery thirdRateExperiment (by decide) .top1
  Finset.univ Finset.univ 0 0

def restrictedQuery := coordinateQuery thirdRateExperiment (by decide) .top1
  {0, 1} Finset.univ 0 0

theorem four_points_do_not_quantify :
    (coordinateRates thirdRateQuery.origin.surface .top1 0 1 0 1).orderCheck = true ∧
    thirdRateQuery.rateChanges 2 = -(1 / 4 : ℚ) ∧
    thirdRateQuery.improvingJointPairs = {(1, 1), (2, 1)} ∧
    thirdRateQuery.check = false ∧ restrictedQuery.check = true ∧
    restrictedQuery.improvingJointPairs = {(1, 1)} := by decide +kernel

theorem empty_and_missing_alternatives :
    ({ fullCoordinates with learningRates := ∅ } : CoordinateQuery evaluation 4 3 3).check = false ∧
    ({ fullCoordinates with decays := ∅ } : CoordinateQuery evaluation 4 3 3).check = false ∧
    ({ fullCoordinates with learningRates := {0} } : CoordinateQuery evaluation 4 3 3).check = false ∧
    ({ fullCoordinates with decays := {0} } : CoordinateQuery evaluation 4 3 3).check = false ∧
    ({ fullCoordinates with learningRates := {1, 2} } : CoordinateQuery evaluation 4 3 3).check = false ∧
    ({ fullCoordinates with decays := {1, 2} } : CoordinateQuery evaluation 4 3 3).check = false := by
  decide +kernel

def hundredExamples : EvaluationSet 100 6 where
  nonempty := by decide
  exampleId i := String.ofList (List.replicate i.val 'a')
  uniqueIds := by
    intro a b h
    apply Fin.ext
    have he := congrArg String.length h
    simpa using he
  target _ := 0

def hundredPredictions (top1 top5 : ℕ) : RankedPredictions 100 6 where
  rank i := if i.val < top5 then absentRank else if i.val < top1 then secondRank else correctRank
  distinct := by intro i; split_ifs <;> decide

theorem hundred_checked_rates :
    (checkedCounts hundredExamples (hundredPredictions 30 12)).rate .top1 = 30 / 100 ∧
    (checkedCounts hundredExamples (hundredPredictions 30 12)).rate .top5 = 12 / 100 ∧
    (checkedCounts hundredExamples (hundredPredictions 31 10)).rate .top1 = 31 / 100 ∧
    (checkedCounts hundredExamples (hundredPredictions 31 10)).rate .top5 = 10 / 100 := by
  decide +kernel

def rankingExperiment : Experiment hundredExamples finalDesign (grid 1 2) :=
  ⟨.adamw, .normalizedDecay, fun _ d => ⟨fun _ =>
    if d = 0 then hundredPredictions 30 12 else hundredPredictions 31 10⟩⟩

def rankingSummary := selectedGridSummary rankingExperiment (by decide) .top1 .top5

theorem configuration_metric_changes_selection :
    rankingSummary.minimum = some (30 / 100) ∧ rankingSummary.cells = {(0, 0)} ∧
    (selectedGridSummary rankingExperiment (by decide) .top5 .top5).minimum = some (10 / 100) ∧
    (selectedGridSummary rankingExperiment (by decide) .top5 .top5).cells = {(0, 1)} := by
  decide +kernel

theorem top1_configuration_reports_same_checkpoint :
    rankingSummary.reports ⟨(0, 0), by decide +kernel⟩ = ⟨3, 4, .top5, 12 / 100⟩ ∧
    (rankingSummary.reports ⟨(0, 0), by decide +kernel⟩).rate ≠ 10 / 100 := by
  decide +kernel

def tieBaseline : Experiment hundredExamples finalDesign (grid 1 2) :=
  ⟨.adam, .l2, fun _ d => ⟨fun _ => hundredPredictions 30 (if d = 0 then 11 else 13)⟩⟩

def tieCandidate : Experiment hundredExamples ExperimentDesign.Examples.longerDesign (grid 2 1) :=
  ⟨.adamw, .normalizedDecay, fun a _ => ⟨fun _ =>
    hundredPredictions 30 (if a = 0 then 12 else 9)⟩⟩

def tieComparison := comparisonAt tieBaseline tieCandidate (by decide) (by decide) .top1 .top1 .top5

def tiePair00 : {p // p ∈ tieComparison.pairs} := ⟨((0, 0), (0, 0)), by decide +kernel⟩
def tiePair01 : {p // p ∈ tieComparison.pairs} := ⟨((0, 0), (1, 0)), by decide +kernel⟩
def tiePair10 : {p // p ∈ tieComparison.pairs} := ⟨((0, 1), (0, 0)), by decide +kernel⟩
def tiePair11 : {p // p ∈ tieComparison.pairs} := ⟨((0, 1), (1, 0)), by decide +kernel⟩

theorem tied_selection_all_pairs :
    selectedComparison tieBaseline tieCandidate .top1 .top1 .top5 = some tieComparison ∧
    tieComparison.baseline.minimum = some (30 / 100) ∧
    tieComparison.candidate.minimum = some (30 / 100) ∧
    tieComparison.pairs = {((0, 0), (0, 0)), ((0, 0), (1, 0)),
      ((0, 1), (0, 0)), ((0, 1), (1, 0))} := by
  refine ⟨rfl, ?_⟩
  decide +kernel

theorem all_tied_reports_and_gaps :
    tieComparison.reports tiePair00 =
      ⟨(0, 0), (0, 0), ⟨3, 4, .top5, 11 / 100⟩, ⟨3, 8, .top5, 12 / 100⟩,
        1 / 100, some (-(1 / 11))⟩ ∧
    tieComparison.reports tiePair01 =
      ⟨(0, 0), (1, 0), ⟨3, 4, .top5, 11 / 100⟩, ⟨3, 8, .top5, 9 / 100⟩,
        -(2 / 100), some (2 / 11)⟩ ∧
    tieComparison.reports tiePair10 =
      ⟨(0, 1), (0, 0), ⟨3, 4, .top5, 13 / 100⟩, ⟨3, 8, .top5, 12 / 100⟩,
        -(1 / 100), some (1 / 13)⟩ ∧
    tieComparison.reports tiePair11 =
      ⟨(0, 1), (1, 0), ⟨3, 4, .top5, 13 / 100⟩, ⟨3, 8, .top5, 9 / 100⟩,
        -(4 / 100), some (4 / 13)⟩ := by decide +kernel

theorem one_pair_does_not_imply_all :
    (tieComparison.reports tiePair01).difference < 0 ∧
    ¬ (tieComparison.reports tiePair00).difference < 0 ∧
    ObservedImprovement .top5 hundredExamples (hundredPredictions 30 11) (hundredPredictions 30 9) ∧
    ¬ ObservedImprovement .top5 hundredExamples (hundredPredictions 30 11) (hundredPredictions 30 12) := by
  unfold ObservedImprovement
  decide +kernel

theorem separate_method_configuration_metrics :
    let q := comparisonAt tieBaseline tieCandidate (by decide) (by decide) .top5 .top1 .top5
    selectedComparison tieBaseline tieCandidate .top5 .top1 .top5 = some q ∧
    q.baselineMetric = .top5 ∧ q.candidateMetric = .top1 ∧ q.reportedMetric = .top5 ∧
    q.pairs = {((0, 0), (0, 0)), ((0, 0), (1, 0))} := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  decide +kernel

theorem context_retained :
    tieComparison.baselineOrigin.design.horizon = 4 ∧
    tieComparison.candidateOrigin.design.horizon = 8 ∧
    tieComparison.baselineOrigin.experiment.method = .adam ∧
    tieComparison.candidateOrigin.experiment.method = .adamw ∧
    tieComparison.baselineOrigin.experiment.coefficientConvention = .l2 ∧
    tieComparison.candidateOrigin.experiment.coefficientConvention = .normalizedDecay ∧
    tieComparison.baselineOrigin.grid = grid 1 2 ∧
    tieComparison.candidateOrigin.grid = grid 2 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def checkpointSummary := selectedGridSummary firstBest (by decide) .top5 .top5

theorem checkpoint_metric_is_independent :
    checkpointSummary.origin.design.rule = .earliestBest .top1 ∧
    checkpointSummary.minimum = some (1 / 2) ∧
    checkpointSummary.reports ⟨(0, 0), by decide +kernel⟩ = ⟨0, 1, .top5, 1 / 2⟩ ∧
    (checkedCounts evaluation ((firstBest.curves 0 0).predictions 1)).rate .top5 = 0 := by
  decide +kernel

theorem no_fabricated_empty_result :
    (selectedGridSummary emptyGrid (by decide) .top1 .top5).minimum = none ∧
    (selectedGridSummary emptyGrid (by decide) .top1 .top5).cells = ∅ ∧
    (selectedGridSummary noDecays (by decide) .top1 .top5).minimum = none ∧
    (selectedGridSummary noDecays (by decide) .top1 .top5).cells = ∅ ∧
    (trySelectedGridSummary noEligible .top1 .top5).isNone = true ∧
    (trySelectedGridSummary emptyGrid .top1 .top5).isNone = true ∧
    (trySelectedGridSummary noDecays .top1 .top5).isNone = true ∧
    (selectedComparison emptyGrid candidate .top1 .top5 .top1).isNone = true ∧
    (selectedComparison baseline noDecays .top1 .top5 .top1).isNone = true ∧
    (selectedComparison noEligible candidate .top1 .top5 .top1).isNone = true ∧
    (selectedComparison baseline noEligible .top1 .top5 .top1).isNone = true := by
  decide +kernel

def zeroComparison := comparisonAt baseline candidate (by decide) (by decide) .top1 .top1 .top5
def zeroPair : {p // p ∈ zeroComparison.pairs} := ⟨((0, 1), (0, 1)), by decide +kernel⟩

theorem zero_baseline_relative_guard :
    (zeroComparison.reports zeroPair).baseline.rate = 0 ∧
    (zeroComparison.reports zeroPair).candidate.rate = 0 ∧
    (zeroComparison.reports zeroPair).difference = 0 ∧
    (zeroComparison.reports zeroPair).relative = none := by decide +kernel

theorem scalar_values_computed :
    let q := comparisonAt baseline longerCandidate (by decide) (by decide) .top1 .top1 .top1
    selectedComparison baseline longerCandidate .top1 .top1 .top1 = some q ∧
    q.baseline.minimum = some (1 / 2) ∧ q.candidate.minimum = some (1 / 4) ∧
    q.pairs = {((0, 1), (0, 1)), ((0, 1), (1, 2))} ∧
    (bestComparison .top1 baseline longerCandidate).map (fun q => (q.difference, q.relative)) =
      some (-(1 / 4), some (1 / 2)) := by
  refine ⟨rfl, ?_⟩
  decide +kernel

end Examples

end AdamW.ExperimentSelection
