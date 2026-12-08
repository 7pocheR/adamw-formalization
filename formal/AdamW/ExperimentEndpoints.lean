import AdamW.ExperimentDesign

/-! Computed horizon and policy comparisons and experiment-derived reports.
All rates refer to the supplied predictions on the common evaluation set.
Declared designs and numerical checks do not establish execution. -/

namespace AdamW.ExperimentEndpoints

open ExperimentComparisons ExperimentDesign

def horizonIndices {unit : BudgetUnit} {k : ℕ} (design : Design unit k) : Finset (Fin k) :=
  design.plan.eligible.filter fun i => design.plan.budget i = design.horizon

@[simp] theorem mem_horizonIndices_iff {unit : BudgetUnit} {k : ℕ}
    (design : Design unit k) (i : Fin k) :
    i ∈ horizonIndices design ↔ i ∈ design.plan.eligible ∧
      design.plan.budget i = design.horizon := by
  simp [horizonIndices]

def horizonAttained {unit : BudgetUnit} {k : ℕ} (design : Design unit k) : Bool :=
  decide (horizonIndices design).Nonempty

@[simp] theorem horizonAttained_iff {unit : BudgetUnit} {k : ℕ}
    (design : Design unit k) :
    horizonAttained design = true ↔
      ∃ i ∈ design.plan.eligible, design.plan.budget i = design.horizon := by
  simp [horizonAttained, Finset.Nonempty]

theorem horizonAttained_false_iff {unit : BudgetUnit} {k : ℕ}
    (design : Design unit k) :
    horizonAttained design = false ↔
      ∀ i ∈ design.plan.eligible, design.plan.budget i ≠ design.horizon := by
  constructor
  · intro hf i hi he
    have ht := (horizonAttained_iff design).mpr ⟨i, hi, he⟩
    rw [hf] at ht
    contradiction
  · intro h
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨i, hi, he⟩ := (horizonAttained_iff design).mp ht
    exact h i hi he

theorem horizonAttained_empty {unit : BudgetUnit} {k : ℕ}
    (design : Design unit k) (h : design.plan.eligible = ∅) :
    horizonAttained design = false := by
  simp [horizonAttained, horizonIndices, h]

theorem final_report_budget_eq_horizon_iff
    {n classes k rates decays : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
    {design : Design unit k} {grid : ParameterGrid rates decays}
    (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (hr : design.rule = .finalEligible) (metric : ClassificationMetric)
    (cell : Fin rates × Fin decays) :
    (e.report h metric cell).budget = design.horizon ↔ horizonAttained design = true := by
  change design.plan.budget (e.checkpoint h cell.1 cell.2) = design.horizon ↔ _
  rw [horizonAttained_iff]
  constructor
  · intro he
    exact ⟨_, e.checkpoint_eligible h _ _, he⟩
  · rintro ⟨i, hi, he⟩
    have hs := e.checkpoint_selected h cell.1 cell.2
    rw [hr] at hs
    exact le_antisymm (design.checkpoint_le_horizon _)
      (he ▸ final_budget_maximal _ hs hi)

/-- Chronology is retained even when two numerical budgets are equal. -/
def orderedBudgets {unit : BudgetUnit} {k : ℕ} (design : Design unit k) : List ℚ :=
  List.ofFn design.plan.budget

def eligibleIndices {unit : BudgetUnit} {k : ℕ} (design : Design unit k) : List ℕ :=
  (design.plan.eligible.sort (· ≤ ·)).map Fin.val

@[simp] theorem orderedBudgets_length {unit : BudgetUnit} {k : ℕ}
    (design : Design unit k) : (orderedBudgets design).length = k := by
  simp [orderedBudgets]

section DesignChecks

variable {kB kC : ℕ} {uB uC : BudgetUnit}

/-- Deliberately checks only units and numerical horizons. -/
def sameHorizonCheck (b : Design uB kB) (c : Design uC kC) : Bool :=
  decide (uB = uC ∧ b.horizon = c.horizon)

@[simp] theorem sameHorizonCheck_iff (b : Design uB kB) (c : Design uC kC) :
    sameHorizonCheck b c = true ↔ uB = uC ∧ b.horizon = c.horizon := by
  simp [sameHorizonCheck]

theorem sameHorizonCheck_false_iff (b : Design uB kB) (c : Design uC kC) :
    sameHorizonCheck b c = false ↔ uB ≠ uC ∨ b.horizon ≠ c.horizon := by
  simp only [sameHorizonCheck, decide_eq_false_iff_not]
  tauto

/-- Conditions, methods, conventions and parameter coordinates are not compared. -/
def samePolicyCheck (b : Design uB kB) (c : Design uC kC) : Bool :=
  decide (uB = uC ∧ b.horizon = c.horizon ∧ b.rule = c.rule ∧
    orderedBudgets b = orderedBudgets c ∧ eligibleIndices b = eligibleIndices c)

@[simp] theorem samePolicyCheck_iff (b : Design uB kB) (c : Design uC kC) :
    samePolicyCheck b c = true ↔ uB = uC ∧ b.horizon = c.horizon ∧
      b.rule = c.rule ∧ orderedBudgets b = orderedBudgets c ∧
      eligibleIndices b = eligibleIndices c := by
  simp [samePolicyCheck]

theorem samePolicyCheck_false_iff (b : Design uB kB) (c : Design uC kC) :
    samePolicyCheck b c = false ↔ uB ≠ uC ∨ b.horizon ≠ c.horizon ∨ b.rule ≠ c.rule ∨
      orderedBudgets b ≠ orderedBudgets c ∨ eligibleIndices b ≠ eligibleIndices c := by
  simp only [samePolicyCheck, decide_eq_false_iff_not]
  tauto

theorem samePolicyCheck_counts (b : Design uB kB) (c : Design uC kC)
    (h : samePolicyCheck b c = true) : kB = kC := by
  have he := congrArg List.length ((samePolicyCheck_iff _ _).mp h).2.2.2.1
  simpa using he

def finalHorizonCheck (b : Design uB kB) (c : Design uC kC) : Bool :=
  sameHorizonCheck b c && decide (b.rule = .finalEligible ∧ c.rule = .finalEligible) &&
    horizonAttained b && horizonAttained c

theorem finalHorizonCheck_iff (b : Design uB kB) (c : Design uC kC) :
    finalHorizonCheck b c = true ↔ uB = uC ∧ b.horizon = c.horizon ∧
      b.rule = .finalEligible ∧ c.rule = .finalEligible ∧
      horizonAttained b = true ∧ horizonAttained c = true := by
  simp only [finalHorizonCheck, Bool.and_eq_true, sameHorizonCheck_iff, decide_eq_true_eq]
  tauto

end DesignChecks

private theorem filter_constant_none {α : Type*} (o : Option α) (b : Bool) :
    o.filter (fun _ => b) = none ↔ o = none ∨ b = false := by
  cases o <;> cases b <;> simp

section Comparisons

variable {n classes rB dB kB rC dC kC : ℕ} {uB uC : BudgetUnit}
  {s : EvaluationSet n classes} {designB : Design uB kB} {designC : Design uC kC}
  {gridB : ParameterGrid rB dB} {gridC : ParameterGrid rC dC}

def sameHorizonComparison (metric : ClassificationMetric)
    (b : Experiment s designB gridB) (c : Experiment s designC gridC) :
    Option (BestComparison rB dB kB rC dC kC) :=
  (bestComparison metric b c).filter fun _ => sameHorizonCheck designB designC

theorem sameHorizonComparison_of_check (metric : ClassificationMetric)
    (b : Experiment s designB gridB) (c : Experiment s designC gridC)
    (h : sameHorizonCheck designB designC = true) :
    sameHorizonComparison metric b c = bestComparison metric b c := by
  unfold sameHorizonComparison
  rw [h]
  cases bestComparison metric b c <;> rfl

theorem sameHorizonComparison_eq_some_iff (metric : ClassificationMetric)
    (b : Experiment s designB gridB) (c : Experiment s designC gridC)
    (result : BestComparison rB dB kB rC dC kC) :
    sameHorizonComparison metric b c = some result ↔
      bestComparison metric b c = some result ∧ uB = uC ∧ designB.horizon = designC.horizon := by
  simp [sameHorizonComparison, Option.filter_eq_some_iff]

@[simp] theorem sameHorizonComparison_none_iff (metric : ClassificationMetric)
    (b : Experiment s designB gridB) (c : Experiment s designC gridC) :
    sameHorizonComparison metric b c = none ↔
      bestComparison metric b c = none ∨ sameHorizonCheck designB designC = false :=
  filter_constant_none _ _

def samePolicyComparison (metric : ClassificationMetric)
    (b : Experiment s designB gridB) (c : Experiment s designC gridC) :
    Option (BestComparison rB dB kB rC dC kC) :=
  (bestComparison metric b c).filter fun _ => samePolicyCheck designB designC

theorem samePolicyComparison_of_check (metric : ClassificationMetric)
    (b : Experiment s designB gridB) (c : Experiment s designC gridC)
    (h : samePolicyCheck designB designC = true) :
    samePolicyComparison metric b c = bestComparison metric b c := by
  unfold samePolicyComparison
  rw [h]
  cases bestComparison metric b c <;> rfl

theorem samePolicyComparison_eq_some_iff (metric : ClassificationMetric)
    (b : Experiment s designB gridB) (c : Experiment s designC gridC)
    (result : BestComparison rB dB kB rC dC kC) :
    samePolicyComparison metric b c = some result ↔ bestComparison metric b c = some result ∧
      uB = uC ∧ designB.horizon = designC.horizon ∧ designB.rule = designC.rule ∧
      orderedBudgets designB = orderedBudgets designC ∧
      eligibleIndices designB = eligibleIndices designC := by
  simp [samePolicyComparison, Option.filter_eq_some_iff]

@[simp] theorem samePolicyComparison_none_iff (metric : ClassificationMetric)
    (b : Experiment s designB gridB) (c : Experiment s designC gridC) :
    samePolicyComparison metric b c = none ↔
      bestComparison metric b c = none ∨ samePolicyCheck designB designC = false :=
  filter_constant_none _ _

/-- Both finite minima must succeed before the horizon check can return a result. -/
def finalHorizonComparison (metric : ClassificationMetric)
    (b : Experiment s designB gridB) (c : Experiment s designC gridC) :
    Option (BestComparison rB dB kB rC dC kC) :=
  (bestComparison metric b c).filter fun _ => finalHorizonCheck designB designC

theorem finalHorizonComparison_eq_some_iff (metric : ClassificationMetric)
    (b : Experiment s designB gridB) (c : Experiment s designC gridC)
    (result : BestComparison rB dB kB rC dC kC) :
    finalHorizonComparison metric b c = some result ↔ bestComparison metric b c = some result ∧
      uB = uC ∧ designB.horizon = designC.horizon ∧ designB.rule = .finalEligible ∧
      designC.rule = .finalEligible ∧ horizonAttained designB = true ∧
      horizonAttained designC = true := by
  simp only [finalHorizonComparison, Option.filter_eq_some_iff, finalHorizonCheck_iff]

@[simp] theorem finalHorizonComparison_none_iff (metric : ClassificationMetric)
    (b : Experiment s designB gridB) (c : Experiment s designC gridC) :
    finalHorizonComparison metric b c = none ↔
      bestComparison metric b c = none ∨ finalHorizonCheck designB designC = false :=
  filter_constant_none _ _

theorem comparisons_empty (metric : ClassificationMetric)
    (b : Experiment s designB gridB) (c : Experiment s designC gridC)
    (h : designB.plan.eligible = ∅ ∨ (Finset.univ : Finset (Fin rB × Fin dB)) = ∅ ∨
      designC.plan.eligible = ∅ ∨ (Finset.univ : Finset (Fin rC × Fin dC)) = ∅) :
    sameHorizonComparison metric b c = none ∧ samePolicyComparison metric b c = none ∧
      finalHorizonComparison metric b c = none := by
  have hn : bestComparison metric b c = none := by
    rw [bestComparison_none_iff, Experiment.bestSummary_none_iff, Experiment.bestSummary_none_iff]
    tauto
  exact ⟨(sameHorizonComparison_none_iff _ _ _).mpr (Or.inl hn),
    (samePolicyComparison_none_iff _ _ _).mpr (Or.inl hn),
    (finalHorizonComparison_none_iff _ _ _).mpr (Or.inl hn)⟩

/-- Reconstructs both entire summaries from the actual computed finite minima. -/
theorem bestComparison_computed (metric : ClassificationMetric)
    (b : Experiment s designB gridB) (c : Experiment s designC gridC)
    {result : BestComparison rB dB kB rC dC kC}
    (h : bestComparison metric b c = some result) :
    ∃ (hB : designB.plan.eligible.Nonempty) (hC : designC.plan.eligible.Nonempty) (vB vC : ℚ),
      (b.surface hB).gridMinimum metric = some vB ∧
      (c.surface hC).gridMinimum metric = some vC ∧
      result = compareSummaries (b.summaryAt hB metric vB) (c.summaryAt hC metric vC) := by
  obtain ⟨sb, sc, hb, hc, rfl⟩ := (bestComparison_eq_some_iff _ _ _ _).mp h
  obtain ⟨hB, vB, hvB, rfl⟩ := (b.bestSummary_eq_some_iff metric _).mp hb
  obtain ⟨hC, vC, hvC, rfl⟩ := (c.bestSummary_eq_some_iff metric _).mp hc
  exact ⟨hB, hC, vB, vC, hvB, hvC, rfl⟩

theorem finalHorizonComparison_budgets (metric : ClassificationMetric)
    (b : Experiment s designB gridB) (c : Experiment s designC gridC)
    {result : BestComparison rB dB kB rC dC kC}
    (hs : finalHorizonComparison metric b c = some result) :
    result.baseline.unit = uB ∧ result.candidate.unit = uC ∧ uB = uC ∧
      ∀ ib ic, (result.baseline.endpoints ib).budget = designB.horizon ∧
        (result.candidate.endpoints ic).budget = designC.horizon ∧
        (result.baseline.endpoints ib).budget = (result.candidate.endpoints ic).budget := by
  obtain ⟨hb, hu, hh, hrB, hrC, haB, haC⟩ := (finalHorizonComparison_eq_some_iff _ _ _ _).mp hs
  obtain ⟨hB, hC, vB, vC, _, _, rfl⟩ := bestComparison_computed _ _ _ hb
  refine ⟨rfl, rfl, hu, fun ib ic => ?_⟩
  have eb := (final_report_budget_eq_horizon_iff b hB hrB metric ib).mpr haB
  have ec := (final_report_budget_eq_horizon_iff c hC hrC metric ic).mpr haC
  exact ⟨eb, ec, eb.trans (hh.trans ec.symm)⟩

end Comparisons

section SameBudget

variable {n classes k rB dB rC dC : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {gridB : ParameterGrid rB dB} {gridC : ParameterGrid rC dC}

/-- Successful computed comparison, with a negative computed difference, gives
improvement at every pair of tied minimizing cells' actual selected predictions. -/
theorem sameBudgetComparison_observed (metric : ClassificationMetric)
    (b : Experiment s design gridB) (c : Experiment s design gridC)
    {result : BestComparison rB dB k rC dC k}
    (hs : sameBudgetComparison metric b c = some result) (hn : result.difference < 0) :
    result.baseline.witnesses.Nonempty ∧ result.candidate.witnesses.Nonempty ∧
      result.baseline.unit = unit ∧ result.candidate.unit = unit ∧
      ∀ ib ∈ result.baseline.witnesses, ∀ ic ∈ result.candidate.witnesses,
        let rb := result.baseline.endpoints ib
        let rc := result.candidate.endpoints ic
        selectIndex design.rule (b.curves ib.1 ib.2) = some rb.checkpoint ∧
        selectIndex design.rule (c.curves ic.1 ic.2) = some rc.checkpoint ∧
        rb.checkpoint ∈ design.plan.eligible ∧ rc.checkpoint ∈ design.plan.eligible ∧
        rb.budget = design.plan.budget rb.checkpoint ∧
        rc.budget = design.plan.budget rc.checkpoint ∧ rb.budget = rc.budget ∧
        rb.reportedMetric = metric ∧ rc.reportedMetric = metric ∧
        rb.rate = (checkedCounts s ((b.curves ib.1 ib.2).predictions rb.checkpoint)).rate metric ∧
        rc.rate = (checkedCounts s ((c.curves ic.1 ic.2).predictions rc.checkpoint)).rate metric ∧
        ObservedImprovement metric s ((b.curves ib.1 ib.2).predictions rb.checkpoint)
          ((c.curves ic.1 ic.2).predictions rc.checkpoint) := by
  obtain ⟨hbest, hequal⟩ := (sameBudgetComparison_eq_some_iff _ _ _ _).mp hs
  obtain ⟨hB, hC, vB, vC, hvB, hvC, rfl⟩ := bestComparison_computed _ _ _ hbest
  refine ⟨b.summary_witnesses_nonempty metric hB hvB,
    c.summary_witnesses_nonempty metric hC hvC, rfl, rfl, ?_⟩
  intro ib hib ic hic
  have eb := (endpoint_eq_some_iff _ _ _ _).mp (b.report_is_endpoint hB metric ib)
  have ec := (endpoint_eq_some_iff _ _ _ _).mp (c.report_is_endpoint hC metric ic)
  exact ⟨eb.1, ec.1, b.checkpoint_eligible hB _ _, c.checkpoint_eligible hC _ _,
    eb.2.1, ec.2.1, hequal ib hib ic hic, eb.2.2.1, ec.2.2.1, eb.2.2.2, ec.2.2.2,
    (best_difference_observed_iff metric b c hB hC hvB hvC hib hic).mp hn⟩

end SameBudget

/-- Stores the originating data and the nonempty selection domain. Derived
reports and rates below are computed, not freely supplied fields. -/
structure ExperimentContext {n classes : ℕ} (s : EvaluationSet n classes)
    (k rates decays : ℕ) where
  unit : BudgetUnit
  design : Design unit k
  grid : ParameterGrid rates decays
  experiment : Experiment s design grid
  eligible_nonempty : design.plan.eligible.Nonempty

namespace ExperimentContext

variable {n classes k rates decays : ℕ} {s : EvaluationSet n classes}

def surface (x : ExperimentContext s k rates decays) : Surface s x.grid :=
  x.experiment.surface x.eligible_nonempty

def report (x : ExperimentContext s k rates decays) (metric : ClassificationMetric)
    (cell : Fin rates × Fin decays) : EndpointReport k :=
  x.experiment.report x.eligible_nonempty metric cell

theorem report_endpoint (x : ExperimentContext s k rates decays) (metric : ClassificationMetric)
    (cell : Fin rates × Fin decays) :
    endpoint x.design.rule metric (x.experiment.curves cell.1 cell.2) =
      some (x.report metric cell) :=
  x.experiment.report_is_endpoint x.eligible_nonempty metric cell

theorem report_rate (x : ExperimentContext s k rates decays) (metric : ClassificationMetric)
    (cell : Fin rates × Fin decays) :
    (x.report metric cell).rate = x.surface.rate metric cell.1 cell.2 := rfl

end ExperimentContext

section Context

variable {n classes k rates decays : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {grid : ParameterGrid rates decays}

def experimentContext (e : Experiment s design grid) (h : design.plan.eligible.Nonempty) :
    ExperimentContext s k rates decays := ⟨unit, design, grid, e, h⟩

theorem experimentContext_preserves (e : Experiment s design grid)
    (h : design.plan.eligible.Nonempty) (metric : ClassificationMetric)
    (cell : Fin rates × Fin decays) :
    (experimentContext e h).design = design ∧ (experimentContext e h).grid = grid ∧
      (experimentContext e h).experiment = e ∧
      (experimentContext e h).experiment.method = e.method ∧
      (experimentContext e h).experiment.coefficientConvention = e.coefficientConvention ∧
      (experimentContext e h).report metric cell = e.report h metric cell :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def effectiveCoefficientAt (e : Experiment s design grid) (d : Fin decays)
    (batches period : ℝ) (hb : 0 < batches) (hp : 0 < period) : EffectiveCoefficient :=
  effectiveCoefficient e.coefficientConvention (grid.decay d) batches period hb hp

theorem effectiveCoefficientAt_eq (e : Experiment s design grid) (d : Fin decays)
    (batches period : ℝ) (hb : 0 < batches) (hp : 0 < period) :
    effectiveCoefficientAt e d batches period hb hp =
      effectiveCoefficient e.coefficientConvention (grid.decay d) batches period hb hp := rfl

theorem effectiveCoefficientAt_normalized (e : Experiment s design grid) (d : Fin decays)
    (batches period : ℝ) (hb : 0 < batches) (hp : 0 < period)
    (hc : e.coefficientConvention = .normalizedDecay) :
    effectiveCoefficientAt e d batches period hb hp =
      .decoupledDecay (sourceNormalizedDecay (grid.decay d) batches period) := by
  simp [effectiveCoefficientAt, hc, effectiveCoefficient]

theorem effectiveCoefficientAt_l2 (e : Experiment s design grid) (d : Fin decays)
    (batches period : ℝ) (hb : 0 < batches) (hp : 0 < period)
    (hc : e.coefficientConvention = .l2) :
    effectiveCoefficientAt e d batches period hb hp = .l2Penalty (grid.decay d) := by
  simp [effectiveCoefficientAt, hc, effectiveCoefficient]

theorem effectiveCoefficientAt_raw (e : Experiment s design grid) (d : Fin decays)
    (batches period : ℝ) (hb : 0 < batches) (hp : 0 < period)
    (hc : e.coefficientConvention = .rawDecay) :
    effectiveCoefficientAt e d batches period hb hp = .decoupledDecay (grid.decay d) := by
  simp [effectiveCoefficientAt, hc, effectiveCoefficient]

end Context

structure LearningRateSliceReport {n classes : ℕ} (s : EvaluationSet n classes)
    (k rates decays : ℕ) where
  origin : ExperimentContext s k rates decays
  metric : ClassificationMetric
  decayIndex : Fin decays

structure DecaySliceReport {n classes : ℕ} (s : EvaluationSet n classes)
    (k rates decays : ℕ) where
  origin : ExperimentContext s k rates decays
  metric : ClassificationMetric
  learningRateIndex : Fin rates

structure CoordinateReport {n classes : ℕ} (s : EvaluationSet n classes)
    (k rates decays : ℕ) where
  origin : ExperimentContext s k rates decays
  metric : ClassificationMetric
  originalRate : Fin rates
  alternativeRate : Fin rates
  originalDecay : Fin decays
  alternativeDecay : Fin decays

namespace LearningRateSliceReport

variable {n classes k rates decays : ℕ} {s : EvaluationSet n classes}

def witnesses (q : LearningRateSliceReport s k rates decays) : Finset (Fin rates) :=
  learningRateMinimizers q.origin.surface q.metric q.decayIndex

def minimum (q : LearningRateSliceReport s k rates decays) : Option ℚ :=
  learningRateMinimum q.origin.surface q.metric q.decayIndex

def reports (q : LearningRateSliceReport s k rates decays) (a : Fin rates) : EndpointReport k :=
  q.origin.report q.metric (a, q.decayIndex)

theorem mem_witnesses_iff (q : LearningRateSliceReport s k rates decays) (a : Fin rates) :
    a ∈ q.witnesses ↔ IsMinimizer Finset.univ (fun i => (q.reports i).rate) a :=
  mem_learningRateMinimizers_iff _ _ _ _

theorem minimum_eq_some_iff (q : LearningRateSliceReport s k rates decays) (v : ℚ) :
    q.minimum = some v ↔ ∃ a ∈ q.witnesses, (q.reports a).rate = v :=
  learningRateMinimum_eq_some_iff _ _ _ _

theorem witnesses_nonempty_iff (q : LearningRateSliceReport s k rates decays) :
    q.witnesses.Nonempty ↔ 0 < rates := learningRateMinimizers_nonempty_iff _ _ _

@[simp] theorem minimum_none_iff (q : LearningRateSliceReport s k rates decays) :
    q.minimum = none ↔ rates = 0 := learningRateMinimum_none_iff _ _ _

theorem reports_endpoint (q : LearningRateSliceReport s k rates decays) (a : Fin rates) :
    endpoint q.origin.design.rule q.metric (q.origin.experiment.curves a q.decayIndex) =
      some (q.reports a) := by
  exact q.origin.report_endpoint q.metric (a, q.decayIndex)

end LearningRateSliceReport

namespace DecaySliceReport

variable {n classes k rates decays : ℕ} {s : EvaluationSet n classes}

def witnesses (q : DecaySliceReport s k rates decays) : Finset (Fin decays) :=
  q.origin.surface.sliceMinimizers q.metric q.learningRateIndex

def minimum (q : DecaySliceReport s k rates decays) : Option ℚ :=
  q.origin.surface.sliceMinimum q.metric q.learningRateIndex

def reports (q : DecaySliceReport s k rates decays) (d : Fin decays) : EndpointReport k :=
  q.origin.report q.metric (q.learningRateIndex, d)

theorem mem_witnesses_iff (q : DecaySliceReport s k rates decays) (d : Fin decays) :
    d ∈ q.witnesses ↔ IsMinimizer Finset.univ (fun i => (q.reports i).rate) d :=
  Surface.mem_sliceMinimizers_iff _ _ _ _

theorem minimum_eq_some_iff (q : DecaySliceReport s k rates decays) (v : ℚ) :
    q.minimum = some v ↔ ∃ d ∈ q.witnesses, (q.reports d).rate = v :=
  Surface.sliceMinimum_eq_some_iff _ _ _ _

theorem minimum_empty (q : DecaySliceReport s k rates 0) : q.minimum = none :=
  Surface.sliceMinimum_empty_decays _ _ _

theorem witnesses_nonempty_iff (q : DecaySliceReport s k rates decays) :
    q.witnesses.Nonempty ↔ 0 < decays := Surface.sliceMinimizers_nonempty_iff _ _ _

theorem reports_endpoint (q : DecaySliceReport s k rates decays) (d : Fin decays) :
    endpoint q.origin.design.rule q.metric (q.origin.experiment.curves q.learningRateIndex d) =
      some (q.reports d) := by
  exact q.origin.report_endpoint q.metric (q.learningRateIndex, d)

end DecaySliceReport

namespace CoordinateReport

variable {n classes k rates decays : ℕ} {s : EvaluationSet n classes}

def values (q : CoordinateReport s k rates decays) : CoordinateRates :=
  coordinateRates q.origin.surface q.metric q.originalRate q.alternativeRate
    q.originalDecay q.alternativeDecay

def reports (q : CoordinateReport s k rates decays) :
    EndpointReport k × EndpointReport k × EndpointReport k × EndpointReport k :=
  (q.origin.report q.metric (q.originalRate, q.originalDecay),
   q.origin.report q.metric (q.alternativeRate, q.originalDecay),
   q.origin.report q.metric (q.originalRate, q.alternativeDecay),
   q.origin.report q.metric (q.alternativeRate, q.alternativeDecay))

theorem rates_reports (q : CoordinateReport s k rates decays) :
    q.values = ⟨q.reports.1.rate, q.reports.2.1.rate,
      q.reports.2.2.1.rate, q.reports.2.2.2.rate⟩ := rfl

theorem orderCheck_iff (q : CoordinateReport s k rates decays) :
    q.values.orderCheck = true ↔ q.reports.1.rate < q.reports.2.1.rate ∧
      q.reports.1.rate < q.reports.2.2.1.rate ∧ q.reports.2.2.2.rate < q.reports.1.rate :=
  coordinate_orderCheck_iff _ _ _ _ _ _

end CoordinateReport

section Wrappers

variable {n classes k rates decays : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {grid : ParameterGrid rates decays}

def learningRateSliceReport (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (metric : ClassificationMetric) (d : Fin decays) : LearningRateSliceReport s k rates decays :=
  ⟨experimentContext e h, metric, d⟩

def decaySliceReport (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (metric : ClassificationMetric) (a : Fin rates) : DecaySliceReport s k rates decays :=
  ⟨experimentContext e h, metric, a⟩

def coordinateReport (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (metric : ClassificationMetric) (a₀ a₁ : Fin rates) (d₀ d₁ : Fin decays) :
    CoordinateReport s k rates decays :=
  ⟨experimentContext e h, metric, a₀, a₁, d₀, d₁⟩

theorem learningRateSliceReport_preserves (e : Experiment s design grid)
    (h : design.plan.eligible.Nonempty) (metric : ClassificationMetric) (d : Fin decays) :
    (learningRateSliceReport e h metric d).origin = experimentContext e h ∧
      (learningRateSliceReport e h metric d).reports = fun a => e.report h metric (a, d) :=
  ⟨rfl, rfl⟩

theorem decaySliceReport_preserves (e : Experiment s design grid)
    (h : design.plan.eligible.Nonempty) (metric : ClassificationMetric) (a : Fin rates) :
    (decaySliceReport e h metric a).origin = experimentContext e h ∧
      (decaySliceReport e h metric a).reports = fun d => e.report h metric (a, d) :=
  ⟨rfl, rfl⟩

theorem coordinateReport_preserves (e : Experiment s design grid)
    (h : design.plan.eligible.Nonempty) (metric : ClassificationMetric)
    (a₀ a₁ : Fin rates) (d₀ d₁ : Fin decays) :
    (coordinateReport e h metric a₀ a₁ d₀ d₁).origin = experimentContext e h ∧
      (coordinateReport e h metric a₀ a₁ d₀ d₁).values =
        coordinateRates (e.surface h) metric a₀ a₁ d₀ d₁ ∧
      (coordinateReport e h metric a₀ a₁ d₀ d₁).reports =
        (e.report h metric (a₀, d₀), e.report h metric (a₁, d₀),
         e.report h metric (a₀, d₁), e.report h metric (a₁, d₁)) := ⟨rfl, rfl, rfl⟩

end Wrappers

/-! These finite examples are synthetic interface checks, not AdamW measurements. -/
namespace Examples

open ExperimentComparisons.Examples (evaluation predictions plan)
open ExperimentDesign.Examples (grid conditions finalDesign bestDesign baseline candidate
  firstBest laterBest emptyGrid noDecays noEligible coordinateExperiment longerDesign)

def cosineDesign : Design .epochs 4 :=
  { finalDesign with conditions := { conditions with schedule := .cosine 4 1 } }

def cosineCandidate : Experiment evaluation cosineDesign (grid 2 3) :=
  ⟨candidate.method, candidate.coefficientConvention, candidate.curves⟩

theorem different_schedules_accepted :
    sameHorizonCheck finalDesign cosineDesign = true ∧
    samePolicyCheck finalDesign cosineDesign = true ∧
    (sameHorizonComparison .top1 baseline cosineCandidate).map (fun r =>
      (r.baseline.design.conditions.schedule, r.candidate.design.conditions.schedule,
       r.difference)) = some (.fixed, .cosine 4 1, -(1 / 4 : ℚ)) ∧
    (samePolicyComparison .top1 baseline cosineCandidate).isSome = true ∧
    (finalHorizonComparison .top1 baseline cosineCandidate).isSome = true := by
  have hh : sameHorizonCheck finalDesign cosineDesign = true := by decide +kernel
  have hp : samePolicyCheck finalDesign cosineDesign = true :=
    (samePolicyCheck_iff _ _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hh, hp, ?_, ?_, ?_⟩
  · rw [sameHorizonComparison_of_check _ _ _ hh]
    decide +kernel
  · rw [samePolicyComparison_of_check _ _ _ hp]
    decide +kernel
  · decide +kernel

theorem final_success_with_all_ties :
    (finalHorizonComparison .top1 baseline candidate).map (fun r =>
      (r.baseline.witnesses, r.candidate.witnesses, r.difference,
       (r.baseline.endpoints (0, 1)).budget, (r.candidate.endpoints (1, 2)).budget)) =
      some ({(0, 1)}, {(0, 1), (1, 2)}, -(1 / 4 : ℚ), 4, 4) := by decide +kernel

def horizon100Design : Design .epochs 4 :=
  ⟨{ plan with eligible := {1, 2} }, 100, by decide, by decide +kernel,
    .finalEligible, conditions⟩

def horizon100Experiment : Experiment evaluation horizon100Design (grid 1 1) :=
  ⟨.adamw, .rawDecay, fun _ _ => ⟨fun _ => predictions 1 0⟩⟩

theorem final_budget_two_horizon100_rejected :
    endpoint horizon100Design.rule .top1 (horizon100Experiment.curves 0 0) =
      some ⟨2, 2, .top1, 1 / 4⟩ ∧ horizonAttained horizon100Design = false ∧
    (sameHorizonComparison .top1 horizon100Experiment horizon100Experiment).isSome = true ∧
    (finalHorizonComparison .top1 horizon100Experiment horizon100Experiment).isNone = true := by
  decide +kernel

def tiedHorizonPlan : CheckpointPlan .epochs 4 where
  budget i := if i = 0 then 1 else 2
  budget_nonneg := by decide +kernel
  budget_monotone := by decide +kernel
  eligible := {1, 2}

def tiedHorizonDesign : Design .epochs 4 :=
  ⟨tiedHorizonPlan, 2, by decide, by decide +kernel, .finalEligible, conditions⟩

def tiedHorizonExperiment : Experiment evaluation tiedHorizonDesign (grid 1 1) :=
  ⟨.sgdw, .rawDecay, fun _ _ => ⟨fun _ => predictions 1 0⟩⟩

theorem tied_chronological_horizon :
    horizonIndices tiedHorizonDesign = {1, 2} ∧ horizonAttained tiedHorizonDesign = true ∧
    endpoint .finalEligible .top1 (tiedHorizonExperiment.curves 0 0) =
      some ⟨2, 2, .top1, 1 / 4⟩ ∧
    endpoint (.earliestBest .top1) .top1 (tiedHorizonExperiment.curves 0 0) =
      some ⟨1, 2, .top1, 1 / 4⟩ ∧
    (finalHorizonComparison .top1 tiedHorizonExperiment tiedHorizonExperiment).isSome = true := by
  decide +kernel

def firstTieDesign : Design .epochs 4 :=
  { tiedHorizonDesign with plan := { tiedHorizonPlan with eligible := {1} } }

def secondTieDesign : Design .epochs 4 :=
  { tiedHorizonDesign with plan := { tiedHorizonPlan with eligible := {2} } }

theorem equal_budgets_do_not_erase_indices :
    (firstTieDesign.plan.eligible.sort (· ≤ ·)).map firstTieDesign.plan.budget = [2] ∧
    (secondTieDesign.plan.eligible.sort (· ≤ ·)).map secondTieDesign.plan.budget = [2] ∧
    eligibleIndices firstTieDesign = [1] ∧ eligibleIndices secondTieDesign = [2] ∧
    sameHorizonCheck firstTieDesign secondTieDesign = true ∧
    samePolicyCheck firstTieDesign secondTieDesign = false := by decide +kernel

def updatesDesign : Design .updates 4 :=
  ⟨⟨plan.budget, plan.budget_nonneg, plan.budget_monotone, plan.eligible⟩,
    4, by decide, finalDesign.checkpoint_le_horizon, .finalEligible, conditions⟩

def updatesCandidate : Experiment evaluation updatesDesign (grid 2 3) :=
  ⟨candidate.method, candidate.coefficientConvention,
    fun a d => ⟨(candidate.curves a d).predictions⟩⟩

theorem unit_horizon_rule_rejected :
    sameHorizonCheck finalDesign updatesDesign = false ∧
    sameHorizonCheck finalDesign longerDesign = false ∧
    samePolicyCheck finalDesign bestDesign = false ∧
    samePolicyCheck finalDesign updatesDesign = false ∧
    (sameHorizonComparison .top1 baseline updatesCandidate).isNone = true ∧
    (samePolicyComparison .top1 baseline firstBest).isNone = true ∧
    (finalHorizonComparison .top1 baseline updatesCandidate).isNone = true ∧
    (finalHorizonComparison .top1 firstBest laterBest).isNone = true := by decide +kernel

def differentBudgetsPlan : CheckpointPlan .epochs 4 where
  budget i := if i = 0 then 1 else if i = 3 then 4 else 3
  budget_nonneg := by decide +kernel
  budget_monotone := by decide +kernel
  eligible := Finset.univ

def differentBudgetsDesign : Design .epochs 4 :=
  ⟨differentBudgetsPlan, 4, by decide, by decide +kernel, .finalEligible, conditions⟩

theorem complete_budget_list_checked :
    sameHorizonCheck finalDesign differentBudgetsDesign = true ∧
    eligibleIndices finalDesign = eligibleIndices differentBudgetsDesign ∧
    finalDesign.rule = differentBudgetsDesign.rule ∧
    orderedBudgets finalDesign = [1, 2, 2, 4] ∧
    orderedBudgets differentBudgetsDesign = [1, 3, 3, 4] ∧
    samePolicyCheck finalDesign differentBudgetsDesign = false := by
  refine ⟨by decide +kernel, rfl, rfl, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem eligible_order_is_chronological :
    eligibleIndices tiedHorizonDesign = [1, 2] ∧
    eligibleIndices ({ tiedHorizonDesign with
      plan := { tiedHorizonPlan with eligible := {2, 1} } } : Design .epochs 4) = [1, 2] := by
  have hs : ({1, 2} : Finset (Fin 4)).sort (· ≤ ·) = [1, 2] := by
    rw [Finset.sort_insert (s := {2}) (r := fun a b : Fin 4 => a ≤ b)
      (a := 1) (by decide +kernel) (by decide +kernel), Finset.sort_singleton]
  have he : ({2, 1} : Finset (Fin 4)) = {1, 2} := by decide +kernel
  change (({1, 2} : Finset (Fin 4)).sort (· ≤ ·)).map Fin.val = [1, 2] ∧
    (({2, 1} : Finset (Fin 4)).sort (· ≤ ·)).map Fin.val = [1, 2]
  rw [he, hs]
  exact ⟨rfl, rfl⟩

def singlePlan : CheckpointPlan .epochs 1 :=
  ⟨fun _ => 4, by decide, by decide, Finset.univ⟩

def singleDesign : Design .epochs 1 :=
  ⟨singlePlan, 4, by decide, by decide, .finalEligible, conditions⟩

def singleCandidate : Experiment evaluation singleDesign (grid 1 1) :=
  ⟨.sgd, .l2, fun _ _ => ⟨fun _ => predictions 1 0⟩⟩

theorem different_checkpoint_counts :
    (finalHorizonComparison .top1 baseline singleCandidate).isSome = true ∧
    samePolicyCheck finalDesign singleDesign = false ∧
    (samePolicyComparison .top1 baseline singleCandidate).isNone = true := by decide +kernel

theorem same_horizon_and_policy_different_selected_budgets :
    (sameHorizonComparison .top1 firstBest laterBest).map (fun r =>
      ((r.baseline.endpoints (0, 0)).budget, (r.candidate.endpoints (0, 0)).budget,
        r.baseline.design.horizon, r.candidate.design.horizon)) = some (1, 2, 4, 4) ∧
    (samePolicyComparison .top1 firstBest laterBest).isSome = true ∧
    (sameBudgetComparison .top1 firstBest laterBest).isNone = true := by
  have hh : sameHorizonCheck bestDesign bestDesign = true := by decide +kernel
  have hp : samePolicyCheck bestDesign bestDesign = true :=
    (samePolicyCheck_iff _ _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [sameHorizonComparison_of_check _ _ _ hh, samePolicyComparison_of_check _ _ _ hp]
  exact ⟨ExperimentDesign.Examples.same_horizon_different_selected_budgets.1,
    by decide +kernel, ExperimentDesign.Examples.same_horizon_different_selected_budgets.2⟩

theorem attained_horizon_does_not_supply_minimum :
    finalHorizonCheck finalDesign finalDesign = true ∧
    (finalHorizonComparison .top1 emptyGrid candidate).isNone = true ∧
    (finalHorizonComparison .top1 baseline noDecays).isNone = true ∧
    (sameHorizonComparison .top1 emptyGrid candidate).isNone = true ∧
    (samePolicyComparison .top1 baseline noDecays).isNone = true ∧
    (finalHorizonComparison .top1 noEligible noEligible).isNone = true ∧
    horizonAttained ExperimentDesign.Examples.emptyDesign = false := by decide +kernel

theorem slice_coordinate_context :
    let q := coordinateReport coordinateExperiment (by decide) .top1 0 1 0 1
    q.origin.experiment.method = .adam ∧ q.values.differences = (1 / 4, 1 / 4, -(1 / 4)) ∧
    q.values.orderCheck = true ∧ q.reports.1.checkpoint = 3 ∧
    q.reports.2.2.2.budget = 4 ∧
    (learningRateSliceReport coordinateExperiment (by decide) .top1 1).witnesses = {1} ∧
    (decaySliceReport coordinateExperiment (by decide) .top1 1).minimum = some (1 / 4) := by
  decide +kernel

theorem empty_slices :
    (learningRateSliceReport emptyGrid (by decide) .top1 0).minimum = none ∧
    (decaySliceReport noDecays (by decide) .top1 0).minimum = none := by decide +kernel

theorem declared_normalized_coordinate :
    effectiveCoefficientAt candidate 1 2 1 (by norm_num) (by norm_num) =
      .decoupledDecay ((1 / 1000 : ℝ) / Real.sqrt 2) := by
  simp [effectiveCoefficientAt, candidate, grid, effectiveCoefficient, sourceNormalizedDecay]

theorem computed_success_observed :
    ∃ result, sameBudgetComparison .top1 baseline candidate = some result ∧
      result.difference < 0 ∧ result.baseline.witnesses.Nonempty ∧
      result.candidate.witnesses.Nonempty ∧
      ∀ ib ∈ result.baseline.witnesses, ∀ ic ∈ result.candidate.witnesses,
        ObservedImprovement .top1 evaluation
          ((baseline.curves ib.1 ib.2).predictions (result.baseline.endpoints ib).checkpoint)
          ((candidate.curves ic.1 ic.2).predictions (result.candidate.endpoints ic).checkpoint) := by
  have hb : (baseline.surface (by decide)).gridMinimum .top1 = some (1 / 2) := by decide +kernel
  have hc : (candidate.surface (by decide)).gridMinimum .top1 = some (1 / 4) := by decide +kernel
  have hs := sameBudgetComparison_final_at .top1 baseline candidate (by decide) rfl hb hc
  have hn : (compareSummaries (baseline.summaryAt (by decide) .top1 (1 / 2))
    (candidate.summaryAt (by decide) .top1 (1 / 4))).difference < 0 := by decide +kernel
  obtain ⟨hB, hC, _, _, hp⟩ := sameBudgetComparison_observed .top1 baseline candidate hs hn
  refine ⟨_, hs, hn, hB, hC, ?_⟩
  intro ib hib ic hic
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ho⟩ := hp ib hib ic hic
  exact ho

end Examples

end AdamW.ExperimentEndpoints
