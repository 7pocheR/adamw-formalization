import AdamW.ExperimentComparisons
import AdamW.Optimizer

/-! Finite endpoints computed from complete curves and declared experimental designs.
Declarations and completion statuses are not assertions of execution. -/

namespace AdamW.ExperimentDesign

open ExperimentComparisons

inductive EndpointRule where
  | finalEligible
  | earliestBest (selectionMetric : ClassificationMetric)
  deriving DecidableEq, Repr

def lastIndex {k : ℕ} (indices : Finset (Fin k)) : Option (Fin k) :=
  if h : indices.Nonempty then some (indices.max' h) else none

theorem lastIndex_eq_some_iff {k : ℕ} (indices : Finset (Fin k)) (i : Fin k) :
    lastIndex indices = some i ↔ i ∈ indices ∧ ∀ j ∈ indices, j ≤ i := by
  by_cases h : indices.Nonempty
  · simp only [lastIndex, dite_eq_left h, Option.some.injEq]
    constructor
    · intro hi
      subst i
      exact ⟨Finset.max'_mem _ _, fun j hj => Finset.le_max' _ j hj⟩
    · rintro ⟨hi, hm⟩
      exact le_antisymm (hm _ (Finset.max'_mem _ _)) (Finset.le_max' _ i hi)
  · simp only [lastIndex, dite_eq_right h, reduceCtorEq, false_iff, not_and]
    exact fun hi => False.elim (h ⟨i, hi⟩)

@[simp] theorem lastIndex_eq_none_iff {k : ℕ} (indices : Finset (Fin k)) :
    lastIndex indices = none ↔ indices = ∅ := by
  simp [lastIndex, Finset.not_nonempty_iff_eq_empty]

section Selection

variable {n classes k : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {plan : CheckpointPlan unit k}

def selectIndex (rule : EndpointRule) (curve : Curve s plan) : Option (Fin k) :=
  match rule with
  | .finalEligible => lastIndex plan.eligible
  | .earliestBest metric => curve.selectedCheckpoint metric

@[simp] theorem selectIndex_none_iff (rule : EndpointRule) (curve : Curve s plan) :
    selectIndex rule curve = none ↔ plan.eligible = ∅ := by
  cases rule <;> simp [selectIndex, Curve.selectedCheckpoint_eq_none_iff]

theorem selectIndex_final_iff (curve : Curve s plan) (i : Fin k) :
    selectIndex .finalEligible curve = some i ↔
      i ∈ plan.eligible ∧ ∀ j ∈ plan.eligible, j ≤ i :=
  lastIndex_eq_some_iff _ _

theorem selectIndex_best_iff (curve : Curve s plan) (metric : ClassificationMetric) (i : Fin k) :
    selectIndex (.earliestBest metric) curve = some i ↔
      IsMinimizer plan.eligible (curve.rate metric) i ∧
        ∀ j, IsMinimizer plan.eligible (curve.rate metric) j → i ≤ j :=
  Curve.selectedCheckpoint_eq_some_iff _ _ _

theorem selectIndex_eligible (rule : EndpointRule) (curve : Curve s plan) {i : Fin k}
    (h : selectIndex rule curve = some i) : i ∈ plan.eligible := by
  cases rule with
  | finalEligible => exact ((selectIndex_final_iff _ _).mp h).1
  | earliestBest metric => exact ((selectIndex_best_iff _ _ _).mp h).1.1

theorem final_budget_maximal (curve : Curve s plan) {i : Fin k}
    (h : selectIndex .finalEligible curve = some i) {j : Fin k} (hj : j ∈ plan.eligible) :
    plan.budget j ≤ plan.budget i :=
  plan.budget_monotone (((selectIndex_final_iff _ _).mp h).2 j hj)

/-- An earlier eligible tie would have been selected instead. -/
theorem best_strict_before (curve : Curve s plan) (metric : ClassificationMetric) {i j : Fin k}
    (h : selectIndex (.earliestBest metric) curve = some i)
    (hj : j ∈ plan.eligible) (hji : j < i) : curve.rate metric i < curve.rate metric j := by
  obtain ⟨hi, first⟩ := (selectIndex_best_iff _ _ _).mp h
  by_contra hn
  have hle := le_of_not_gt hn
  have hm : IsMinimizer plan.eligible (curve.rate metric) j :=
    ⟨hj, fun t ht => le_trans hle (hi.2 t ht)⟩
  exact (not_le_of_gt hji) (first j hm)

def chosenIndex (rule : EndpointRule) (curve : Curve s plan) (h : plan.eligible.Nonempty) :
    Fin k :=
  (selectIndex rule curve).get (by
    apply Option.isSome_iff_ne_none.mpr
    intro he
    exact h.ne_empty ((selectIndex_none_iff _ _).mp he))

theorem selectIndex_chosen (rule : EndpointRule) (curve : Curve s plan)
    (h : plan.eligible.Nonempty) : selectIndex rule curve = some (chosenIndex rule curve h) :=
  (Option.some_get _).symm

theorem chosenIndex_eligible (rule : EndpointRule) (curve : Curve s plan)
    (h : plan.eligible.Nonempty) : chosenIndex rule curve h ∈ plan.eligible :=
  selectIndex_eligible _ _ (selectIndex_chosen _ _ _)

structure EndpointReport (k : ℕ) where
  checkpoint : Fin k
  budget : ℚ
  reportedMetric : ClassificationMetric
  rate : ℚ
  deriving DecidableEq, Repr

def reportAt (curve : Curve s plan) (metric : ClassificationMetric) (i : Fin k) : EndpointReport k :=
  ⟨i, plan.budget i, metric, curve.rate metric i⟩

def endpoint (rule : EndpointRule) (metric : ClassificationMetric) (curve : Curve s plan) :
    Option (EndpointReport k) :=
  (selectIndex rule curve).map (reportAt curve metric)

theorem endpoint_at (rule : EndpointRule) (metric : ClassificationMetric) (curve : Curve s plan)
    {i : Fin k} (h : selectIndex rule curve = some i) :
    endpoint rule metric curve = some (reportAt curve metric i) := by
  simp [endpoint, h]

theorem endpoint_eq_some_iff (rule : EndpointRule) (metric : ClassificationMetric)
    (curve : Curve s plan) (result : EndpointReport k) :
    endpoint rule metric curve = some result ↔
      selectIndex rule curve = some result.checkpoint ∧
        result.budget = plan.budget result.checkpoint ∧ result.reportedMetric = metric ∧
        result.rate = (checkedCounts s (curve.predictions result.checkpoint)).rate metric := by
  cases hs : selectIndex rule curve with
  | none => simp [endpoint, hs]
  | some i =>
    cases result
    simp [endpoint, hs, reportAt, Curve.rate, EndpointReport.mk.injEq, eq_comm]
    intro he
    subst he
    rfl

@[simp] theorem endpoint_none_iff (rule : EndpointRule) (metric : ClassificationMetric)
    (curve : Curve s plan) : endpoint rule metric curve = none ↔ plan.eligible = ∅ := by
  simp [endpoint]

end Selection

inductive Method where
  | adam | adamw | adamwr | sgd | sgdw | sgdwr
  deriving DecidableEq, Repr

inductive CoefficientConvention where
  | l2 | rawDecay | normalizedDecay
  deriving DecidableEq, Repr

/-- A declaration of intended scheduling inputs, not a source execution theorem. -/
inductive ScheduleDeclaration where
  | fixed
  | stepDrop (epochs : List ℚ) (factor : ℚ)
  | cosine (initialPeriod periodMultiplier : ℚ)
  deriving DecidableEq, Repr

structure DeclaredConditions where
  depth : ℕ
  residualBranches : ℕ
  firstBlockWidth : ℕ
  trainingExamples : ℕ
  batchSize : ℕ
  evaluationCrops : ℕ
  forwardShake : Bool
  backwardShake : Bool
  shakeImage : Bool
  schedule : ScheduleDeclaration
  deriving DecidableEq, Repr

structure Design (unit : BudgetUnit) (k : ℕ) where
  plan : CheckpointPlan unit k
  horizon : ℚ
  horizon_nonneg : 0 ≤ horizon
  checkpoint_le_horizon : ∀ i, plan.budget i ≤ horizon
  rule : EndpointRule
  conditions : DeclaredConditions

/-- The plan, horizon and conditions are shared separately from method and grid. -/
structure Experiment {n classes k rates decays : ℕ} {unit : BudgetUnit}
    (s : EvaluationSet n classes) (design : Design unit k) (grid : ParameterGrid rates decays) where
  method : Method
  coefficientConvention : CoefficientConvention
  curves : Fin rates → Fin decays → Curve s design.plan

namespace Experiment

variable {n classes k rates decays : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {grid : ParameterGrid rates decays}

def ofEntries (method : Method) (convention : CoefficientConvention)
    (entries : (Fin rates × Fin decays × Fin k) → ResultEntry (RankedPredictions n classes))
    (h : complete entries = true) : Experiment s design grid :=
  ⟨method, convention, fun a d => ⟨fun i => extract entries h (a, d, i)⟩⟩

theorem ofEntries_preserves (method : Method) (convention : CoefficientConvention)
    (entries : (Fin rates × Fin decays × Fin k) → ResultEntry (RankedPredictions n classes))
    (h : complete entries = true) (a : Fin rates) (d : Fin decays) (i : Fin k) :
    (entries (a, d, i)).status = .complete ∧ (entries (a, d, i)).payload =
      some (((ofEntries (s := s) (design := design) (grid := grid) method convention entries h).curves
        a d).predictions i) :=
  extract_preserves entries h (a, d, i)

def checkpoint (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (a : Fin rates) (d : Fin decays) : Fin k :=
  chosenIndex design.rule (e.curves a d) h

def surface (e : Experiment s design grid) (h : design.plan.eligible.Nonempty) : Surface s grid :=
  ⟨fun a d => (e.curves a d).predictions (e.checkpoint h a d)⟩

def trySurface (e : Experiment s design grid) : Option (Surface s grid) :=
  if h : design.plan.eligible.Nonempty then some (e.surface h) else none

@[simp] theorem trySurface_none_iff (e : Experiment s design grid) :
    e.trySurface = none ↔ design.plan.eligible = ∅ := by
  simp [trySurface, Finset.not_nonempty_iff_eq_empty]

theorem surface_payload (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (a : Fin rates) (d : Fin decays) :
    (e.surface h).predictions a d = (e.curves a d).predictions (e.checkpoint h a d) := rfl

theorem selectedEntry_preserves (method : Method) (convention : CoefficientConvention)
    (entries : (Fin rates × Fin decays × Fin k) → ResultEntry (RankedPredictions n classes))
    (hc : complete entries = true) (h : design.plan.eligible.Nonempty)
    (a : Fin rates) (d : Fin decays) :
    let e := ofEntries (s := s) (design := design) (grid := grid) method convention entries hc
    (entries (a, d, e.checkpoint h a d)).status = .complete ∧
      (entries (a, d, e.checkpoint h a d)).payload = some ((e.surface h).predictions a d) :=
  ofEntries_preserves (s := s) (design := design) (grid := grid) method convention entries hc a d _

theorem checkpoint_eligible (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (a : Fin rates) (d : Fin decays) : e.checkpoint h a d ∈ design.plan.eligible :=
  chosenIndex_eligible _ _ _

theorem checkpoint_selected (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (a : Fin rates) (d : Fin decays) :
    selectIndex design.rule (e.curves a d) = some (e.checkpoint h a d) :=
  selectIndex_chosen _ _ _

def report (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (metric : ClassificationMetric) (cell : Fin rates × Fin decays) : EndpointReport k :=
  reportAt (e.curves cell.1 cell.2) metric (e.checkpoint h cell.1 cell.2)

theorem report_is_endpoint (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (metric : ClassificationMetric) (cell : Fin rates × Fin decays) :
    endpoint design.rule metric (e.curves cell.1 cell.2) = some (e.report h metric cell) :=
  endpoint_at _ _ _ (e.checkpoint_selected h _ _)

theorem report_rate (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (metric : ClassificationMetric) (cell : Fin rates × Fin decays) :
    (e.report h metric cell).rate = (e.surface h).rate metric cell.1 cell.2 := rfl

theorem report_budget_le_horizon (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (metric : ClassificationMetric) (cell : Fin rates × Fin decays) :
    (e.report h metric cell).budget ≤ design.horizon :=
  design.checkpoint_le_horizon _

end Experiment

section GridMinimum

variable {n classes rates decays : ℕ} {s : EvaluationSet n classes}
  {grid : ParameterGrid rates decays}

theorem gridMinimum_rate (surface : Surface s grid) (metric : ClassificationMetric)
    {v : ℚ} (hv : surface.gridMinimum metric = some v)
    {cell : Fin rates × Fin decays} (hc : cell ∈ surface.gridMinimizers metric) :
    surface.rate metric cell.1 cell.2 = v := by
  obtain ⟨other, ho, he⟩ := (Surface.gridMinimum_eq_some_iff _ _ _).mp hv
  have hcm := (mem_minimizers_iff _ _ _).mp hc
  have hom := (mem_minimizers_iff _ _ _).mp ho
  exact (le_antisymm (hcm.2 other (Finset.mem_univ _))
    (hom.2 cell (Finset.mem_univ _))).trans he

theorem gridMinimum_witness_iff (surface : Surface s grid) (metric : ClassificationMetric)
    {v : ℚ} (hv : surface.gridMinimum metric = some v) (cell : Fin rates × Fin decays) :
    cell ∈ surface.gridMinimizers metric ↔ surface.rate metric cell.1 cell.2 = v := by
  constructor
  · exact gridMinimum_rate _ _ hv
  · intro hc
    obtain ⟨other, ho, he⟩ := (Surface.gridMinimum_eq_some_iff _ _ _).mp hv
    exact minimizer_tie _ _ ho (Finset.mem_univ _) (hc.trans he.symm)

end GridMinimum

/-- Contains the actual declared grid and design, and reports for all grid cells. -/
structure BestSummary (rates decays checkpoints : ℕ) where
  unit : BudgetUnit
  design : Design unit checkpoints
  grid : ParameterGrid rates decays
  method : Method
  coefficientConvention : CoefficientConvention
  reportedMetric : ClassificationMetric
  minimumRate : ℚ
  witnesses : Finset (Fin rates × Fin decays)
  endpoints : (Fin rates × Fin decays) → EndpointReport checkpoints

namespace Experiment

variable {n classes k rates decays : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {grid : ParameterGrid rates decays}

def summaryAt (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (metric : ClassificationMetric) (v : ℚ) : BestSummary rates decays k :=
  ⟨unit, design, grid, e.method, e.coefficientConvention, metric, v,
    (e.surface h).gridMinimizers metric, e.report h metric⟩

def bestSummary (e : Experiment s design grid) (metric : ClassificationMetric) :
    Option (BestSummary rates decays k) :=
  if h : design.plan.eligible.Nonempty then
    ((e.surface h).gridMinimum metric).map (e.summaryAt h metric)
  else none

theorem bestSummary_at (e : Experiment s design grid) (metric : ClassificationMetric)
    (h : design.plan.eligible.Nonempty) {v : ℚ}
    (hv : (e.surface h).gridMinimum metric = some v) :
    e.bestSummary metric = some (e.summaryAt h metric v) := by
  simp [bestSummary, h, hv]

theorem bestSummary_eq_some_iff (e : Experiment s design grid) (metric : ClassificationMetric)
    (result : BestSummary rates decays k) :
    e.bestSummary metric = some result ↔
      ∃ (h : design.plan.eligible.Nonempty) (v : ℚ),
        (e.surface h).gridMinimum metric = some v ∧ e.summaryAt h metric v = result := by
  by_cases h : design.plan.eligible.Nonempty
  · simp [bestSummary, h, Option.map_eq_some_iff]
  · simp [bestSummary, h]

@[simp] theorem bestSummary_none_iff (e : Experiment s design grid) (metric : ClassificationMetric) :
    e.bestSummary metric = none ↔ design.plan.eligible = ∅ ∨
      (Finset.univ : Finset (Fin rates × Fin decays)) = ∅ := by
  by_cases h : design.plan.eligible.Nonempty
  · simp [bestSummary, h, h.ne_empty, Surface.gridMinimum]
  · simp [bestSummary, Finset.not_nonempty_iff_eq_empty.mp h]

theorem summary_witness_rate (e : Experiment s design grid) (metric : ClassificationMetric)
    (h : design.plan.eligible.Nonempty) {v : ℚ}
    (hv : (e.surface h).gridMinimum metric = some v) (cell : Fin rates × Fin decays) :
    cell ∈ (e.summaryAt h metric v).witnesses ↔
      ((e.summaryAt h metric v).endpoints cell).rate = v :=
  gridMinimum_witness_iff _ _ hv _

theorem summary_witnesses_nonempty (e : Experiment s design grid) (metric : ClassificationMetric)
    (h : design.plan.eligible.Nonempty) {v : ℚ}
    (hv : (e.surface h).gridMinimum metric = some v) :
    (e.summaryAt h metric v).witnesses.Nonempty := by
  obtain ⟨cell, hc, _⟩ := (Surface.gridMinimum_eq_some_iff _ _ _).mp hv
  exact ⟨cell, hc⟩

theorem bestSummary_witnesses (e : Experiment s design grid) (metric : ClassificationMetric)
    {result : BestSummary rates decays k} (hs : e.bestSummary metric = some result) :
    result.witnesses.Nonempty ∧ ∀ cell,
      cell ∈ result.witnesses ↔ (result.endpoints cell).rate = result.minimumRate := by
  obtain ⟨h, v, hv, rfl⟩ := (bestSummary_eq_some_iff _ _ _).mp hs
  exact ⟨e.summary_witnesses_nonempty metric h hv, e.summary_witness_rate metric h hv⟩

theorem bestSummary_endpoint (e : Experiment s design grid) (metric : ClassificationMetric)
    {result : BestSummary rates decays k} (hs : e.bestSummary metric = some result)
    (cell : Fin rates × Fin decays) :
    endpoint design.rule metric (e.curves cell.1 cell.2) = some (result.endpoints cell) ∧
      (result.endpoints cell).checkpoint ∈ design.plan.eligible ∧
      (result.endpoints cell).budget ≤ design.horizon := by
  obtain ⟨h, v, hv, rfl⟩ := (bestSummary_eq_some_iff _ _ _).mp hs
  exact ⟨e.report_is_endpoint h metric cell, e.checkpoint_eligible h _ _,
    e.report_budget_le_horizon h metric cell⟩

end Experiment

structure BestComparison (rB dB kB rC dC kC : ℕ) where
  baseline : BestSummary rB dB kB
  candidate : BestSummary rC dC kC
  difference : ℚ
  relative : Option ℚ

def compareSummaries {rB dB kB rC dC kC : ℕ}
    (baseline : BestSummary rB dB kB) (candidate : BestSummary rC dC kC) :
    BestComparison rB dB kB rC dC kC :=
  ⟨baseline, candidate, candidate.minimumRate - baseline.minimumRate,
    if 0 < baseline.minimumRate then
      some (relativeImprovement baseline.minimumRate candidate.minimumRate) else none⟩

section Comparisons

variable {n classes rB dB kB rC dC kC : ℕ} {uB uC : BudgetUnit}
  {s : EvaluationSet n classes} {designB : Design uB kB} {designC : Design uC kC}
  {gridB : ParameterGrid rB dB} {gridC : ParameterGrid rC dC}

def bestComparison (metric : ClassificationMetric)
    (baseline : Experiment s designB gridB) (candidate : Experiment s designC gridC) :
    Option (BestComparison rB dB kB rC dC kC) := do
  let b ← baseline.bestSummary metric
  let c ← candidate.bestSummary metric
  return compareSummaries b c

theorem bestComparison_at (metric : ClassificationMetric)
    (baseline : Experiment s designB gridB) (candidate : Experiment s designC gridC)
    (hB : designB.plan.eligible.Nonempty) (hC : designC.plan.eligible.Nonempty) {b c : ℚ}
    (hb : (baseline.surface hB).gridMinimum metric = some b)
    (hc : (candidate.surface hC).gridMinimum metric = some c) :
    bestComparison metric baseline candidate =
      some (compareSummaries (baseline.summaryAt hB metric b) (candidate.summaryAt hC metric c)) := by
  simp [bestComparison, baseline.bestSummary_at metric hB hb, candidate.bestSummary_at metric hC hc]

theorem bestComparison_eq_some_iff (metric : ClassificationMetric)
    (baseline : Experiment s designB gridB) (candidate : Experiment s designC gridC)
    (result : BestComparison rB dB kB rC dC kC) :
    bestComparison metric baseline candidate = some result ↔
      ∃ b c, baseline.bestSummary metric = some b ∧ candidate.bestSummary metric = some c ∧
        compareSummaries b c = result := by
  simp [bestComparison, Option.bind_eq_some_iff]

@[simp] theorem bestComparison_none_iff (metric : ClassificationMetric)
    (baseline : Experiment s designB gridB) (candidate : Experiment s designC gridC) :
    bestComparison metric baseline candidate = none ↔
      baseline.bestSummary metric = none ∨ candidate.bestSummary metric = none := by
  cases hb : baseline.bestSummary metric <;> cases hc : candidate.bestSummary metric <;>
    simp [bestComparison, hb, hc]

theorem best_difference_observed_iff (metric : ClassificationMetric)
    (baseline : Experiment s designB gridB) (candidate : Experiment s designC gridC)
    (hB : designB.plan.eligible.Nonempty) (hC : designC.plan.eligible.Nonempty) {b c : ℚ}
    (hb : (baseline.surface hB).gridMinimum metric = some b)
    (hc : (candidate.surface hC).gridMinimum metric = some c)
    {ib : Fin rB × Fin dB} {ic : Fin rC × Fin dC}
    (hib : ib ∈ (baseline.surface hB).gridMinimizers metric)
    (hic : ic ∈ (candidate.surface hC).gridMinimizers metric) :
    c - b < 0 ↔ ObservedImprovement metric s
      ((baseline.surface hB).predictions ib.1 ib.2)
      ((candidate.surface hC).predictions ic.1 ic.2) := by
  change c - b < 0 ↔ (candidate.surface hC).rate metric ic.1 ic.2 <
    (baseline.surface hB).rate metric ib.1 ib.2
  rw [gridMinimum_rate _ _ hb hib, gridMinimum_rate _ _ hc hic, sub_neg]

end Comparisons

theorem compareSummaries_relative {rB dB kB rC dC kC : ℕ}
    (b : BestSummary rB dB kB) (c : BestSummary rC dC kC) (x : ℚ) :
    (compareSummaries b c).relative = some x ↔
      0 < b.minimumRate ∧ relativeImprovement b.minimumRate c.minimumRate = x := by
  simp [compareSummaries]

theorem compareSummaries_relative_pos {rB dB kB rC dC kC : ℕ}
    (b : BestSummary rB dB kB) (c : BestSummary rC dC kC) {x : ℚ}
    (hx : (compareSummaries b c).relative = some x) :
    0 < x ↔ c.minimumRate < b.minimumRate := by
  obtain ⟨hb, rfl⟩ := (compareSummaries_relative _ _ _).mp hx
  exact relativeImprovement_pos_iff _ _ hb

/-- All pairs of tied optimum witnesses must have equal selected budgets. -/
def selectedBudgetsEqual {rB dB kB rC dC kC : ℕ}
    (result : BestComparison rB dB kB rC dC kC) : Bool :=
  decide (∀ b ∈ result.baseline.witnesses, ∀ c ∈ result.candidate.witnesses,
    (result.baseline.endpoints b).budget = (result.candidate.endpoints c).budget)

section SameBudget

variable {n classes k rB dB rC dC : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {gridB : ParameterGrid rB dB} {gridC : ParameterGrid rC dC}

/-- A common design is required; method identity and coefficient convention are not shared. -/
def sameBudgetComparison (metric : ClassificationMetric)
    (baseline : Experiment s design gridB) (candidate : Experiment s design gridC) :
    Option (BestComparison rB dB k rC dC k) :=
  (bestComparison metric baseline candidate).filter selectedBudgetsEqual

theorem sameBudgetComparison_eq_some_iff (metric : ClassificationMetric)
    (baseline : Experiment s design gridB) (candidate : Experiment s design gridC)
    (result : BestComparison rB dB k rC dC k) :
    sameBudgetComparison metric baseline candidate = some result ↔
      bestComparison metric baseline candidate = some result ∧
        ∀ b ∈ result.baseline.witnesses, ∀ c ∈ result.candidate.witnesses,
          (result.baseline.endpoints b).budget = (result.candidate.endpoints c).budget := by
  simp [sameBudgetComparison, Option.filter_eq_some_iff, selectedBudgetsEqual]

theorem final_endpoints_equal_budget (baseline : Experiment s design gridB)
    (candidate : Experiment s design gridC) (h : design.plan.eligible.Nonempty)
    (hr : design.rule = .finalEligible) (metric : ClassificationMetric)
    (b : Fin rB × Fin dB) (c : Fin rC × Fin dC) :
    (baseline.report h metric b).budget = (candidate.report h metric c).budget := by
  have hb := baseline.checkpoint_selected h b.1 b.2
  have hc := candidate.checkpoint_selected h c.1 c.2
  simp only [hr, selectIndex] at hb hc
  have hi := Option.some.inj (hb.symm.trans hc)
  change design.plan.budget _ = design.plan.budget _
  rw [hi]

theorem sameBudgetComparison_final_at (metric : ClassificationMetric)
    (baseline : Experiment s design gridB) (candidate : Experiment s design gridC)
    (h : design.plan.eligible.Nonempty) (hr : design.rule = .finalEligible) {b c : ℚ}
    (hb : (baseline.surface h).gridMinimum metric = some b)
    (hc : (candidate.surface h).gridMinimum metric = some c) :
    sameBudgetComparison metric baseline candidate =
      some (compareSummaries (baseline.summaryAt h metric b) (candidate.summaryAt h metric c)) := by
  apply (sameBudgetComparison_eq_some_iff _ _ _ _).mpr
  exact ⟨bestComparison_at _ _ _ _ _ hb hc, fun ib _ ic _ =>
    final_endpoints_equal_budget _ _ h hr metric ib ic⟩

end SameBudget

section LearningRateSlices

variable {n classes rates decays : ℕ} {s : EvaluationSet n classes}
  {grid : ParameterGrid rates decays}

def learningRateMinimizers (surface : Surface s grid) (metric : ClassificationMetric)
    (d : Fin decays) : Finset (Fin rates) :=
  minimizers Finset.univ (fun a => surface.rate metric a d)

def learningRateMinimum (surface : Surface s grid) (metric : ClassificationMetric)
    (d : Fin decays) : Option ℚ :=
  minimumValue Finset.univ (fun a => surface.rate metric a d)

@[simp] theorem mem_learningRateMinimizers_iff (surface : Surface s grid)
    (metric : ClassificationMetric) (d : Fin decays) (a : Fin rates) :
    a ∈ learningRateMinimizers surface metric d ↔
      IsMinimizer Finset.univ (fun a => surface.rate metric a d) a :=
  mem_minimizers_iff _ _ _

theorem learningRateMinimizers_nonempty_iff (surface : Surface s grid)
    (metric : ClassificationMetric) (d : Fin decays) :
    (learningRateMinimizers surface metric d).Nonempty ↔ 0 < rates := by
  rw [learningRateMinimizers, minimizers_nonempty_iff]
  exact ⟨fun ⟨a, _⟩ => lt_of_le_of_lt (Nat.zero_le a.val) a.isLt,
    fun h => ⟨⟨0, h⟩, Finset.mem_univ _⟩⟩

theorem learningRateMinimum_eq_some_iff (surface : Surface s grid)
    (metric : ClassificationMetric) (d : Fin decays) (v : ℚ) :
    learningRateMinimum surface metric d = some v ↔
      ∃ a ∈ learningRateMinimizers surface metric d, surface.rate metric a d = v := by
  exact (minimumValue_eq_some_iff _ _ _).trans (by simp [learningRateMinimizers])

@[simp] theorem learningRateMinimum_none_iff (surface : Surface s grid)
    (metric : ClassificationMetric) (d : Fin decays) :
    learningRateMinimum surface metric d = none ↔ rates = 0 := by
  rw [learningRateMinimum, minimumValue_eq_none_iff]
  constructor
  · intro he
    by_contra hn
    have hi := Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin rates)
    rw [he] at hi
    exact Finset.notMem_empty _ hi
  · intro he
    subst rates
    exact Finset.eq_empty_of_forall_notMem (fun i => Fin.elim0 i)

def learningRateExcess (surface : Surface s grid) (metric : ClassificationMetric)
    (h : 0 < rates) (a : Fin rates) (d : Fin decays) : ℚ :=
  excessError Finset.univ (fun a => surface.rate metric a d) ⟨⟨0, h⟩, Finset.mem_univ _⟩ a

theorem learningRateExcess_nonneg (surface : Surface s grid) (metric : ClassificationMetric)
    (h : 0 < rates) (a : Fin rates) (d : Fin decays) :
    0 ≤ learningRateExcess surface metric h a d :=
  excessError_nonneg _ _ _ (Finset.mem_univ _)

theorem learningRateExcess_zero_iff (surface : Surface s grid) (metric : ClassificationMetric)
    (h : 0 < rates) (a : Fin rates) (d : Fin decays) :
    learningRateExcess surface metric h a d = 0 ↔ a ∈ learningRateMinimizers surface metric d :=
  excessError_eq_zero_iff _ _ _ (Finset.mem_univ _)

structure CoordinateRates where
  original : ℚ
  learningRateOnly : ℚ
  decayOnly : ℚ
  both : ℚ
  deriving DecidableEq, Repr

def coordinateRates (surface : Surface s grid) (metric : ClassificationMetric)
    (a₀ a₁ : Fin rates) (d₀ d₁ : Fin decays) : CoordinateRates :=
  ⟨surface.rate metric a₀ d₀, surface.rate metric a₁ d₀,
    surface.rate metric a₀ d₁, surface.rate metric a₁ d₁⟩

def CoordinateRates.differences (q : CoordinateRates) : ℚ × ℚ × ℚ :=
  (q.learningRateOnly - q.original, q.decayOnly - q.original, q.both - q.original)

def CoordinateRates.orderCheck (q : CoordinateRates) : Bool :=
  decide (q.original < q.learningRateOnly ∧ q.original < q.decayOnly ∧ q.both < q.original)

theorem coordinate_orderCheck_iff (surface : Surface s grid) (metric : ClassificationMetric)
    (a₀ a₁ : Fin rates) (d₀ d₁ : Fin decays) :
    (coordinateRates surface metric a₀ a₁ d₀ d₁).orderCheck = true ↔
      surface.rate metric a₀ d₀ < surface.rate metric a₁ d₀ ∧
      surface.rate metric a₀ d₀ < surface.rate metric a₀ d₁ ∧
      surface.rate metric a₁ d₁ < surface.rate metric a₀ d₀ := by
  dsimp [CoordinateRates.orderCheck, coordinateRates]
  exact ⟨of_decide_eq_true, fun h => decide_eq_true h⟩

end LearningRateSlices

/-- Real-valued output distinguishes a penalty input from a decoupled coefficient. -/
inductive EffectiveCoefficient where
  | l2Penalty (value : ℝ)
  | decoupledDecay (value : ℝ)

noncomputable def effectiveCoefficient (convention : CoefficientConvention) (input : ℚ)
    (batches period : ℝ) (_batches_pos : 0 < batches) (_period_pos : 0 < period) :
    EffectiveCoefficient :=
  match convention with
  | .l2 => .l2Penalty (input : ℝ)
  | .rawDecay => .decoupledDecay (input : ℝ)
  | .normalizedDecay => .decoupledDecay (sourceNormalizedDecay input batches period)

theorem effectiveCoefficient_normalized (input : ℚ) (batches period : ℝ)
    (hb : 0 < batches) (hp : 0 < period) :
    effectiveCoefficient .normalizedDecay input batches period hb hp =
      .decoupledDecay ((input : ℝ) / Real.sqrt (batches * period)) := rfl

theorem normalizedCoefficient_recover_input (input : ℚ) (batches period : ℝ)
    (hb : 0 < batches) (hp : 0 < period) :
    sourceNormalizedDecay input batches period * Real.sqrt (batches * period) = (input : ℝ) := by
  exact div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 (mul_pos hb hp)))

theorem normalizedCoefficient_zero_iff (input : ℚ) (batches period : ℝ)
    (hb : 0 < batches) (hp : 0 < period) :
    sourceNormalizedDecay input batches period = 0 ↔ input = 0 := by
  simp [sourceNormalizedDecay, div_eq_zero_iff,
    ne_of_gt (Real.sqrt_pos.2 (mul_pos hb hp))]

/-! Exact synthetic inputs for interface checks, not empirical AdamW results. -/
namespace Examples

open ExperimentComparisons.Examples (evaluation predictions plan differentMetrics)

def grid (rates decays : ℕ) : ParameterGrid rates decays where
  learningRate a := (a.val + 1 : ℚ) / 100
  decay d := (d.val : ℚ) / 1000
  learningRate_unique := by
    intro a b he
    apply Fin.ext
    have h : (a.val : ℚ) = b.val := by dsimp at he; linarith
    exact_mod_cast h
  decay_unique := by
    intro a b he
    apply Fin.ext
    have h : (a.val : ℚ) = b.val := by dsimp at he; linarith
    exact_mod_cast h

def conditions : DeclaredConditions :=
  ⟨26, 2, 64, 4, 2, 1, true, true, true, .fixed⟩

def finalDesign : Design .epochs 4 :=
  ⟨plan, 4, by decide, by decide, .finalEligible, conditions⟩

def bestDesign : Design .epochs 4 :=
  { finalDesign with rule := .earliestBest .top1 }

def baseline : Experiment evaluation finalDesign (grid 1 2) :=
  ⟨.adam, .l2, fun _ d => ⟨fun _ => predictions (if d = 0 then 3 else 2) 0⟩⟩

def candidate : Experiment evaluation finalDesign (grid 2 3) :=
  ⟨.adamw, .normalizedDecay, fun a d => ⟨fun _ =>
    predictions (if a = 0 then (if d = 0 then 4 else if d = 1 then 1 else 2)
      else (if d = 2 then 1 else 3)) 0⟩⟩

theorem differently_sized_grids :
    (bestComparison .top1 baseline candidate).map (fun r =>
      (r.baseline.minimumRate, r.candidate.minimumRate, r.difference, r.relative)) =
        some ((1 / 2 : ℚ), 1 / 4, -(1 / 4), some (1 / 2)) := by decide +kernel

theorem all_best_witnesses :
    (bestComparison .top1 baseline candidate).map (fun r =>
      (r.baseline.witnesses, r.candidate.witnesses)) = some ({(0, 1)}, {(0, 1), (1, 2)}) := by
  decide +kernel

theorem methods_and_conventions_can_differ :
    (sameBudgetComparison .top1 baseline candidate).map (fun r =>
      (r.baseline.method, r.candidate.method, r.baseline.coefficientConvention,
        r.candidate.coefficientConvention, r.difference)) =
      some (.adam, .adamw, .l2, .normalizedDecay, -(1 / 4)) := by decide +kernel

/-- The common first index is worse for the candidate, although its full-grid minimum is lower. -/
theorem same_index_is_not_best_vs_best :
    (candidate.surface (by decide)).rate .top1 0 0 -
        (baseline.surface (by decide)).rate .top1 0 0 = 1 / 4 ∧
      (bestComparison .top1 baseline candidate).map (·.difference) = some (-(1 / 4)) := by
  decide +kernel

def firstBest : Experiment evaluation bestDesign (grid 1 1) :=
  ⟨.adam, .l2, fun _ _ => differentMetrics⟩

def laterBest : Experiment evaluation bestDesign (grid 1 1) :=
  ⟨.adamw, .rawDecay, fun _ _ => ⟨fun i => predictions (if i = 0 then 3 else 2) 0⟩⟩

theorem top1_selection_does_not_minimize_top5 :
    endpoint (.earliestBest .top1) .top5 differentMetrics = some ⟨0, 1, .top5, 1 / 2⟩ ∧
    endpoint (.earliestBest .top5) .top5 differentMetrics = some ⟨1, 2, .top5, 0⟩ ∧
    endpoint .finalEligible .top5 differentMetrics = some ⟨3, 4, .top5, 1 / 4⟩ := by
  decide +kernel

theorem same_horizon_different_selected_budgets :
    (bestComparison .top1 firstBest laterBest).map (fun r =>
      ((r.baseline.endpoints (0, 0)).budget, (r.candidate.endpoints (0, 0)).budget,
        r.baseline.design.horizon, r.candidate.design.horizon)) = some (1, 2, 4, 4) ∧
    (sameBudgetComparison .top1 firstBest laterBest).isNone = true := by decide +kernel

def longerPlan : CheckpointPlan .epochs 4 where
  budget i := 2 * plan.budget i
  budget_nonneg := by decide +kernel
  budget_monotone := by decide +kernel
  eligible := Finset.univ

def longerDesign : Design .epochs 4 :=
  ⟨longerPlan, 8, by decide, by decide +kernel, .finalEligible, conditions⟩

def longerCandidate : Experiment evaluation longerDesign (grid 2 3) :=
  ⟨candidate.method, candidate.coefficientConvention, fun a d =>
    ⟨(candidate.curves a d).predictions⟩⟩

theorem different_budgets_remain_explicit :
    (bestComparison .top1 baseline longerCandidate).map (fun r =>
      (r.baseline.unit, r.candidate.unit)) = some (.epochs, .epochs) ∧
    (bestComparison .top1 baseline longerCandidate).map (fun r =>
      (r.baseline.design.horizon, r.candidate.design.horizon,
        (r.baseline.endpoints (0, 1)).budget, (r.candidate.endpoints (0, 1)).budget,
        r.difference)) = some (4, 8, 4, 8, -(1 / 4)) := by decide +kernel

def mixedBudgetTies : Experiment evaluation bestDesign (grid 1 2) :=
  ⟨.adamw, .rawDecay, fun _ d =>
    if d = 0 then firstBest.curves 0 0 else laterBest.curves 0 0⟩

theorem all_tied_budgets_are_checked :
    (bestComparison .top1 firstBest mixedBudgetTies).map (fun r =>
      (r.candidate.witnesses, (r.candidate.endpoints (0, 0)).budget,
        (r.candidate.endpoints (0, 1)).budget)) = some ({(0, 0), (0, 1)}, 1, 2) ∧
    (sameBudgetComparison .top1 firstBest mixedBudgetTies).isNone = true := by decide +kernel

def tiedBudgetPlan : CheckpointPlan .epochs 4 := { plan with eligible := {1, 2} }

def tiedBudgetCurve : Curve evaluation tiedBudgetPlan :=
  ⟨fun _ => predictions 1 0⟩

theorem chronological_ties :
    endpoint .finalEligible .top1 tiedBudgetCurve = some ⟨2, 2, .top1, 1 / 4⟩ ∧
    endpoint (.earliestBest .top1) .top1 tiedBudgetCurve = some ⟨1, 2, .top1, 1 / 4⟩ := by
  decide +kernel

def emptyDesign : Design .epochs 4 :=
  { finalDesign with plan := { plan with eligible := ∅ } }

def noEligible : Experiment evaluation emptyDesign (grid 1 1) :=
  ⟨.adam, .l2, fun _ _ => ⟨fun _ => predictions 0 0⟩⟩

def emptyGrid : Experiment evaluation finalDesign (grid 0 2) :=
  ⟨.adam, .l2, fun a => Fin.elim0 a⟩

def noDecays : Experiment evaluation finalDesign (grid 2 0) :=
  ⟨.adam, .l2, fun _ d => Fin.elim0 d⟩

theorem empty_domains_have_no_summary :
    noEligible.trySurface.isNone = true ∧ (noEligible.bestSummary .top1).isNone = true ∧
      (emptyGrid.bestSummary .top1).isNone = true ∧ (noDecays.bestSummary .top1).isNone = true := by
  decide +kernel

def perfect : Experiment evaluation finalDesign (grid 1 1) :=
  ⟨.adamw, .rawDecay, fun _ _ => ⟨fun _ => predictions 0 0⟩⟩

theorem zero_baseline_has_no_relative :
    (bestComparison .top1 perfect candidate).map (fun r => (r.difference, r.relative)) =
      some ((1 / 4 : ℚ), none) := by decide +kernel

def coordinateExperiment : Experiment evaluation finalDesign (grid 2 2) :=
  ⟨.adam, .l2, fun a d => ⟨fun _ =>
    predictions (if a = 0 then (if d = 0 then 2 else 3) else (if d = 0 then 3 else 1)) 0⟩⟩

theorem coordinate_example :
    let q := coordinateRates (coordinateExperiment.surface (by decide)) .top1 0 1 0 1
    q.differences = ((1 / 4 : ℚ), 1 / 4, -(1 / 4)) ∧ q.orderCheck = true := by decide +kernel

theorem learning_rate_direction :
    learningRateMinimizers (coordinateExperiment.surface (by decide)) .top1 0 = {0} ∧
    learningRateMinimizers (coordinateExperiment.surface (by decide)) .top1 1 = {1} ∧
    learningRateMinimum (coordinateExperiment.surface (by decide)) .top1 1 = some (1 / 4) := by
  decide +kernel

/-- Check all declared checkpoints, including those ineligible for selection. -/
def missingEntries : (Fin 1 × Fin 1 × Fin 4) → ResultEntry (RankedPredictions 4 6) :=
  fun cell => if cell.2.2 = 0 then ⟨.complete, none⟩ else ⟨.complete, some (predictions 0 0)⟩

def failedEntries : (Fin 1 × Fin 1 × Fin 4) → ResultEntry (RankedPredictions 4 6) :=
  fun cell => if cell.2.2 = 0 then ⟨.failed, some (predictions 0 0)⟩
    else ⟨.complete, some (predictions 0 0)⟩

theorem missing_and_failed_rejected : complete missingEntries = false ∧ complete failedEntries = false := by
  decide +kernel

theorem missing_ineligible_still_rejected :
    (0 : Fin 4) ∉ tiedBudgetPlan.eligible ∧ complete missingEntries = false := by decide +kernel

/-- A different, smaller declaration can pass; original-domain commitment is external. -/
def reducedEntries : (Fin 1 × Fin 1 × Fin 3) → ResultEntry (RankedPredictions 4 6) :=
  fun cell => missingEntries (cell.1, cell.2.1, ⟨cell.2.2.val + 1, by omega⟩)

theorem reduced_declaration_is_different :
    complete missingEntries = false ∧ complete reducedEntries = true := by decide +kernel

def completeEntries : (Fin 1 × Fin 1 × Fin 4) → ResultEntry (RankedPredictions 4 6) :=
  fun cell => ⟨.complete, some (predictions (if cell.2.2 = 3 then 1 else 2) 0)⟩

def imported : Experiment evaluation finalDesign (grid 1 1) :=
  Experiment.ofEntries .adamw .normalizedDecay completeEntries (by decide +kernel)

theorem complete_import_endpoint :
    endpoint finalDesign.rule .top1 (imported.curves 0 0) = some ⟨3, 4, .top1, 1 / 4⟩ := by
  decide +kernel

theorem normalized_input_is_real :
    effectiveCoefficient .normalizedDecay 1 2 1 (by norm_num) (by norm_num) =
      .decoupledDecay (1 / Real.sqrt 2) := by
  simp [effectiveCoefficient, sourceNormalizedDecay]

end Examples

end AdamW.ExperimentDesign
