import AdamW.Evidence
import Mathlib.Data.Finset.Max

/-!
Exact finite comparisons for the error surfaces and learning curves in Sections 4
and Appendix D. Supplied predictions are data, not evidence that training ran.
All classification rates use `checkedCounts` on one shared `EvaluationSet`.
-/

namespace AdamW.ExperimentComparisons

section FiniteMinimum

variable {ι : Type*}

/-- All minimizers are retained, including every tie. -/
def minimizers (eligible : Finset ι) (score : ι → ℚ) : Finset ι :=
  eligible.filter fun i => ∀ j ∈ eligible, score i ≤ score j

@[simp] theorem mem_minimizers_iff (eligible : Finset ι) (score : ι → ℚ) (i : ι) :
    i ∈ minimizers eligible score ↔ IsMinimizer eligible score i := by
  simp [minimizers, IsMinimizer]

theorem minimizers_nonempty_iff (eligible : Finset ι) (score : ι → ℚ) :
    (minimizers eligible score).Nonempty ↔ eligible.Nonempty := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, ((mem_minimizers_iff _ _ _).mp hi).1⟩
  · intro h
    obtain ⟨i, hi, hmin⟩ := eligible.exists_min_image score h
    exact ⟨i, (mem_minimizers_iff _ _ _).mpr ⟨hi, hmin⟩⟩

@[simp] theorem minimizers_empty (score : ι → ℚ) : minimizers ∅ score = ∅ := by
  simp [minimizers]

/-- Requires a nonempty declared domain; there is no zero default. -/
def minimum (eligible : Finset ι) (score : ι → ℚ) (h : eligible.Nonempty) : ℚ :=
  (eligible.image score).min' (h.image score)

def minimumValue (eligible : Finset ι) (score : ι → ℚ) : Option ℚ :=
  if h : eligible.Nonempty then some (minimum eligible score h) else none

theorem minimum_le (eligible : Finset ι) (score : ι → ℚ) (h : eligible.Nonempty)
    {i : ι} (hi : i ∈ eligible) : minimum eligible score h ≤ score i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem score hi)

theorem minimum_attained (eligible : Finset ι) (score : ι → ℚ)
    (h : eligible.Nonempty) : ∃ i ∈ eligible, score i = minimum eligible score h := by
  exact Finset.mem_image.mp (Finset.min'_mem _ (h.image score))

theorem score_eq_minimum_iff (eligible : Finset ι) (score : ι → ℚ)
    (h : eligible.Nonempty) {i : ι} (hi : i ∈ eligible) :
    score i = minimum eligible score h ↔ IsMinimizer eligible score i := by
  constructor
  · intro heq
    exact ⟨hi, fun j hj => heq ▸ minimum_le eligible score h hj⟩
  · intro hm
    obtain ⟨j, hj, heq⟩ := minimum_attained eligible score h
    exact le_antisymm (heq ▸ hm.2 j hj) (minimum_le eligible score h hi)

theorem minimumValue_eq_some_iff (eligible : Finset ι) (score : ι → ℚ) (v : ℚ) :
    minimumValue eligible score = some v ↔
      ∃ i, IsMinimizer eligible score i ∧ score i = v := by
  by_cases h : eligible.Nonempty
  · simp only [minimumValue, dite_eq_left h, Option.some.injEq]
    constructor
    · intro hv
      obtain ⟨i, hi, heq⟩ := minimum_attained eligible score h
      exact ⟨i, (score_eq_minimum_iff _ _ h hi).mp heq, heq.trans hv⟩
    · rintro ⟨i, hi, hv⟩
      exact ((score_eq_minimum_iff _ _ h hi.1).mpr hi).symm.trans hv
  · simp only [minimumValue, dite_eq_right h, reduceCtorEq, false_iff]
    rintro ⟨i, hi, _⟩
    exact h ⟨i, hi.1⟩

@[simp] theorem minimumValue_eq_none_iff (eligible : Finset ι) (score : ι → ℚ) :
    minimumValue eligible score = none ↔ eligible = ∅ := by
  simp [minimumValue, Finset.not_nonempty_iff_eq_empty]

/-- A tied eligible alternative is also returned; no tie is resolved by list order. -/
theorem minimizer_tie (eligible : Finset ι) (score : ι → ℚ) {i j : ι}
    (hi : i ∈ minimizers eligible score) (hj : j ∈ eligible)
    (heq : score j = score i) : j ∈ minimizers eligible score := by
  rw [mem_minimizers_iff] at hi ⊢
  exact ⟨hj, fun k hk => heq ▸ hi.2 k hk⟩

def excessError (eligible : Finset ι) (score : ι → ℚ)
    (h : eligible.Nonempty) (i : ι) : ℚ :=
  score i - minimum eligible score h

theorem excessError_nonneg (eligible : Finset ι) (score : ι → ℚ)
    (h : eligible.Nonempty) {i : ι} (hi : i ∈ eligible) :
    0 ≤ excessError eligible score h i :=
  sub_nonneg.mpr (minimum_le eligible score h hi)

theorem excessError_eq_zero_iff (eligible : Finset ι) (score : ι → ℚ)
    (h : eligible.Nonempty) {i : ι} (hi : i ∈ eligible) :
    excessError eligible score h i = 0 ↔ i ∈ minimizers eligible score := by
  rw [excessError, sub_eq_zero, score_eq_minimum_iff _ _ h hi, mem_minimizers_iff]

end FiniteMinimum

section Completion

variable {ι α : Type*} [Fintype ι]

/-- The status is checked even when a failed or partial entry carries a payload. -/
structure ResultEntry (α : Type*) where
  status : RunStatus
  payload : Option α

def ResultEntry.acceptedValue (entry : ResultEntry α) : Option α :=
  if entry.status = .complete then entry.payload else none

/-- Checks every index in the already declared finite domain. -/
def complete (entries : ι → ResultEntry α) : Bool :=
  decide (∀ i, (entries i).acceptedValue.isSome = true)

theorem complete_iff (entries : ι → ResultEntry α) :
    complete entries = true ↔ ∀ i, (entries i).acceptedValue.isSome = true := by
  simp [complete]

def extract (entries : ι → ResultEntry α) (h : complete entries = true) (i : ι) : α :=
  ((entries i).acceptedValue).get ((complete_iff entries).mp h i)

theorem extract_preserves (entries : ι → ResultEntry α) (h : complete entries = true)
    (i : ι) :
    (entries i).status = .complete ∧ (entries i).payload = some (extract entries h i) := by
  have hv : (entries i).acceptedValue = some (extract entries h i) :=
    (Option.some_get ((complete_iff entries).mp h i)).symm
  unfold ResultEntry.acceptedValue at hv
  split_ifs at hv with hs
  · exact ⟨hs, hv⟩

theorem complete_iff_all_present (entries : ι → ResultEntry α) :
    complete entries = true ↔
      ∀ i, (entries i).status = .complete ∧ ∃ value, (entries i).payload = some value := by
  constructor
  · intro h i
    exact ⟨(extract_preserves entries h i).1,
      extract entries h i, (extract_preserves entries h i).2⟩
  · intro h
    apply (complete_iff entries).mpr
    intro i
    obtain ⟨hs, value, hv⟩ := h i
    simp [ResultEntry.acceptedValue, hs, hv]

theorem incomplete_of_missing (entries : ι → ResultEntry α) (i : ι)
    (hi : (entries i).payload = none) : complete entries = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have he := (extract_preserves entries h i).2
  rw [hi] at he
  contradiction

theorem incomplete_of_status (entries : ι → ResultEntry α) (i : ι)
    (hi : (entries i).status ≠ .complete) : complete entries = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact hi (extract_preserves entries h i).1

end Completion

/-- Numeric grid coordinates are declared before the result table is supplied. -/
structure ParameterGrid (rates decays : ℕ) where
  learningRate : Fin rates → ℚ
  decay : Fin decays → ℚ
  learningRate_unique : Function.Injective learningRate
  decay_unique : Function.Injective decay

/-- Every declared cell contains ranked predictions on the same example/label set. -/
structure Surface {n classes rates decays : ℕ} (s : EvaluationSet n classes)
    (grid : ParameterGrid rates decays) where
  predictions : Fin rates → Fin decays → RankedPredictions n classes

namespace Surface

variable {n classes rates decays : ℕ} {s : EvaluationSet n classes}
  {grid : ParameterGrid rates decays}

def ofEntries (entries : (Fin rates × Fin decays) → ResultEntry (RankedPredictions n classes))
    (h : complete entries = true) : Surface s grid :=
  ⟨fun a d => extract entries h (a, d)⟩

theorem ofEntries_preserves
    (entries : (Fin rates × Fin decays) → ResultEntry (RankedPredictions n classes))
    (h : complete entries = true) (a : Fin rates) (d : Fin decays) :
    (entries (a, d)).status = .complete ∧
      (entries (a, d)).payload = some ((ofEntries (s := s) (grid := grid) entries h).predictions a d) :=
  extract_preserves entries h (a, d)

def rate (surface : Surface s grid) (metric : ClassificationMetric)
    (a : Fin rates) (d : Fin decays) : ℚ :=
  (checkedCounts s (surface.predictions a d)).rate metric

theorem rate_bounds (surface : Surface s grid) (metric : ClassificationMetric)
    (a : Fin rates) (d : Fin decays) :
    0 ≤ surface.rate metric a d ∧ surface.rate metric a d ≤ 1 := by
  have h := (checkedCounts s (surface.predictions a d)).rate_bounds
  cases metric
  · exact ⟨h.1.trans h.2.1, h.2.2⟩
  · exact ⟨h.1, h.2.1.trans h.2.2⟩

def sliceMinimizers (surface : Surface s grid) (metric : ClassificationMetric)
    (a : Fin rates) : Finset (Fin decays) :=
  minimizers Finset.univ (surface.rate metric a)

@[simp] theorem mem_sliceMinimizers_iff (surface : Surface s grid)
    (metric : ClassificationMetric) (a : Fin rates) (d : Fin decays) :
    d ∈ surface.sliceMinimizers metric a ↔
      IsMinimizer Finset.univ
        (fun e => (checkedCounts s (surface.predictions a e)).rate metric) d :=
  mem_minimizers_iff _ _ _

theorem sliceMinimizers_nonempty_iff (surface : Surface s grid)
    (metric : ClassificationMetric) (a : Fin rates) :
    (surface.sliceMinimizers metric a).Nonempty ↔ 0 < decays := by
  rw [sliceMinimizers, minimizers_nonempty_iff]
  exact ⟨fun ⟨d, _⟩ => lt_of_le_of_lt (Nat.zero_le d.val) d.isLt,
    fun h => ⟨⟨0, h⟩, Finset.mem_univ _⟩⟩

def sliceMinimum (surface : Surface s grid) (metric : ClassificationMetric)
    (a : Fin rates) : Option ℚ :=
  minimumValue Finset.univ (surface.rate metric a)

theorem sliceMinimum_eq_some_iff (surface : Surface s grid)
    (metric : ClassificationMetric) (a : Fin rates) (v : ℚ) :
    surface.sliceMinimum metric a = some v ↔
      ∃ d ∈ surface.sliceMinimizers metric a, surface.rate metric a d = v := by
  exact (minimumValue_eq_some_iff _ _ _).trans (by simp [sliceMinimizers])

theorem sliceMinimum_empty_decays {grid : ParameterGrid rates 0}
    (surface : Surface s grid) (metric : ClassificationMetric) (a : Fin rates) :
    surface.sliceMinimum metric a = none := by
  simp [sliceMinimum]

/-- Full-grid optimum, retaining both learning-rate and decay indices. -/
def gridMinimizers (surface : Surface s grid) (metric : ClassificationMetric) :
    Finset (Fin rates × Fin decays) :=
  minimizers Finset.univ fun cell => surface.rate metric cell.1 cell.2

def gridMinimum (surface : Surface s grid) (metric : ClassificationMetric) : Option ℚ :=
  minimumValue Finset.univ fun (cell : Fin rates × Fin decays) => surface.rate metric cell.1 cell.2

theorem gridMinimum_eq_some_iff (surface : Surface s grid)
    (metric : ClassificationMetric) (v : ℚ) :
    surface.gridMinimum metric = some v ↔
      ∃ cell ∈ surface.gridMinimizers metric, surface.rate metric cell.1 cell.2 = v := by
  exact (minimumValue_eq_some_iff _ _ _).trans (by simp [gridMinimizers])

def sliceExcess (surface : Surface s grid) (metric : ClassificationMetric)
    (h : 0 < decays) (a : Fin rates) (d : Fin decays) : ℚ :=
  excessError Finset.univ (surface.rate metric a) ⟨⟨0, h⟩, Finset.mem_univ _⟩ d

theorem sliceExcess_nonneg (surface : Surface s grid) (metric : ClassificationMetric)
    (h : 0 < decays) (a : Fin rates) (d : Fin decays) :
    0 ≤ surface.sliceExcess metric h a d :=
  excessError_nonneg _ _ _ (Finset.mem_univ _)

theorem sliceExcess_eq_zero_iff (surface : Surface s grid) (metric : ClassificationMetric)
    (h : 0 < decays) (a : Fin rates) (d : Fin decays) :
    surface.sliceExcess metric h a d = 0 ↔ d ∈ surface.sliceMinimizers metric a :=
  excessError_eq_zero_iff _ _ _ (Finset.mem_univ _)

/-- Intersection of the complete slice minimizer sets, relative to the declared decays. -/
def commonMinimizers (surface : Surface s grid) (metric : ClassificationMetric) :
    Finset (Fin decays) :=
  Finset.univ.filter fun d => ∀ a, d ∈ surface.sliceMinimizers metric a

@[simp] theorem mem_commonMinimizers_iff (surface : Surface s grid)
    (metric : ClassificationMetric) (d : Fin decays) :
    d ∈ surface.commonMinimizers metric ↔
      ∀ a, IsMinimizer Finset.univ (surface.rate metric a) d := by
  constructor
  · intro hd a
    exact (mem_sliceMinimizers_iff _ _ _ _).mp ((Finset.mem_filter.mp hd).2 a)
  · intro hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun a => (mem_sliceMinimizers_iff _ _ _ _).mpr (hd a)⟩

theorem commonMinimizers_intersection (surface : Surface s grid)
    (metric : ClassificationMetric) :
    (↑(surface.commonMinimizers metric) : Set (Fin decays)) =
      ⋂ a, (↑(surface.sliceMinimizers metric a) : Set (Fin decays)) := by
  ext d
  simp [commonMinimizers]

theorem commonMinimizers_nonempty_iff (surface : Surface s grid)
    (metric : ClassificationMetric) :
    (surface.commonMinimizers metric).Nonempty ↔
      ∃ d, ∀ a, IsMinimizer Finset.univ (surface.rate metric a) d := by
  simp [Finset.Nonempty]

theorem commonMinimizers_iff_zero_excess (surface : Surface s grid)
    (metric : ClassificationMetric) (h : 0 < decays) (d : Fin decays) :
    d ∈ surface.commonMinimizers metric ↔ ∀ a, surface.sliceExcess metric h a d = 0 := by
  simp [commonMinimizers, sliceExcess_eq_zero_iff]

/-- Without learning-rate slices the intersection is vacuously the declared decay set. -/
theorem commonMinimizers_no_rates {grid : ParameterGrid 0 decays}
    (surface : Surface s grid) (metric : ClassificationMetric) :
    surface.commonMinimizers metric = Finset.univ := by
  ext d
  simp [commonMinimizers]

/-- Report numeric coefficients as well as their grid indices. -/
def minimizingDecays (surface : Surface s grid) (metric : ClassificationMetric)
    (a : Fin rates) : Finset ℚ :=
  (surface.sliceMinimizers metric a).image grid.decay

theorem mem_minimizingDecays_iff (surface : Surface s grid)
    (metric : ClassificationMetric) (a : Fin rates) (d : Fin decays) :
    grid.decay d ∈ surface.minimizingDecays metric a ↔
      d ∈ surface.sliceMinimizers metric a := by
  exact Finset.mem_image.trans ⟨fun ⟨e, he, heq⟩ => grid.decay_unique heq ▸ he,
    fun hd => ⟨d, hd, rfl⟩⟩

theorem difference_lt_zero_iff (baseline candidate : Surface s grid)
    (metric : ClassificationMetric) (a : Fin rates) (d : Fin decays) :
    candidate.rate metric a d - baseline.rate metric a d < 0 ↔
      ObservedImprovement metric s (baseline.predictions a d) (candidate.predictions a d) :=
  sub_neg

theorem relativeImprovement_pos_iff_observed (baseline candidate : Surface s grid)
    (metric : ClassificationMetric) (a : Fin rates) (d : Fin decays)
    (h : 0 < baseline.rate metric a d) :
    0 < relativeImprovement (baseline.rate metric a d) (candidate.rate metric a d) ↔
      ObservedImprovement metric s (baseline.predictions a d) (candidate.predictions a d) :=
  relativeImprovement_pos_iff _ _ h

end Surface

section FirstIndex

variable {k : ℕ}

/-- Chronological index, with `none` for an empty eligible set. -/
def firstIndex (indices : Finset (Fin k)) : Option (Fin k) :=
  if h : indices.Nonempty then some (indices.min' h) else none

theorem firstIndex_eq_some_iff (indices : Finset (Fin k)) (i : Fin k) :
    firstIndex indices = some i ↔ i ∈ indices ∧ ∀ j ∈ indices, i ≤ j := by
  by_cases h : indices.Nonempty
  · simp only [firstIndex, dite_eq_left h, Option.some.injEq]
    constructor
    · intro heq
      subst i
      exact ⟨Finset.min'_mem _ _, fun j hj => Finset.min'_le _ j hj⟩
    · rintro ⟨hi, hmin⟩
      exact le_antisymm (Finset.min'_le _ i hi) (hmin _ (Finset.min'_mem _ _))
  · simp only [firstIndex, dite_eq_right h, reduceCtorEq, false_iff, not_and]
    exact fun hi => False.elim (h ⟨i, hi⟩)

@[simp] theorem firstIndex_eq_none_iff (indices : Finset (Fin k)) :
    firstIndex indices = none ↔ indices = ∅ := by
  simp [firstIndex, Finset.not_nonempty_iff_eq_empty]

theorem firstIndex_exists_iff (indices : Finset (Fin k)) :
    (∃ i, firstIndex indices = some i) ↔ indices.Nonempty := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, ((firstIndex_eq_some_iff _ _).mp hi).1⟩
  · intro h
    exact ⟨indices.min' h, by simp [firstIndex, h]⟩

end FirstIndex

/-- Units are part of the plan type; no epoch/update/time conversion is implicit. -/
inductive BudgetUnit where
  | epochs
  | updates
  | seconds
  deriving DecidableEq, Repr

/-- Indices give chronological order, including an explicit order among budget ties.
Eligibility is declared independently of the measured metric values. -/
structure CheckpointPlan (unit : BudgetUnit) (k : ℕ) where
  budget : Fin k → ℚ
  budget_nonneg : ∀ i, 0 ≤ budget i
  budget_monotone : Monotone budget
  eligible : Finset (Fin k)

/-- Predictions include every declared checkpoint, including ineligible checkpoints. -/
structure Curve {n classes k : ℕ} {unit : BudgetUnit} (s : EvaluationSet n classes)
    (plan : CheckpointPlan unit k) where
  predictions : Fin k → RankedPredictions n classes

namespace Curve

variable {n classes k : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {plan : CheckpointPlan unit k}

def ofEntries (entries : Fin k → ResultEntry (RankedPredictions n classes))
    (h : complete entries = true) : Curve s plan :=
  ⟨extract entries h⟩

theorem ofEntries_preserves (entries : Fin k → ResultEntry (RankedPredictions n classes))
    (h : complete entries = true) (i : Fin k) :
    (entries i).status = .complete ∧
      (entries i).payload = some ((ofEntries (s := s) (plan := plan) entries h).predictions i) :=
  extract_preserves entries h i

def rate (curve : Curve s plan) (metric : ClassificationMetric) (i : Fin k) : ℚ :=
  (checkedCounts s (curve.predictions i)).rate metric

def crossings (curve : Curve s plan) (metric : ClassificationMetric) (target : ℚ) :
    Finset (Fin k) :=
  plan.eligible.filter fun i => curve.rate metric i ≤ target

@[simp] theorem mem_crossings_iff (curve : Curve s plan) (metric : ClassificationMetric)
    (target : ℚ) (i : Fin k) :
    i ∈ curve.crossings metric target ↔ i ∈ plan.eligible ∧ curve.rate metric i ≤ target :=
  Finset.mem_filter

def firstCrossing (curve : Curve s plan) (metric : ClassificationMetric) (target : ℚ) :
    Option (Fin k) :=
  firstIndex (curve.crossings metric target)

theorem firstCrossing_eq_some_iff (curve : Curve s plan) (metric : ClassificationMetric)
    (target : ℚ) (i : Fin k) :
    curve.firstCrossing metric target = some i ↔
      i ∈ plan.eligible ∧ curve.rate metric i ≤ target ∧
        ∀ j ∈ plan.eligible, curve.rate metric j ≤ target → i ≤ j := by
  simp [firstCrossing, firstIndex_eq_some_iff, and_assoc]

theorem firstCrossing_eq_none_iff (curve : Curve s plan) (metric : ClassificationMetric)
    (target : ℚ) :
    curve.firstCrossing metric target = none ↔
      ∀ i ∈ plan.eligible, target < curve.rate metric i := by
  simp [firstCrossing, crossings, Finset.filter_eq_empty_iff, not_le]

theorem firstCrossing_exists_iff (curve : Curve s plan) (metric : ClassificationMetric)
    (target : ℚ) :
    (∃ i, curve.firstCrossing metric target = some i) ↔
      ∃ i ∈ plan.eligible, curve.rate metric i ≤ target := by
  rw [firstCrossing, firstIndex_exists_iff]
  simp [Finset.Nonempty]

theorem firstCrossing_budget_minimal (curve : Curve s plan) (metric : ClassificationMetric)
    (target : ℚ) {i j : Fin k} (hi : curve.firstCrossing metric target = some i)
    (hj : j ∈ plan.eligible) (hjtarget : curve.rate metric j ≤ target) :
    plan.budget i ≤ plan.budget j :=
  plan.budget_monotone (((firstCrossing_eq_some_iff _ _ _ _).mp hi).2.2 j hj hjtarget)

/-- Every attained checkpoint tied at the earliest budget is retained. -/
def firstBudgetCrossings (curve : Curve s plan) (metric : ClassificationMetric)
    (target : ℚ) : Finset (Fin k) :=
  match curve.firstCrossing metric target with
  | none => ∅
  | some i => (curve.crossings metric target).filter fun j => plan.budget j = plan.budget i

theorem mem_firstBudgetCrossings_iff (curve : Curve s plan) (metric : ClassificationMetric)
    (target : ℚ) {i : Fin k} (hi : curve.firstCrossing metric target = some i) (j : Fin k) :
    j ∈ curve.firstBudgetCrossings metric target ↔
      j ∈ plan.eligible ∧ curve.rate metric j ≤ target ∧ plan.budget j = plan.budget i := by
  simp [firstBudgetCrossings, hi, and_assoc]

theorem mem_firstBudgetCrossings_iff_minimal (curve : Curve s plan)
    (metric : ClassificationMetric) (target : ℚ) (j : Fin k) :
    j ∈ curve.firstBudgetCrossings metric target ↔
      j ∈ plan.eligible ∧ curve.rate metric j ≤ target ∧
        ∀ m ∈ plan.eligible, curve.rate metric m ≤ target → plan.budget j ≤ plan.budget m := by
  cases hfirst : curve.firstCrossing metric target with
  | none =>
    have hn := (firstCrossing_eq_none_iff curve metric target).mp hfirst
    simp only [firstBudgetCrossings, hfirst, Finset.notMem_empty, false_iff]
    rintro ⟨hj, ht, _⟩
    exact (not_lt_of_ge ht) (hn j hj)
  | some i =>
    rw [mem_firstBudgetCrossings_iff _ _ _ hfirst]
    have hi := (firstCrossing_eq_some_iff curve metric target i).mp hfirst
    constructor
    · rintro ⟨hj, ht, heq⟩
      refine ⟨hj, ht, fun m hm hmt => ?_⟩
      rw [heq]
      exact firstCrossing_budget_minimal curve metric target hfirst hm hmt
    · rintro ⟨hj, ht, hmin⟩
      exact ⟨hj, ht, le_antisymm (hmin i hi.1 hi.2.1)
        (firstCrossing_budget_minimal curve metric target hfirst hj ht)⟩

/-- Pointwise comparison requires the very same evaluation set and checkpoint plan. -/
def PointwiseLE (candidate baseline : Curve s plan) (metric : ClassificationMetric) : Prop :=
  ∀ i ∈ plan.eligible, candidate.rate metric i ≤ baseline.rate metric i

theorem crossings_subset_of_pointwiseLE (candidate baseline : Curve s plan)
    (metric : ClassificationMetric) (h : PointwiseLE candidate baseline metric) (target : ℚ) :
    baseline.crossings metric target ⊆ candidate.crossings metric target := by
  intro i hi
  rw [mem_crossings_iff] at hi ⊢
  exact ⟨hi.1, (h i hi.1).trans hi.2⟩

theorem attained_of_pointwiseLE (candidate baseline : Curve s plan)
    (metric : ClassificationMetric) (h : PointwiseLE candidate baseline metric) (target : ℚ)
    (hb : ∃ i, baseline.firstCrossing metric target = some i) :
    ∃ i, candidate.firstCrossing metric target = some i := by
  rw [firstCrossing_exists_iff] at hb ⊢
  obtain ⟨i, hi, hit⟩ := hb
  exact ⟨i, hi, (h i hi).trans hit⟩

theorem firstCrossing_le_of_pointwiseLE (candidate baseline : Curve s plan)
    (metric : ClassificationMetric) (h : PointwiseLE candidate baseline metric) (target : ℚ)
    {b : Fin k} (hb : baseline.firstCrossing metric target = some b) :
    ∃ c, candidate.firstCrossing metric target = some c ∧ c ≤ b ∧
      plan.budget c ≤ plan.budget b := by
  obtain ⟨c, hc⟩ := attained_of_pointwiseLE candidate baseline metric h target ⟨b, hb⟩
  have hb' := (firstCrossing_eq_some_iff baseline metric target b).mp hb
  have hcb := ((firstCrossing_eq_some_iff candidate metric target c).mp hc).2.2 b hb'.1
    ((h b hb'.1).trans hb'.2.1)
  exact ⟨c, hc, hcb, plan.budget_monotone hcb⟩

theorem never_baseline_of_never_candidate (candidate baseline : Curve s plan)
    (metric : ClassificationMetric) (h : PointwiseLE candidate baseline metric) (target : ℚ)
    (hc : candidate.firstCrossing metric target = none) :
    baseline.firstCrossing metric target = none := by
  rw [firstCrossing_eq_none_iff] at hc ⊢
  exact fun i hi => (hc i hi).trans_le (h i hi)

/-- Mathematical first-minimum policy. The selection and reporting metrics are separate.
Correspondence to a program's checkpoint policy is an external obligation. -/
def selectedCheckpoint (curve : Curve s plan) (selectionMetric : ClassificationMetric) :
    Option (Fin k) :=
  firstIndex (minimizers plan.eligible (curve.rate selectionMetric))

theorem selectedCheckpoint_eq_some_iff (curve : Curve s plan)
    (selectionMetric : ClassificationMetric) (i : Fin k) :
    curve.selectedCheckpoint selectionMetric = some i ↔
      IsMinimizer plan.eligible (curve.rate selectionMetric) i ∧
        ∀ j, IsMinimizer plan.eligible (curve.rate selectionMetric) j → i ≤ j := by
  simp [selectedCheckpoint, firstIndex_eq_some_iff]

theorem selectedCheckpoint_eq_none_iff (curve : Curve s plan)
    (selectionMetric : ClassificationMetric) :
    curve.selectedCheckpoint selectionMetric = none ↔ plan.eligible = ∅ := by
  rw [selectedCheckpoint, firstIndex_eq_none_iff]
  simpa only [Finset.not_nonempty_iff_eq_empty] using
    not_congr (minimizers_nonempty_iff plan.eligible (curve.rate selectionMetric))

theorem selectedCheckpoint_earliest_tie (curve : Curve s plan)
    (selectionMetric : ClassificationMetric) {i j : Fin k}
    (hi : curve.selectedCheckpoint selectionMetric = some i) (hj : j ∈ plan.eligible)
    (heq : curve.rate selectionMetric j = curve.rate selectionMetric i) : i ≤ j := by
  have hs := (selectedCheckpoint_eq_some_iff curve selectionMetric i).mp hi
  exact hs.2 j ⟨hj, fun m hm => heq ▸ hs.1.2 m hm⟩

theorem selectedCheckpoint_minimum (curve : Curve s plan)
    (selectionMetric : ClassificationMetric) {i : Fin k}
    (hi : curve.selectedCheckpoint selectionMetric = some i) :
    minimumValue plan.eligible (curve.rate selectionMetric) = some (curve.rate selectionMetric i) :=
  (minimumValue_eq_some_iff _ _ _).mpr
    ⟨i, ((selectedCheckpoint_eq_some_iff _ _ _).mp hi).1, rfl⟩

def selectedReport (curve : Curve s plan) (selectionMetric reportedMetric : ClassificationMetric) :
    Option (Fin k × ℚ) :=
  (curve.selectedCheckpoint selectionMetric).map fun i => (i, curve.rate reportedMetric i)

theorem selectedReport_at_checkpoint (curve : Curve s plan)
    (selectionMetric reportedMetric : ClassificationMetric) {i : Fin k}
    (hi : curve.selectedCheckpoint selectionMetric = some i) :
    curve.selectedReport selectionMetric reportedMetric = some (i, curve.rate reportedMetric i) := by
  simp [selectedReport, hi]

end Curve

/-! Small exact examples exercise the definitions. These are not AdamW measurements. -/
namespace Examples

def evaluation : EvaluationSet 4 6 where
  nonempty := by decide
  exampleId i := if i = 0 then "a" else if i = 1 then "b" else if i = 2 then "c" else "d"
  uniqueIds := by decide
  target _ := 0

def correctRank : Fin 5 → Fin 6 := fun k => ⟨k.val, by omega⟩
def absentRank : Fin 5 → Fin 6 := fun k => ⟨k.val + 1, by omega⟩
def secondRank : Fin 5 → Fin 6 :=
  fun k => if k = 0 then 1 else if k = 1 then 0 else ⟨k.val, by omega⟩

/-- The examples use `top5 ≤ top1 ≤ 4`; counts are recomputed, not trusted. -/
def predictions (top1 top5 : ℕ) : RankedPredictions 4 6 where
  rank i := if i.val < top5 then absentRank else if i.val < top1 then secondRank else correctRank
  distinct := by
    intro i
    split_ifs <;> decide

def grid : ParameterGrid 2 3 where
  learningRate a := (a.val + 1 : ℚ) / 100
  decay d := (d.val : ℚ) / 1000
  learningRate_unique := by
    intro a b h
    apply Fin.ext
    have heq : (a.val : ℚ) = b.val := by dsimp at h; linarith
    exact_mod_cast heq
  decay_unique := by
    intro a b h
    apply Fin.ext
    have heq : (a.val : ℚ) = b.val := by dsimp at h; linarith
    exact_mod_cast heq

def surface : Surface evaluation grid where
  predictions a d :=
    if a = 0 then predictions (if d = 0 then 2 else 1) 0
    else predictions (if d = 0 then 1 else if d = 1 then 2 else 3) 0

theorem surface_rates :
    (surface.rate .top1 0 0, surface.rate .top1 0 1, surface.rate .top1 0 2) =
      ((1 / 2 : ℚ), 1 / 4, 1 / 4) ∧
    (surface.rate .top1 1 0, surface.rate .top1 1 1, surface.rate .top1 1 2) =
      ((1 / 4 : ℚ), 1 / 2, 3 / 4) := by decide +kernel

theorem surface_minimizers :
    surface.sliceMinimizers .top1 0 = {1, 2} ∧
    surface.sliceMinimizers .top1 1 = {0} ∧
    surface.commonMinimizers .top1 = ∅ := by decide +kernel

theorem surface_minima :
    surface.sliceMinimum .top1 0 = some (1 / 4) ∧
    surface.sliceMinimum .top1 1 = some (1 / 4) := by decide +kernel

theorem full_grid_minima :
    surface.gridMinimum .top1 = some (1 / 4) ∧
    surface.gridMinimizers .top1 = {(0, 1), (0, 2), (1, 0)} := by decide +kernel

theorem fixed_decay_excess :
    surface.sliceExcess .top1 (by decide) 0 1 = 0 ∧
    surface.sliceExcess .top1 (by decide) 1 1 = 1 / 4 := by decide +kernel

theorem genuine_improvement :
    ObservedImprovement .top1 evaluation (surface.predictions 0 0) (surface.predictions 0 1) ∧
    surface.rate .top1 0 1 - surface.rate .top1 0 0 = -(1 / 4) ∧
    relativeImprovement (surface.rate .top1 0 0) (surface.rate .top1 0 1) = 1 / 2 := by
  unfold ObservedImprovement
  decide +kernel

def commonSurface : Surface evaluation grid where
  predictions a d :=
    if a = 0 then predictions (if d = 0 then 2 else 1) 0
    else predictions (if d = 2 then 3 else 1) 0

theorem common_minimizing_decay :
    commonSurface.sliceMinimizers .top1 0 = {1, 2} ∧
    commonSurface.sliceMinimizers .top1 1 = {0, 1} ∧
    commonSurface.commonMinimizers .top1 = {1} ∧
    commonSurface.minimizingDecays .top1 1 = {0, 1 / 1000} := by decide +kernel

def plan : CheckpointPlan .epochs 4 where
  budget i := if i = 0 then 1 else if i = 3 then 4 else 2
  budget_nonneg := by decide
  budget_monotone := by decide
  eligible := Finset.univ

def curve : Curve evaluation plan where
  predictions i := predictions (if i = 0 then 3 else if i = 3 then 1 else 2) 0

def baseline : Curve evaluation plan where
  predictions i := predictions (if i = 0 then 4 else if i = 1 then 3 else 2) 0

theorem crossing_ties :
    curve.firstCrossing .top1 (1 / 2) = some 1 ∧
    curve.firstBudgetCrossings .top1 (1 / 2) = {1, 2} ∧
    curve.rate .top1 1 = 1 / 2 ∧ curve.rate .top1 2 = 1 / 2 := by decide +kernel

theorem never_reached : curve.firstCrossing .top1 0 = none := by decide +kernel

theorem domination : Curve.PointwiseLE curve baseline .top1 := by
  unfold Curve.PointwiseLE
  decide +kernel

theorem first_crossing_equal_budgets :
    curve.firstCrossing .top1 (1 / 2) = some 1 ∧
    baseline.firstCrossing .top1 (1 / 2) = some 2 ∧
    plan.budget 1 = plan.budget 2 := by decide +kernel

theorem first_crossing_smaller_budget :
    curve.firstCrossing .top1 (3 / 4) = some 0 ∧
    baseline.firstCrossing .top1 (3 / 4) = some 1 ∧
    plan.budget 0 < plan.budget 1 := by decide +kernel

/-- Top-1 ties at the first two checkpoints; top-5 improves only at the second. -/
def differentMetrics : Curve evaluation plan where
  predictions i := if i = 0 then predictions 2 2 else if i = 1 then predictions 2 0
    else predictions 3 1

theorem selected_top5_is_not_minimum_top5 :
    differentMetrics.selectedCheckpoint .top1 = some 0 ∧
    differentMetrics.selectedReport .top1 .top5 = some (0, 1 / 2) ∧
    differentMetrics.selectedCheckpoint .top5 = some 1 ∧
    differentMetrics.firstCrossing .top5 0 = some 1 ∧
    differentMetrics.rate .top5 1 < differentMetrics.rate .top5 0 := by decide +kernel

def restrictedPlan : CheckpointPlan .epochs 4 := { plan with eligible := {1, 2, 3} }

def restrictedCurve : Curve evaluation restrictedPlan where
  predictions i := predictions (if i = 0 then 0 else 2) 0

theorem ineligible_checkpoint_does_not_cross :
    restrictedCurve.rate .top1 0 = 0 ∧ restrictedCurve.firstCrossing .top1 0 = none := by decide +kernel

def missingGridEntry : (Fin 2 × Fin 3) → ResultEntry (RankedPredictions 4 6) :=
  fun cell => ⟨.complete, if cell = (1, 2) then none else some (surface.predictions cell.1 cell.2)⟩

theorem missing_grid_rejected : complete missingGridEntry = false := by decide

def failedCheckpoint : Fin 4 → ResultEntry (RankedPredictions 4 6) :=
  fun i => ⟨if i = 1 then .failed else .complete, some (curve.predictions i)⟩

theorem failed_checkpoint_rejected_even_with_payload : complete failedCheckpoint = false := by decide

def partialCheckpoint : Fin 4 → ResultEntry (RankedPredictions 4 6) :=
  fun i => ⟨if i = 2 then .«partial» else .complete, some (curve.predictions i)⟩

theorem partial_checkpoint_rejected_even_with_payload : complete partialCheckpoint = false := by decide

def missingCheckpoint : Fin 4 → ResultEntry (RankedPredictions 4 6) :=
  fun i => ⟨.complete, if i = 3 then none else some (curve.predictions i)⟩

theorem missing_checkpoint_rejected : complete missingCheckpoint = false := by decide

def completedGrid : (Fin 2 × Fin 3) → ResultEntry (RankedPredictions 4 6) :=
  fun cell => ⟨.complete, some (surface.predictions cell.1 cell.2)⟩

theorem completed_grid_accepted : complete completedGrid = true := by decide

theorem imported_grid_rate :
    (Surface.ofEntries (s := evaluation) (grid := grid) completedGrid completed_grid_accepted).rate
      .top1 1 2 = 3 / 4 := by decide +kernel

theorem empty_minimum : minimumValue (∅ : Finset (Fin 3)) (fun _ => 1) = none := by decide

def emptyPlan : CheckpointPlan .epochs 4 := { plan with eligible := ∅ }
def emptyCurve : Curve evaluation emptyPlan := ⟨curve.predictions⟩

theorem empty_eligible_checkpoints :
    emptyCurve.firstCrossing .top1 1 = none ∧
    emptyCurve.selectedReport .top1 .top5 = none := by decide

end Examples

end AdamW.ExperimentComparisons
