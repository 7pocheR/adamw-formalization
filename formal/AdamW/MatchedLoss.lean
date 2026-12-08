import AdamW.ExperimentDesign

/-!
Finite training-loss/test-error comparisons of supplied paired observations.
Batch scalars are supplied quantities, not verified criterion evaluations. The
source epoch aggregate follows changing parameters; it is not final-model risk.
-/

namespace AdamW.MatchedLoss

open ExperimentComparisons ExperimentDesign

structure BatchLoss where
  examples : ℕ
  value : ℚ
  deriving DecidableEq, Repr

def totalExamples : List BatchLoss → ℕ
  | [] => 0
  | b :: bs => b.examples + totalExamples bs

def weightedTotal : List BatchLoss → ℚ
  | [] => 0
  | b :: bs => (b.examples : ℚ) * b.value + weightedTotal bs

/-- Every supplied row must have positive size; zero loss itself is permitted. -/
def validBatches (bs : List BatchLoss) : Prop :=
  bs ≠ [] ∧ ∀ b ∈ bs, 0 < b.examples

instance (bs : List BatchLoss) : Decidable (validBatches bs) :=
  inferInstanceAs (Decidable (bs ≠ [] ∧ ∀ b ∈ bs, 0 < b.examples))

def meanLoss (bs : List BatchLoss) : Option ℚ :=
  if validBatches bs then some (weightedTotal bs / (totalExamples bs : ℚ)) else none

theorem validBatches_total_pos {bs : List BatchLoss} (h : validBatches bs) :
    0 < totalExamples bs := by
  cases bs with
  | nil => exact False.elim (h.1 rfl)
  | cons b bs =>
    have hb := h.2 b (by simp)
    simp only [totalExamples]
    omega

@[simp] theorem meanLoss_eq_some_iff (bs : List BatchLoss) (m : ℚ) :
    meanLoss bs = some m ↔ validBatches bs ∧ weightedTotal bs / (totalExamples bs : ℚ) = m := by
  by_cases h : validBatches bs <;> simp [meanLoss, h]

@[simp] theorem meanLoss_eq_none_iff (bs : List BatchLoss) :
    meanLoss bs = none ↔ ¬ validBatches bs := by
  simp [meanLoss]

theorem meanLoss_defining_identity {bs : List BatchLoss} {m : ℚ}
    (h : meanLoss bs = some m) : m * (totalExamples bs : ℚ) = weightedTotal bs := by
  obtain ⟨hv, rfl⟩ := (meanLoss_eq_some_iff _ _).mp h
  have hp : (0 : ℚ) < totalExamples bs := by exact_mod_cast validBatches_total_pos hv
  exact div_mul_cancel₀ _ (ne_of_gt hp)

theorem weightedTotal_bounds (bs : List BatchLoss) (L U : ℚ)
    (h : ∀ b ∈ bs, L ≤ b.value ∧ b.value ≤ U) :
    L * (totalExamples bs : ℚ) ≤ weightedTotal bs ∧
      weightedTotal bs ≤ U * (totalExamples bs : ℚ) := by
  induction bs with
  | nil => simp [weightedTotal, totalExamples]
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht := ih (fun c hc => h c (by simp [hc]))
    have hn : (0 : ℚ) ≤ b.examples := Nat.cast_nonneg _
    have hl := mul_le_mul_of_nonneg_left hb.1 hn
    have hu := mul_le_mul_of_nonneg_left hb.2 hn
    simp only [weightedTotal, totalExamples, Nat.cast_add]
    constructor <;> nlinarith [ht.1, ht.2]

theorem meanLoss_bounds {bs : List BatchLoss} {m : ℚ} (L U : ℚ)
    (hm : meanLoss bs = some m) (h : ∀ b ∈ bs, L ≤ b.value ∧ b.value ≤ U) :
    L ≤ m ∧ m ≤ U := by
  have hv := ((meanLoss_eq_some_iff _ _).mp hm).1
  have hp : (0 : ℚ) < totalExamples bs := by exact_mod_cast validBatches_total_pos hv
  have hi := meanLoss_defining_identity hm
  have hb := weightedTotal_bounds bs L U h
  constructor <;> nlinarith [hb.1, hb.2]

theorem weightedTotal_nonneg (bs : List BatchLoss) (h : ∀ b ∈ bs, 0 ≤ b.value) :
    0 ≤ weightedTotal bs := by
  induction bs with
  | nil => simp [weightedTotal]
  | cons b bs ih =>
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (h b (by simp)))
      (ih (fun c hc => h c (by simp [hc])))

theorem meanLoss_nonneg {bs : List BatchLoss} {m : ℚ} (hm : meanLoss bs = some m)
    (h : ∀ b ∈ bs, 0 ≤ b.value) : 0 ≤ m := by
  have hw := weightedTotal_nonneg bs h
  obtain ⟨_, rfl⟩ := (meanLoss_eq_some_iff _ _).mp hm
  exact div_nonneg hw (Nat.cast_nonneg _)

theorem meanLoss_constant {bs : List BatchLoss} (v : ℚ) (hv : validBatches bs)
    (h : ∀ b ∈ bs, b.value = v) : meanLoss bs = some v := by
  have hm : meanLoss bs = some (weightedTotal bs / (totalExamples bs : ℚ)) :=
    (meanLoss_eq_some_iff _ _).mpr ⟨hv, rfl⟩
  have hb := meanLoss_bounds v v hm (fun b hb => by simp [h b hb])
  exact hm.trans (congrArg some (le_antisymm hb.2 hb.1))

theorem totalExamples_append (xs ys : List BatchLoss) :
    totalExamples (xs ++ ys) = totalExamples xs + totalExamples ys := by
  induction xs with
  | nil => simp [totalExamples]
  | cons b xs ih => simp [totalExamples, ih, Nat.add_assoc]

theorem weightedTotal_append (xs ys : List BatchLoss) :
    weightedTotal (xs ++ ys) = weightedTotal xs + weightedTotal ys := by
  induction xs with
  | nil => simp [weightedTotal]
  | cons b xs ih => simp [weightedTotal, ih, add_assoc]

theorem validBatches_append {xs ys : List BatchLoss}
    (hx : validBatches xs) (hy : validBatches ys) : validBatches (xs ++ ys) := by
  refine ⟨?_, ?_⟩
  · cases xs with
    | nil => exact False.elim (hx.1 rfl)
    | cons b bs => simp
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hx.2 b hb
    · exact hy.2 b hb

theorem meanLoss_append {xs ys : List BatchLoss} {x y : ℚ}
    (hx : meanLoss xs = some x) (hy : meanLoss ys = some y) :
    meanLoss (xs ++ ys) = some
      ((x * (totalExamples xs : ℚ) + y * (totalExamples ys : ℚ)) /
        ((totalExamples xs : ℚ) + (totalExamples ys : ℚ))) := by
  apply (meanLoss_eq_some_iff _ _).mpr
  refine ⟨validBatches_append ((meanLoss_eq_some_iff _ _).mp hx).1
    ((meanLoss_eq_some_iff _ _).mp hy).1, ?_⟩
  rw [weightedTotal_append, totalExamples_append, Nat.cast_add,
    meanLoss_defining_identity hx, meanLoss_defining_identity hy]

@[simp] theorem meanLoss_nil : meanLoss [] = none := by simp [validBatches]

theorem meanLoss_rejects_zero {bs : List BatchLoss} {b : BatchLoss}
    (hb : b ∈ bs) (hz : b.examples = 0) : meanLoss bs = none := by
  apply (meanLoss_eq_none_iff _).mpr
  intro h
  have := h.2 b hb
  omega

abbrev ObservationIndex (rates decays checkpoints : ℕ) :=
  Fin rates × Fin decays × Fin checkpoints

structure CheckpointObservation (n classes : ℕ) where
  batches : List BatchLoss
  predictions : RankedPredictions n classes

structure LossExperiment {n classes k r d : ℕ} {unit : BudgetUnit}
    (s : EvaluationSet n classes) (design : Design unit k) (grid : ParameterGrid r d)
    (batchSizes : ObservationIndex r d k → List ℕ) where
  method : Method
  coefficientConvention : CoefficientConvention
  observations : ObservationIndex r d k → CheckpointObservation n classes
  sizes_preserved : ∀ i, (observations i).batches.map BatchLoss.examples = batchSizes i
  batches_valid : ∀ i, validBatches (observations i).batches

section Import

variable {n classes k r d : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {grid : ParameterGrid r d}
  {batchSizes : ObservationIndex r d k → List ℕ}

def entryAccepted (sizes : List ℕ) (entry : ResultEntry (CheckpointObservation n classes)) : Bool :=
  match entry.acceptedValue with
  | none => false
  | some obs => decide (obs.batches.map BatchLoss.examples = sizes ∧ validBatches obs.batches)

theorem entryAccepted_iff (sizes : List ℕ) (entry : ResultEntry (CheckpointObservation n classes)) :
    entryAccepted sizes entry = true ↔ entry.status = .complete ∧ ∃ obs,
      entry.payload = some obs ∧ obs.batches.map BatchLoss.examples = sizes ∧
        validBatches obs.batches := by
  by_cases hs : entry.status = .complete
  · cases hp : entry.payload <;> simp [entryAccepted, ResultEntry.acceptedValue, hs, hp]
  · simp [entryAccepted, ResultEntry.acceptedValue, hs]

/-- Checks the entire supplied declared product, independently of comparison eligibility. -/
def acceptsEntries (batchSizes : ObservationIndex r d k → List ℕ)
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes)) : Bool :=
  complete entries && decide (∀ i, entryAccepted (batchSizes i) (entries i) = true)

theorem acceptsEntries_iff
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes)) :
    acceptsEntries batchSizes entries = true ↔ ∀ i,
      (entries i).status = .complete ∧ ∃ obs, (entries i).payload = some obs ∧
        obs.batches.map BatchLoss.examples = batchSizes i ∧ validBatches obs.batches := by
  simp only [acceptsEntries, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h i
    exact (entryAccepted_iff _ _).mp (h.2 i)
  · intro h
    exact ⟨(complete_iff_all_present _).mpr (fun i =>
      ⟨(h i).1, (h i).2.imp (fun _ hv => hv.1)⟩),
      fun i => (entryAccepted_iff _ _).mpr (h i)⟩

theorem acceptsEntries_complete
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes))
    (h : acceptsEntries batchSizes entries = true) : complete entries = true := by
  have hh : complete entries = true ∧ ∀ i, entryAccepted (batchSizes i) (entries i) = true := by
    simpa only [acceptsEntries, Bool.and_eq_true, decide_eq_true_eq] using h
  exact hh.1

theorem extract_valid
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes))
    (h : acceptsEntries batchSizes entries = true) (i : ObservationIndex r d k) :
    (extract entries (acceptsEntries_complete entries h) i).batches.map BatchLoss.examples =
      batchSizes i ∧ validBatches (extract entries (acceptsEntries_complete entries h) i).batches := by
  obtain ⟨_, obs, hp, hv⟩ := (acceptsEntries_iff entries).mp h i
  have he := (extract_preserves entries (acceptsEntries_complete entries h) i).2
  have ho : obs = extract entries (acceptsEntries_complete entries h) i :=
    Option.some.inj (hp.symm.trans he)
  exact ho ▸ hv

def LossExperiment.ofEntries (method : Method) (convention : CoefficientConvention)
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes))
    (h : acceptsEntries batchSizes entries = true) : LossExperiment s design grid batchSizes :=
  ⟨method, convention, extract entries (acceptsEntries_complete entries h),
    fun i => (extract_valid entries h i).1, fun i => (extract_valid entries h i).2⟩

theorem LossExperiment.ofEntries_preserves (method : Method) (convention : CoefficientConvention)
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes))
    (h : acceptsEntries batchSizes entries = true) (i : ObservationIndex r d k) :
    (entries i).status = .complete ∧ (entries i).payload = some
      ((LossExperiment.ofEntries (s := s) (design := design) (grid := grid)
        method convention entries h).observations i) :=
  extract_preserves entries (acceptsEntries_complete entries h) i

def LossExperiment.importEntries (method : Method) (convention : CoefficientConvention)
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes)) :
    Option (LossExperiment s design grid batchSizes) :=
  if h : acceptsEntries batchSizes entries = true then
    some (LossExperiment.ofEntries method convention entries h) else none

@[simp] theorem LossExperiment.importEntries_none_iff (method : Method)
    (convention : CoefficientConvention)
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes)) :
    LossExperiment.importEntries (s := s) (design := design) (grid := grid)
      (batchSizes := batchSizes) method convention entries = none ↔
        acceptsEntries batchSizes entries = false := by
  simp [LossExperiment.importEntries, Bool.not_eq_true]

theorem LossExperiment.importEntries_eq_some_iff (method : Method)
    (convention : CoefficientConvention)
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes))
    (e : LossExperiment s design grid batchSizes) :
    LossExperiment.importEntries method convention entries = some e ↔
      ∃ h : acceptsEntries batchSizes entries = true,
        LossExperiment.ofEntries method convention entries h = e := by
  by_cases h : acceptsEntries batchSizes entries = true
  · simp [LossExperiment.importEntries, h]
  · simp [LossExperiment.importEntries, h]

theorem rejects_missing
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes))
    (i : ObservationIndex r d k) (hi : (entries i).payload = none) :
    acceptsEntries batchSizes entries = false := by
  simp [acceptsEntries, incomplete_of_missing entries i hi]

theorem rejects_status
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes))
    (i : ObservationIndex r d k) (hi : (entries i).status ≠ .complete) :
    acceptsEntries batchSizes entries = false := by
  simp [acceptsEntries, incomplete_of_status entries i hi]

theorem rejects_invalid
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes))
    (i : ObservationIndex r d k) (obs : CheckpointObservation n classes)
    (hp : (entries i).payload = some obs)
    (hi : ¬ (obs.batches.map BatchLoss.examples = batchSizes i ∧ validBatches obs.batches)) :
    acceptsEntries batchSizes entries = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_, other, ho, hv⟩ := (acceptsEntries_iff entries).mp h i
  have he : other = obs := Option.some.inj (ho.symm.trans hp)
  exact hi (he ▸ hv)

theorem rejects_sizes
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes))
    (i : ObservationIndex r d k) (obs : CheckpointObservation n classes)
    (hp : (entries i).payload = some obs)
    (hi : obs.batches.map BatchLoss.examples ≠ batchSizes i) :
    acceptsEntries batchSizes entries = false :=
  rejects_invalid entries i obs hp (fun h => hi h.1)

theorem rejects_empty_batches
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes))
    (i : ObservationIndex r d k) (obs : CheckpointObservation n classes)
    (hp : (entries i).payload = some obs) (hi : obs.batches = []) :
    acceptsEntries batchSizes entries = false :=
  rejects_invalid entries i obs hp (fun h => h.2.1 hi)

theorem rejects_zero_batch
    (entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes))
    (i : ObservationIndex r d k) (obs : CheckpointObservation n classes)
    (hp : (entries i).payload = some obs) (b : BatchLoss) (hb : b ∈ obs.batches)
    (hz : b.examples = 0) : acceptsEntries batchSizes entries = false := by
  apply rejects_invalid entries i obs hp
  intro h
  have := h.2.2 b hb
  omega

def LossExperiment.toExperiment (e : LossExperiment s design grid batchSizes) :
    Experiment s design grid :=
  ⟨e.method, e.coefficientConvention, fun a d => ⟨fun i => (e.observations (a, d, i)).predictions⟩⟩

def LossExperiment.loss (e : LossExperiment s design grid batchSizes)
    (i : ObservationIndex r d k) : ℚ :=
  weightedTotal (e.observations i).batches / (totalExamples (e.observations i).batches : ℚ)

@[simp] theorem LossExperiment.toExperiment_predictions
    (e : LossExperiment s design grid batchSizes) (a : Fin r) (d : Fin d) (i : Fin k) :
    (e.toExperiment.curves a d).predictions i = (e.observations (a, d, i)).predictions := rfl

@[simp] theorem LossExperiment.toExperiment_method (e : LossExperiment s design grid batchSizes) :
    e.toExperiment.method = e.method := rfl

@[simp] theorem LossExperiment.toExperiment_convention
    (e : LossExperiment s design grid batchSizes) :
    e.toExperiment.coefficientConvention = e.coefficientConvention := rfl

theorem LossExperiment.loss_eq_meanLoss (e : LossExperiment s design grid batchSizes)
    (i : ObservationIndex r d k) : meanLoss (e.observations i).batches = some (e.loss i) :=
  (meanLoss_eq_some_iff _ _).mpr ⟨e.batches_valid i, rfl⟩

/-- If the separate endpoint query is used, its loss stays at its selected checkpoint. -/
theorem LossExperiment.selectedReport_pair (e : LossExperiment s design grid batchSizes)
    (h : design.plan.eligible.Nonempty) (metric : ClassificationMetric) (a : Fin r) (b : Fin d) :
    let i := e.toExperiment.checkpoint h a b
    meanLoss (e.observations (a, b, i)).batches = some (e.loss (a, b, i)) ∧
    (e.toExperiment.report h metric (a, b)).checkpoint = i ∧
    (e.toExperiment.report h metric (a, b)).rate =
      (checkedCounts s (e.observations (a, b, i)).predictions).rate metric := by
  exact ⟨e.loss_eq_meanLoss _, rfl, rfl⟩

end Import

structure ComparisonSide {n classes : ℕ} (s : EvaluationSet n classes) (r d k : ℕ) where
  unit : BudgetUnit
  design : Design unit k
  grid : ParameterGrid r d
  batchSizes : ObservationIndex r d k → List ℕ
  data : LossExperiment s design grid batchSizes
  configurations : Finset (Fin r × Fin d)

def eligibleIndices {n classes r d k : ℕ} {s : EvaluationSet n classes}
    (side : ComparisonSide s r d k) : Finset (ObservationIndex r d k) :=
  Finset.univ.filter fun i => (i.1, i.2.1) ∈ side.configurations ∧
    i.2.2 ∈ side.design.plan.eligible

@[simp] theorem mem_eligibleIndices_iff {n classes r d k : ℕ} {s : EvaluationSet n classes}
    (side : ComparisonSide s r d k) (i : ObservationIndex r d k) :
    i ∈ eligibleIndices side ↔ (i.1, i.2.1) ∈ side.configurations ∧
      i.2.2 ∈ side.design.plan.eligible := by
  simp [eligibleIndices]

theorem eligibleIndices_empty_configurations {n classes r d k : ℕ}
    {s : EvaluationSet n classes} (side : ComparisonSide s r d k)
    (h : side.configurations = ∅) : eligibleIndices side = ∅ := by
  simp [eligibleIndices, h]

theorem eligibleIndices_empty_checkpoints {n classes r d k : ℕ}
    {s : EvaluationSet n classes} (side : ComparisonSide s r d k)
    (h : side.design.plan.eligible = ∅) : eligibleIndices side = ∅ := by
  simp [eligibleIndices, h]

theorem eligibleIndices_empty_domain {n classes r d k : ℕ}
    {s : EvaluationSet n classes} (side : ComparisonSide s r d k)
    [IsEmpty (ObservationIndex r d k)] : eligibleIndices side = ∅ :=
  Finset.eq_empty_of_isEmpty _

structure PairReport (rB dB kB rC dC kC : ℕ) where
  baselineIndex : ObservationIndex rB dB kB
  candidateIndex : ObservationIndex rC dC kC
  baselineLoss : ℚ
  candidateLoss : ℚ
  baselineTest : EndpointReport kB
  candidateTest : EndpointReport kC
  lossDifference : ℚ
  testDifference : ℚ
  deriving DecidableEq, Repr

section Comparison

variable {n classes rB dB kB rC dC kC : ℕ} {s : EvaluationSet n classes}
  (baseline : ComparisonSide s rB dB kB) (candidate : ComparisonSide s rC dC kC)

def lossGap (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) : ℚ :=
  candidate.data.loss pair.2 - baseline.data.loss pair.1

/-- Every eligible pair passing the explicit tolerance is retained, regardless of test-error sign. -/
def matchedPairs (tolerance : ℚ) :
    Finset (ObservationIndex rB dB kB × ObservationIndex rC dC kC) :=
  ((eligibleIndices baseline) ×ˢ (eligibleIndices candidate)).filter fun pair =>
    |lossGap baseline candidate pair| ≤ tolerance

@[simp] theorem mem_matchedPairs_iff (tolerance : ℚ)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    pair ∈ matchedPairs baseline candidate tolerance ↔
      pair.1 ∈ eligibleIndices baseline ∧ pair.2 ∈ eligibleIndices candidate ∧
        |candidate.data.loss pair.2 - baseline.data.loss pair.1| ≤ tolerance := by
  unfold matchedPairs
  rw [Finset.mem_filter, Finset.mem_product]
  simp only [and_assoc, lossGap]

theorem matchedPairs_nonempty_iff (tolerance : ℚ) :
    (matchedPairs baseline candidate tolerance).Nonempty ↔
      ∃ b ∈ eligibleIndices baseline, ∃ c ∈ eligibleIndices candidate,
        |candidate.data.loss c - baseline.data.loss b| ≤ tolerance := by
  constructor
  · rintro ⟨⟨b, c⟩, hp⟩
    obtain ⟨hb, hc, hg⟩ := (mem_matchedPairs_iff _ _ _ _).mp hp
    exact ⟨b, hb, c, hc, hg⟩
  · rintro ⟨b, hb, c, hc, hg⟩
    exact ⟨(b, c), (mem_matchedPairs_iff _ _ _ _).mpr ⟨hb, hc, hg⟩⟩

theorem matchedPairs_empty_iff (tolerance : ℚ) :
    matchedPairs baseline candidate tolerance = ∅ ↔
      ∀ b ∈ eligibleIndices baseline, ∀ c ∈ eligibleIndices candidate,
        tolerance < |candidate.data.loss c - baseline.data.loss b| := by
  rw [← Finset.not_nonempty_iff_eq_empty, matchedPairs_nonempty_iff]
  simp only [not_exists, not_and, not_le]

theorem matchedPairs_negative (tolerance : ℚ) (h : tolerance < 0) :
    matchedPairs baseline candidate tolerance = ∅ := by
  apply (matchedPairs_empty_iff _ _ _).mpr
  intro b _ c _
  exact lt_of_lt_of_le h (abs_nonneg _)

theorem matchedPairs_zero (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    pair ∈ matchedPairs baseline candidate 0 ↔
      pair.1 ∈ eligibleIndices baseline ∧ pair.2 ∈ eligibleIndices candidate ∧
        candidate.data.loss pair.2 = baseline.data.loss pair.1 := by
  simp [mem_matchedPairs_iff, abs_nonpos_iff, sub_eq_zero]

theorem matchedPairs_mono {small large : ℚ} (h : small ≤ large) :
    matchedPairs baseline candidate small ⊆ matchedPairs baseline candidate large := by
  intro pair hp
  obtain ⟨hb, hc, hg⟩ := (mem_matchedPairs_iff _ _ _ _).mp hp
  exact (mem_matchedPairs_iff _ _ _ _).mpr ⟨hb, hc, hg.trans h⟩

/-- A numerical tie does not remove a distinct original pair of indices. -/
theorem matchedPairs_tie (tolerance : ℚ)
    {p q : ObservationIndex rB dB kB × ObservationIndex rC dC kC}
    (hp : p ∈ matchedPairs baseline candidate tolerance)
    (hb : q.1 ∈ eligibleIndices baseline) (hc : q.2 ∈ eligibleIndices candidate)
    (he : |lossGap baseline candidate q| = |lossGap baseline candidate p|) :
    q ∈ matchedPairs baseline candidate tolerance := by
  apply (mem_matchedPairs_iff _ _ _ _).mpr
  refine ⟨hb, hc, ?_⟩
  change |lossGap baseline candidate q| ≤ tolerance
  rw [he]
  exact ((mem_matchedPairs_iff _ _ _ _).mp hp).2.2

theorem matchedPairs_empty_left (tolerance : ℚ) (h : eligibleIndices baseline = ∅) :
    matchedPairs baseline candidate tolerance = ∅ := by
  simp [matchedPairs, h]

theorem matchedPairs_empty_right (tolerance : ℚ) (h : eligibleIndices candidate = ∅) :
    matchedPairs baseline candidate tolerance = ∅ := by
  simp [matchedPairs, h]

def pairReport (metric : ClassificationMetric)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    PairReport rB dB kB rC dC kC :=
  let b := reportAt (baseline.data.toExperiment.curves pair.1.1 pair.1.2.1) metric pair.1.2.2
  let c := reportAt (candidate.data.toExperiment.curves pair.2.1 pair.2.2.1) metric pair.2.2.2
  ⟨pair.1, pair.2, baseline.data.loss pair.1, candidate.data.loss pair.2,
    b, c, lossGap baseline candidate pair, c.rate - b.rate⟩

theorem pairReport_preserves (metric : ClassificationMetric)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    (pairReport baseline candidate metric pair).baselineIndex = pair.1 ∧
    (pairReport baseline candidate metric pair).candidateIndex = pair.2 ∧
    (pairReport baseline candidate metric pair).baselineLoss = baseline.data.loss pair.1 ∧
    (pairReport baseline candidate metric pair).candidateLoss = candidate.data.loss pair.2 ∧
    (pairReport baseline candidate metric pair).baselineTest =
      reportAt (baseline.data.toExperiment.curves pair.1.1 pair.1.2.1) metric pair.1.2.2 ∧
    (pairReport baseline candidate metric pair).candidateTest =
      reportAt (candidate.data.toExperiment.curves pair.2.1 pair.2.2.1) metric pair.2.2.2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both reported losses and test rates come from their respective same-index observations. -/
theorem pairReport_observations (metric : ClassificationMetric)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    meanLoss (baseline.data.observations pair.1).batches =
      some (pairReport baseline candidate metric pair).baselineLoss ∧
    meanLoss (candidate.data.observations pair.2).batches =
      some (pairReport baseline candidate metric pair).candidateLoss ∧
    (pairReport baseline candidate metric pair).baselineTest.rate =
      (checkedCounts s (baseline.data.observations pair.1).predictions).rate metric ∧
    (pairReport baseline candidate metric pair).candidateTest.rate =
      (checkedCounts s (candidate.data.observations pair.2).predictions).rate metric := by
  exact ⟨baseline.data.loss_eq_meanLoss _, candidate.data.loss_eq_meanLoss _, rfl, rfl⟩

theorem pairReport_gaps (metric : ClassificationMetric)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    (pairReport baseline candidate metric pair).lossDifference =
      (pairReport baseline candidate metric pair).candidateLoss -
        (pairReport baseline candidate metric pair).baselineLoss ∧
    (pairReport baseline candidate metric pair).testDifference =
      (pairReport baseline candidate metric pair).candidateTest.rate -
        (pairReport baseline candidate metric pair).baselineTest.rate := ⟨rfl, rfl⟩

theorem pairReport_budgets (metric : ClassificationMetric)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    (pairReport baseline candidate metric pair).baselineTest.checkpoint = pair.1.2.2 ∧
    (pairReport baseline candidate metric pair).candidateTest.checkpoint = pair.2.2.2 ∧
    (pairReport baseline candidate metric pair).baselineTest.budget =
      baseline.design.plan.budget pair.1.2.2 ∧
    (pairReport baseline candidate metric pair).candidateTest.budget =
      candidate.design.plan.budget pair.2.2.2 ∧
    (pairReport baseline candidate metric pair).baselineTest.reportedMetric = metric ∧
    (pairReport baseline candidate metric pair).candidateTest.reportedMetric = metric :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem matched_report_eligible (metric : ClassificationMetric) (tolerance : ℚ)
    {pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC}
    (h : pair ∈ matchedPairs baseline candidate tolerance) :
    (pairReport baseline candidate metric pair).baselineTest.checkpoint ∈
      baseline.design.plan.eligible ∧
    (pairReport baseline candidate metric pair).candidateTest.checkpoint ∈
      candidate.design.plan.eligible ∧
    (pairReport baseline candidate metric pair).baselineTest.budget ≤ baseline.design.horizon ∧
    (pairReport baseline candidate metric pair).candidateTest.budget ≤ candidate.design.horizon := by
  obtain ⟨hb, hc, _⟩ := (mem_matchedPairs_iff _ _ _ _).mp h
  exact ⟨((mem_eligibleIndices_iff _ _).mp hb).2,
    ((mem_eligibleIndices_iff _ _).mp hc).2,
    baseline.design.checkpoint_le_horizon _, candidate.design.checkpoint_le_horizon _⟩

theorem testDifference_neg_iff (metric : ClassificationMetric)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    (pairReport baseline candidate metric pair).testDifference < 0 ↔
      ObservedImprovement metric s (baseline.data.observations pair.1).predictions
        (candidate.data.observations pair.2).predictions := by
  change (checkedCounts s _).rate metric - (checkedCounts s _).rate metric < 0 ↔
    (checkedCounts s _).rate metric < (checkedCounts s _).rate metric
  exact sub_neg

end Comparison

structure ComparisonResult {n classes : ℕ} (s : EvaluationSet n classes)
    (rB dB kB rC dC kC : ℕ) where
  baseline : ComparisonSide s rB dB kB
  candidate : ComparisonSide s rC dC kC
  reportedMetric : ClassificationMetric
  tolerance : ℚ
  tolerance_nonneg : 0 ≤ tolerance
  matchingPairs : Finset (ObservationIndex rB dB kB × ObservationIndex rC dC kC)
  reports : (ObservationIndex rB dB kB × ObservationIndex rC dC kC) →
    PairReport rB dB kB rC dC kC

section Result

variable {n classes rB dB kB rC dC kC : ℕ} {s : EvaluationSet n classes}
  (baseline : ComparisonSide s rB dB kB) (candidate : ComparisonSide s rC dC kC)

def compareLoss (metric : ClassificationMetric) (tolerance : ℚ) (h : 0 ≤ tolerance) :
    ComparisonResult s rB dB kB rC dC kC :=
  ⟨baseline, candidate, metric, tolerance, h, matchedPairs baseline candidate tolerance,
    pairReport baseline candidate metric⟩

theorem compareLoss_preserves (metric : ClassificationMetric) (tolerance : ℚ) (h : 0 ≤ tolerance) :
    (compareLoss baseline candidate metric tolerance h).baseline = baseline ∧
    (compareLoss baseline candidate metric tolerance h).candidate = candidate ∧
    (compareLoss baseline candidate metric tolerance h).reportedMetric = metric ∧
    (compareLoss baseline candidate metric tolerance h).tolerance = tolerance ∧
    (compareLoss baseline candidate metric tolerance h).matchingPairs =
      matchedPairs baseline candidate tolerance ∧
    (compareLoss baseline candidate metric tolerance h).reports =
      pairReport baseline candidate metric := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Result

/-! Synthetic examples only. None of these observations are AdamW measurements. -/
namespace Examples

open ExperimentComparisons.Examples (evaluation predictions)
open ExperimentDesign.Examples (grid conditions)

theorem unequal_batch_sizes :
    meanLoss [⟨2, 1 / 2⟩, ⟨1, 2⟩] = some 1 ∧
      ((1 / 2 + 2) / 2 : ℚ) = 5 / 4 := by decide +kernel

theorem append_weighting :
    meanLoss ([⟨2, 1 / 2⟩] ++ [⟨1, 2⟩]) = some ((1 / 2 * 2 + 2 * 1) / (2 + 1)) :=
  meanLoss_append (by decide +kernel) (by decide +kernel)

theorem zero_loss_is_valid : meanLoss [⟨2, 0⟩, ⟨1, 0⟩] = some 0 := by decide +kernel

theorem negative_supplied_loss_not_clamped : meanLoss [⟨1, -1⟩] = some (-1) := by decide +kernel

theorem invalid_batch_lists :
    meanLoss [] = none ∧ meanLoss [⟨0, 0⟩] = none ∧
      meanLoss [⟨2, 1⟩, ⟨0, 0⟩] = none := by decide +kernel

def baselinePlan : CheckpointPlan .epochs 2 where
  budget i := i.val + 1
  budget_nonneg := by decide +kernel
  budget_monotone := by decide +kernel
  eligible := Finset.univ

/-- Equal budget coordinates remain separate chronological checkpoints. -/
def candidatePlan : CheckpointPlan .updates 2 where
  budget _ := 3
  budget_nonneg := by decide +kernel
  budget_monotone := by decide +kernel
  eligible := Finset.univ

def baselineDesign : Design .epochs 2 :=
  ⟨baselinePlan, 2, by decide, by decide +kernel, .earliestBest .top1,
    { conditions with trainingExamples := 3 }⟩

def candidateDesign : Design .updates 2 :=
  ⟨candidatePlan, 3, by decide, by decide +kernel, .finalEligible,
    { conditions with trainingExamples := 3 }⟩

def sizes {r d k : ℕ} : ObservationIndex r d k → List ℕ := fun _ => [2, 1]

def baselineEntries : ObservationIndex 1 1 2 → ResultEntry (CheckpointObservation 4 6) :=
  fun i => ⟨.complete, some ⟨
    if i.2.2 = 0 then [⟨2, 1 / 2⟩, ⟨1, 2⟩] else [⟨2, 2⟩, ⟨1, 2⟩],
    if i.2.2 = 0 then predictions 3 0 else predictions 1 1⟩⟩

def candidateEntries : ObservationIndex 2 1 2 → ResultEntry (CheckpointObservation 4 6) :=
  fun i => ⟨.complete, some ⟨[⟨2, 5 / 4⟩, ⟨1, 5 / 4⟩],
    if i.1 = 0 then predictions 2 0 else predictions 4 0⟩⟩

theorem baseline_complete : acceptsEntries sizes baselineEntries = true := by decide +kernel
theorem candidate_complete : acceptsEntries sizes candidateEntries = true := by decide +kernel

def baseline : ComparisonSide evaluation 1 1 2 :=
  ⟨.epochs, baselineDesign, grid 1 1, sizes,
    LossExperiment.ofEntries .adam .l2 baselineEntries baseline_complete, Finset.univ⟩

def candidate : ComparisonSide evaluation 2 1 2 :=
  ⟨.updates, candidateDesign, grid 2 1, sizes,
    LossExperiment.ofEntries .adamw .normalizedDecay candidateEntries candidate_complete,
    Finset.univ⟩

theorem nonzero_comparison_retains_budgets :
    let result := compareLoss baseline candidate .top1 (1 / 4) (by decide +kernel)
    let r := result.reports ((0, 0, 0), (0, 0, 0))
    (r.baselineLoss, r.candidateLoss, r.lossDifference, r.testDifference) =
      ((1 : ℚ), 5 / 4, 1 / 4, -(1 / 4)) ∧
    (result.baseline.unit, r.baselineTest.budget, result.candidate.unit, r.candidateTest.budget) =
      (.epochs, 1, .updates, 3) ∧
    (result.baseline.data.method, result.candidate.data.method,
      result.baseline.data.coefficientConvention, result.candidate.data.coefficientConvention) =
      (.adam, .adamw, .l2, .normalizedDecay) := by decide +kernel

theorem all_four_ties_retained :
    matchedPairs baseline candidate (1 / 4) =
      {((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 1)),
       ((0, 0, 0), (1, 0, 0)), ((0, 0, 0), (1, 0, 1))} := by decide +kernel

theorem both_test_gap_signs :
    (pairReport baseline candidate .top1 ((0, 0, 0), (0, 0, 0))).testDifference = -(1 / 4) ∧
    (pairReport baseline candidate .top1 ((0, 0, 0), (1, 0, 0))).testDifference = 1 / 4 := by
  decide +kernel

theorem tolerance_changes_only_query :
    matchedPairs baseline candidate 0 = ∅ ∧
    (matchedPairs baseline candidate (1 / 4)).card = 4 ∧
    (matchedPairs baseline candidate (3 / 4)).card = 8 ∧
    matchedPairs baseline candidate (-1) = ∅ := by decide +kernel

theorem zero_tolerance_retains_all_equal_loss_pairs :
    matchedPairs candidate candidate 0 =
      (eligibleIndices candidate) ×ˢ (eligibleIndices candidate) := by decide +kernel

/-- The lowest loss and lowest test error are at different checkpoints. -/
theorem independent_minima_not_paired :
    baseline.data.loss (0, 0, 0) = 1 ∧ baseline.data.loss (0, 0, 1) = 2 ∧
    (pairReport baseline candidate .top1 ((0, 0, 0), (0, 0, 0))).baselineTest.rate = 3 / 4 ∧
    (pairReport baseline candidate .top1 ((0, 0, 1), (0, 0, 0))).baselineTest.rate = 1 / 4 := by
  decide +kernel

theorem no_observation_combines_independent_minima :
    ¬ ∃ i : ObservationIndex 1 1 2, baseline.data.loss i = 1 ∧
      (checkedCounts evaluation (baseline.data.observations i).predictions).rate .top1 = 1 / 4 := by
  decide +kernel

theorem top1_selection_keeps_same_checkpoint_loss_and_top5 :
    baseline.data.toExperiment.checkpoint (by decide) 0 0 = 1 ∧
    baseline.data.loss (0, 0, baseline.data.toExperiment.checkpoint (by decide) 0 0) = 2 ∧
    (baseline.data.toExperiment.report (by decide) .top5 (0, 0)).rate = 1 / 4 ∧
    (baseline.data.toExperiment.curves 0 0).selectedCheckpoint .top5 = some 0 := by
  decide +kernel

def missingEntries : ObservationIndex 1 1 2 → ResultEntry (CheckpointObservation 4 6) :=
  fun i => if i.2.2 = 1 then ⟨.complete, none⟩ else baselineEntries i

def failedEntries : ObservationIndex 1 1 2 → ResultEntry (CheckpointObservation 4 6) :=
  fun i => if i.2.2 = 1 then { baselineEntries i with status := .failed } else baselineEntries i

def earlyOnlyDesign : Design .epochs 2 :=
  { baselineDesign with plan := { baselinePlan with eligible := {0} } }

theorem missing_and_failed_rejected :
    acceptsEntries sizes missingEntries = false ∧ acceptsEntries sizes failedEntries = false ∧
    (1 : Fin 2) ∉ earlyOnlyDesign.plan.eligible := by decide +kernel

theorem ineligible_missing_still_no_import :
    LossExperiment.importEntries (s := evaluation) (design := earlyOnlyDesign) (grid := grid 1 1)
      (batchSizes := sizes) .adam .l2 missingEntries = none :=
  (LossExperiment.importEntries_none_iff _ _ _).mpr missing_and_failed_rejected.1

def reducedEntries : ObservationIndex 1 1 1 → ResultEntry (CheckpointObservation 4 6) :=
  fun i => missingEntries (i.1, i.2.1, 0)

/-- A separately supplied smaller domain can pass; original-domain commitment is external. -/
theorem reduced_domain_can_pass :
    acceptsEntries sizes missingEntries = false ∧ acceptsEntries sizes reducedEntries = true := by
  decide +kernel

def droppedBatch : ObservationIndex 1 1 1 → ResultEntry (CheckpointObservation 4 6) :=
  fun _ => ⟨.complete, some ⟨[⟨2, 1⟩], predictions 0 0⟩⟩

theorem dropped_batch_rejected_but_smaller_declaration_passes :
    acceptsEntries sizes droppedBatch = false ∧
      acceptsEntries (fun _ => [2]) droppedBatch = true := by decide +kernel

def emptyBatchEntry : ObservationIndex 1 1 1 → ResultEntry (CheckpointObservation 4 6) :=
  fun _ => ⟨.complete, some ⟨[], predictions 0 0⟩⟩

def zeroBatchEntry : ObservationIndex 1 1 1 → ResultEntry (CheckpointObservation 4 6) :=
  fun _ => ⟨.complete, some ⟨[⟨2, 1⟩, ⟨0, 0⟩], predictions 0 0⟩⟩

theorem invalid_observations_rejected_even_with_matching_size_declarations :
    acceptsEntries (fun _ => []) emptyBatchEntry = false ∧
      acceptsEntries (fun _ => [2, 0]) zeroBatchEntry = false := by decide +kernel

theorem every_noncomplete_status_rejected_with_payload :
    ∀ status : RunStatus, status ≠ .complete →
      acceptsEntries sizes (fun i : ObservationIndex 1 1 2 =>
        { baselineEntries i with status := status }) = false := by
  intro status hs
  exact rejects_status _ (0, 0, 0) hs

def emptyConfigurations : ComparisonSide evaluation 1 1 2 :=
  { baseline with configurations := ∅ }

def emptyCheckpoints : ComparisonSide evaluation 1 1 2 :=
  ⟨.epochs, { baselineDesign with plan := { baselinePlan with eligible := ∅ } }, grid 1 1, sizes,
    LossExperiment.ofEntries .adam .l2 baselineEntries baseline_complete, Finset.univ⟩

theorem empty_eligibility_has_no_pairs :
    matchedPairs emptyConfigurations candidate 10 = ∅ ∧
      matchedPairs baseline emptyCheckpoints 10 = ∅ := by decide +kernel

def emptyEntries : ObservationIndex 0 1 2 → ResultEntry (CheckpointObservation 4 6) :=
  fun i => Fin.elim0 i.1

theorem empty_domain_completion : acceptsEntries sizes emptyEntries = true := by decide

def emptyGrid : ComparisonSide evaluation 0 1 2 :=
  ⟨.epochs, baselineDesign, grid 0 1, sizes,
    LossExperiment.ofEntries .adam .l2 emptyEntries empty_domain_completion, Finset.univ⟩

theorem empty_domain_has_no_pairs : matchedPairs emptyGrid candidate 10 = ∅ :=
  matchedPairs_empty_left _ _ _ (eligibleIndices_empty_domain _)

end Examples

end AdamW.MatchedLoss
