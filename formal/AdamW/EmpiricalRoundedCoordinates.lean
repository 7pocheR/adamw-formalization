import AdamW.EmpiricalRoundedSlices

/-! Finite coordinate comparisons on the retained rounded reports of one
complete original paired input. Domains are query restrictions on that input,
not filters applied before import. Exact references use the same selected
endpoints. Each cell retains its own budget; no protocol equality is inferred. -/

namespace AdamW.EmpiricalRoundedCoordinates

open ExperimentComparisons ExperimentDesign MatchedLoss
open EmpiricalRoundedSlices (Slices importSlices)

variable {n classes r d k trainBatches testBatches : Nat}
  {expected : EvaluationSet n classes}

/-- The original input and report metric are indices of the query. Original
data correspondence is derived from `importQuery`, not from this constructor. -/
structure Query (input : EmpiricalPairedComparison.Input expected r d k
    trainBatches testBatches) (metric : ClassificationMetric) where
  slices : Slices input metric
  learningRates : Finset (Fin r)
  decays : Finset (Fin d)
  baseRate : Fin r
  baseDecay : Fin d

def importQuery (input : EmpiricalPairedComparison.Input expected r d k
    trainBatches testBatches) (metric : ClassificationMetric)
    (A : Finset (Fin r)) (D : Finset (Fin d)) (a₀ : Fin r) (b₀ : Fin d) :
    Option (Query input metric) :=
  (importSlices input metric).map fun slices => ⟨slices, A, D, a₀, b₀⟩

theorem importQuery_sound (input : EmpiricalPairedComparison.Input expected r d k
    trainBatches testBatches) (metric : ClassificationMetric)
    (A : Finset (Fin r)) (D : Finset (Fin d)) (a₀ : Fin r) (b₀ : Fin d)
    (q : Query input metric) (accepted : importQuery input metric A D a₀ b₀ = some q) :
    importSlices input metric = some q.slices ∧
      q.learningRates = A ∧ q.decays = D ∧ q.baseRate = a₀ ∧ q.baseDecay = b₀ := by
  unfold importQuery at accepted
  cases result : importSlices input metric with
  | none => simp [result] at accepted
  | some slices =>
      simp only [result, Option.map_some, Option.some.injEq] at accepted
      cases accepted
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

namespace Query

variable {input : EmpiricalPairedComparison.Input expected r d k trainBatches testBatches}
  {metric : ClassificationMetric}

def rateAlternatives (q : Query input metric) := q.learningRates.erase q.baseRate
def decayAlternatives (q : Query input metric) := q.decays.erase q.baseDecay
def report (q : Query input metric) (cell : Fin r × Fin d) :=
  q.slices.selected.report metric cell
def error (q : Query input metric) (a : Fin r) (b : Fin d) : Rat :=
  (q.report (a, b)).value
def rateChanges (q : Query input metric) (a : Fin r) : Rat :=
  q.error a q.baseDecay - q.error q.baseRate q.baseDecay
def decayChanges (q : Query input metric) (b : Fin d) : Rat :=
  q.error q.baseRate b - q.error q.baseRate q.baseDecay
def jointChanges (q : Query input metric) (cell : Fin r × Fin d) : Rat :=
  q.error cell.1 cell.2 - q.error q.baseRate q.baseDecay

def improvingJointPairs (q : Query input metric) : Finset (Fin r × Fin d) :=
  (q.rateAlternatives ×ˢ q.decayAlternatives).filter fun cell => q.jointChanges cell < 0

def check (q : Query input metric) : Bool :=
  decide (q.baseRate ∈ q.learningRates ∧ q.baseDecay ∈ q.decays ∧
    (∀ a ∈ q.rateAlternatives, 0 < q.rateChanges a) ∧
    (∀ b ∈ q.decayAlternatives, 0 < q.decayChanges b) ∧
    q.improvingJointPairs.Nonempty)

def budget (q : Query input metric) (cell : Fin r × Fin d) : Rat := q.slices.budget cell

/-- Candidate budget first, base budget second, without an equality guard. -/
def jointBudgets (q : Query input metric) (cell : Fin r × Fin d) : Rat × Rat :=
  (q.budget cell, q.budget (q.baseRate, q.baseDecay))

def exactJointChanges (q : Query input metric) (cell : Fin r × Fin d) : Rat :=
  (q.report cell).exact - (q.report (q.baseRate, q.baseDecay)).exact

/-- Computed signed discrepancy difference, in candidate-minus-base order. -/
def discrepancyChanges (q : Query input metric) (cell : Fin r × Fin d) : Rat :=
  (q.report cell).discrepancy - (q.report (q.baseRate, q.baseDecay)).discrepancy

theorem rounded_changes (q : Query input metric) (a : Fin r) (b : Fin d) :
    q.rateChanges a = (q.report (a, q.baseDecay)).value -
      (q.report (q.baseRate, q.baseDecay)).value ∧
    q.decayChanges b = (q.report (q.baseRate, b)).value -
      (q.report (q.baseRate, q.baseDecay)).value ∧
    q.jointChanges (a, b) = (q.report (a, b)).value -
      (q.report (q.baseRate, q.baseDecay)).value := ⟨rfl, rfl, rfl⟩

@[simp] theorem mem_improvingJointPairs_iff (q : Query input metric) (cell : Fin r × Fin d) :
    cell ∈ q.improvingJointPairs ↔ cell.1 ∈ q.rateAlternatives ∧
      cell.2 ∈ q.decayAlternatives ∧ q.jointChanges cell < 0 := by
  simp [improvingJointPairs, and_assoc]

theorem check_iff (q : Query input metric) :
    q.check = true ↔ q.baseRate ∈ q.learningRates ∧ q.baseDecay ∈ q.decays ∧
      (∀ a ∈ q.rateAlternatives, 0 < q.rateChanges a) ∧
      (∀ b ∈ q.decayAlternatives, 0 < q.decayChanges b) ∧
      ∃ a ∈ q.rateAlternatives, ∃ b ∈ q.decayAlternatives, q.jointChanges (a, b) < 0 := by
  simp only [check, decide_eq_true_eq]
  have he : q.improvingJointPairs.Nonempty ↔
      ∃ a ∈ q.rateAlternatives, ∃ b ∈ q.decayAlternatives, q.jointChanges (a, b) < 0 := by
    constructor
    · rintro ⟨⟨a, b⟩, member⟩
      obtain ⟨ha, hb, less⟩ := (q.mem_improvingJointPairs_iff _).mp member
      exact ⟨a, ha, b, hb, less⟩
    · rintro ⟨a, ha, b, hb, less⟩
      exact ⟨(a, b), (q.mem_improvingJointPairs_iff _).mpr ⟨ha, hb, less⟩⟩
  rw [he]

theorem empty_alternatives (q : Query input metric)
    (empty : q.rateAlternatives = ∅ ∨ q.decayAlternatives = ∅) :
    q.improvingJointPairs = ∅ ∧ q.check = false := by
  have he : q.improvingJointPairs = ∅ := by
    rcases empty with he | he <;> simp [improvingJointPairs, he]
  exact ⟨he, by simp [check, he]⟩

theorem empty_domain (q : Query input metric)
    (empty : q.learningRates = ∅ ∨ q.decays = ∅) : q.check = false := by
  rcases empty with he | he <;> simp [check, he]

theorem missing_base (q : Query input metric)
    (missing : q.baseRate ∉ q.learningRates ∨ q.baseDecay ∉ q.decays) : q.check = false := by
  rcases missing with hm | hm <;> simp [check, hm]

theorem no_improving_pairs_iff (q : Query input metric) :
    q.improvingJointPairs = ∅ ↔
      ∀ a ∈ q.rateAlternatives, ∀ b ∈ q.decayAlternatives, 0 ≤ q.jointChanges (a, b) := by
  constructor
  · intro empty a ha b hb
    apply le_of_not_gt
    intro less
    have member := (q.mem_improvingJointPairs_iff (a, b)).mpr ⟨ha, hb, less⟩
    rw [empty] at member
    exact Finset.notMem_empty _ member
  · intro nonnegative
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro cell member
    obtain ⟨ha, hb, less⟩ := (q.mem_improvingJointPairs_iff cell).mp member
    exact (not_lt_of_ge (nonnegative cell.1 ha cell.2 hb)) less

theorem no_improvement (q : Query input metric)
    (nonnegative : ∀ a ∈ q.rateAlternatives, ∀ b ∈ q.decayAlternatives,
      0 ≤ q.jointChanges (a, b)) : q.check = false := by
  have empty := q.no_improving_pairs_iff.mpr nonnegative
  simp [check, empty]

theorem nonpositive_single_rejects (q : Query input metric)
    (nonpositive : (∃ a ∈ q.rateAlternatives, q.rateChanges a ≤ 0) ∨
      (∃ b ∈ q.decayAlternatives, q.decayChanges b ≤ 0)) : q.check = false := by
  cases checked : q.check with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨_, _, rates, decays, _⟩ := q.check_iff.mp checked
      rcases nonpositive with ⟨a, ha, h⟩ | ⟨b, hb, h⟩
      · exact (not_lt_of_ge h) (rates a ha)
      · exact (not_lt_of_ge h) (decays b hb)

theorem improving_pairs_retain_ties (q : Query input metric) (left right : Fin r × Fin d)
    (member : left ∈ q.improvingJointPairs)
    (rate : right.1 ∈ q.rateAlternatives) (decay : right.2 ∈ q.decayAlternatives)
    (same : (q.report right).value = (q.report left).value) :
    right ∈ q.improvingJointPairs := by
  have less := (q.mem_improvingJointPairs_iff left).mp member
  apply (q.mem_improvingJointPairs_iff right).mpr
  refine ⟨rate, decay, ?_⟩
  simpa only [jointChanges, error, same] using less.2.2

/-- A passing query has alternatives on both axes, not just vacuous universal comparisons. -/
theorem alternatives_nonempty (q : Query input metric) (checked : q.check = true) :
    q.rateAlternatives.Nonempty ∧ q.decayAlternatives.Nonempty := by
  obtain ⟨_, _, _, _, a, ha, b, hb, _⟩ := q.check_iff.mp checked
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

/-- An ambient empty axis cannot supply a base coordinate. An empty restriction
on an inhabited axis instead yields `check = false`. -/
theorem ambient_axes_nonempty (q : Query input metric) : 0 < r ∧ 0 < d :=
  ⟨lt_of_le_of_lt (Nat.zero_le q.baseRate.val) q.baseRate.isLt,
    lt_of_le_of_lt (Nat.zero_le q.baseDecay.val) q.baseDecay.isLt⟩

private theorem singleton_minimizers {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (f : ι → Rat) (a₀ : ι) (base : a₀ ∈ A)
    (strict : ∀ a ∈ A.erase a₀, 0 < f a - f a₀) : minimizers A f = {a₀} := by
  ext a
  rw [mem_minimizers_iff, Finset.mem_singleton]
  constructor
  · intro minimum
    by_contra different
    exact (not_lt_of_ge (minimum.2 a₀ base))
      (sub_pos.mp (strict a (Finset.mem_erase.mpr ⟨different, minimum.1⟩)))
  · intro same
    subst a
    refine ⟨base, fun b hb => ?_⟩
    by_cases equal : b = a₀
    · simp [equal]
    · exact le_of_lt (sub_pos.mp (strict b (Finset.mem_erase.mpr ⟨equal, hb⟩)))

theorem restricted_axis_minimizers (q : Query input metric) (checked : q.check = true) :
    minimizers q.learningRates (fun a => q.error a q.baseDecay) = {q.baseRate} ∧
      minimizers q.decays (fun b => q.error q.baseRate b) = {q.baseDecay} := by
  obtain ⟨ha, hb, rates, decays, _⟩ := q.check_iff.mp checked
  exact ⟨singleton_minimizers _ _ _ ha rates, singleton_minimizers _ _ _ hb decays⟩

theorem base_not_restricted_grid_minimizer (q : Query input metric) (checked : q.check = true) :
    (q.baseRate, q.baseDecay) ∉
      minimizers (q.learningRates ×ˢ q.decays) (fun cell => q.error cell.1 cell.2) := by
  obtain ⟨_, _, _, _, a, ha, b, hb, less⟩ := q.check_iff.mp checked
  intro member
  have bound := ((mem_minimizers_iff _ _ _).mp member).2 (a, b)
    (Finset.mem_product.mpr ⟨(Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp hb).2⟩)
  exact (not_lt_of_ge bound) (sub_neg.mp less)

theorem base_not_grid_minimizer (q : Query input metric) (checked : q.check = true) :
    (q.baseRate, q.baseDecay) ∉ q.slices.selected.configurations metric := by
  obtain ⟨_, _, _, _, a, _, b, _, less⟩ := q.check_iff.mp checked
  intro member
  have bound := ((q.slices.selected.configurations_iff metric _).mp member).2
    (a, b) (Finset.mem_univ _)
  exact (not_lt_of_ge bound) (sub_neg.mp less)

/-- Only complete declared axes license the full slice-minimizer conclusions. -/
theorem full_axis_consequences (q : Query input metric) (checked : q.check = true)
    (rates : q.learningRates = Finset.univ) (decays : q.decays = Finset.univ) :
    q.slices.bestRates q.baseDecay = {q.baseRate} ∧
      q.slices.bestDecays q.baseRate = {q.baseDecay} ∧
      (q.baseRate, q.baseDecay) ∉ q.slices.selected.configurations metric := by
  obtain ⟨hr, hd⟩ := q.restricted_axis_minimizers checked
  rw [rates] at hr
  rw [decays] at hd
  exact ⟨hr, hd, q.base_not_grid_minimizer checked⟩

end Query

/-- `none` means the original import failed; `some false` is a computed
negative answer on an accepted original input. -/
def checkInput (input : EmpiricalPairedComparison.Input expected r d k trainBatches testBatches)
    (metric : ClassificationMetric) (A : Finset (Fin r)) (D : Finset (Fin d))
    (a₀ : Fin r) (b₀ : Fin d) : Option Bool :=
  (importQuery input metric A D a₀ b₀).map Query.check

theorem checkInput_true_iff
    (input : EmpiricalPairedComparison.Input expected r d k trainBatches testBatches)
    (metric : ClassificationMetric) (A : Finset (Fin r)) (D : Finset (Fin d))
    (a₀ : Fin r) (b₀ : Fin d) :
    checkInput input metric A D a₀ b₀ = some true ↔
      ∃ q : Query input metric, importQuery input metric A D a₀ b₀ = some q ∧
        q.baseRate ∈ q.learningRates ∧ q.baseDecay ∈ q.decays ∧
        (∀ a ∈ q.rateAlternatives, 0 < q.rateChanges a) ∧
        (∀ b ∈ q.decayAlternatives, 0 < q.decayChanges b) ∧
        ∃ a ∈ q.rateAlternatives, ∃ b ∈ q.decayAlternatives, q.jointChanges (a, b) < 0 := by
  cases result : importQuery input metric A D a₀ b₀ with
  | none => simp [checkInput, result]
  | some q => simp [checkInput, result, q.check_iff]

section Original

variable (input : EmpiricalPairedComparison.Input expected r d k trainBatches testBatches)
  (metric : ClassificationMetric) (A : Finset (Fin r)) (D : Finset (Fin d))
  (a₀ : Fin r) (b₀ : Fin d) (q : Query input metric)
  (accepted : importQuery input metric A D a₀ b₀ = some q)

include accepted

theorem original_selection : input.select = some q.slices.selected :=
  EmpiricalRoundedSlices.importSlices_sound _ _ _
    (importQuery_sound _ _ _ _ _ _ _ accepted).1

theorem original_complete (i : ObservationIndex r d k) :
    (input.entries i).status = .complete :=
  EmpiricalRoundedSlices.original_complete _ _ _
    (importQuery_sound _ _ _ _ _ _ _ accepted).1 i

theorem original_pair (i : ObservationIndex r d k) :
    (input.entries i).status = .complete ∧ ∃ raw, (input.entries i).payload = some raw ∧
      EmpiricalLossExperiment.projectObservation expected i.1.val i.2.1.val
        (input.startEpoch + i.2.2.val) (input.sizes i) raw = some (q.slices.selected.pairs i) :=
  EmpiricalPairedSelection.original_pair _ _ _ _ _ _ _ _ _
    (original_selection _ _ _ _ _ _ _ accepted) i

theorem original_entry (i : ObservationIndex r d k) :
    EmpiricalLossExperiment.projectEntry expected i.1.val i.2.1.val
      (input.startEpoch + i.2.2.val) (input.sizes i) (input.entries i) =
        some (q.slices.selected.pairs i) := by
  have imported := EmpiricalPairedSelection.importSelected_sound _ _ _ _ _ _ _ _ _
    (original_selection _ _ _ _ _ _ _ accepted)
  exact (EmpiricalPairedSelection.projectPairs_sound _ _ _ _ _ imported.2.1 i).2

theorem original_selected_report (cell : Fin r × Fin d) :
    (input.entries (cell.1, cell.2, q.slices.selected.endpoint cell)).status = .complete ∧
      ∃ raw, (input.entries (cell.1, cell.2, q.slices.selected.endpoint cell)).payload = some raw ∧
        (q.report cell).originalWord = raw.test.final metric ∧
        BinaryFloat.toRat (raw.test.final metric) = some (q.report cell).value ∧
        (q.report cell).exact = 100 * (checkedCounts expected
          (q.slices.selected.experiment.observations
            (cell.1, cell.2, q.slices.selected.endpoint cell)).predictions).rate metric ∧
        (q.report cell).discrepancy = (q.report cell).value - (q.report cell).exact :=
  EmpiricalRoundedSlices.original_selected_report _ _ _
    (importQuery_sound _ _ _ _ _ _ _ accepted).1 cell

/-- Loss readings remain available at every original index, including those
not selected for any coordinate comparison. -/
theorem original_loss (i : ObservationIndex r d k) :
    ∃ result, q.slices.selected.lossRead i = some result ∧
      result.exact = q.slices.selected.experiment.loss i ∧
      result.discrepancy = result.value - result.exact ∧
      ∃ raw, (input.entries i).status = .complete ∧ (input.entries i).payload = some raw ∧
        result.originalWord = raw.lossFinal ∧
        BinaryFloat.toRat raw.lossFinal = some result.value :=
  input.original_loss _ (original_selection _ _ _ _ _ _ _ accepted) i

theorem original_budget (cell : Fin r × Fin d) :
    q.budget cell = ((input.startEpoch + (q.slices.selected.endpoint cell).val : Nat) : Rat) :=
  EmpiricalRoundedSlices.original_budget _ _ _
    (importQuery_sound _ _ _ _ _ _ _ accepted).1 cell

theorem original_jointBudgets (cell : Fin r × Fin d) :
    q.jointBudgets cell =
      (((input.startEpoch + (q.slices.selected.endpoint cell).val : Nat) : Rat),
        ((input.startEpoch +
          (q.slices.selected.endpoint (q.baseRate, q.baseDecay)).val : Nat) : Rat)) := by
  exact Prod.ext (original_budget _ _ _ _ _ _ _ accepted cell)
    (original_budget _ _ _ _ _ _ _ accepted (q.baseRate, q.baseDecay))

omit accepted in
theorem endpoint_preserved (cell : Fin r × Fin d) :
    EmpiricalPairedSelection.endpointIndex input.design.rule input.design.plan.eligible
      (fun i => q.slices.selected.pairs (cell.1, cell.2, i)) =
        some (q.slices.selected.endpoint cell) :=
  EmpiricalPairedSelection.chosenEndpoint_returned _ _ _ _

theorem original_endpoint_word_scan (selectionMetric : ClassificationMetric)
    (rule : input.design.rule = .earliestBest selectionMetric) (cell : Fin r × Fin d) :
    BinaryCheckpointScan.indexed input.design.plan.eligible
      (fun i => ((q.slices.selected.pairs (cell.1, cell.2, i)).test.metric selectionMetric).originalWord) =
        some (q.slices.selected.endpoint cell) :=
  EmpiricalPairedSelection.endpoint_original_word_scan _ _ _ _ _ _ _ _ _
    (original_selection _ _ _ _ _ _ _ accepted) selectionMetric rule cell

theorem discrepancy (cell : Fin r × Fin d) :
    (q.report cell).discrepancy = (q.report cell).value - (q.report cell).exact :=
  EmpiricalRoundedSlices.discrepancy _ _ _
    (importQuery_sound _ _ _ _ _ _ _ accepted).1 cell

theorem exact_difference (left right : Fin r × Fin d) :
    (q.report left).exact - (q.report right).exact =
      ((q.report left).value - (q.report right).value) -
        ((q.report left).discrepancy - (q.report right).discrepancy) := by
  have hl := discrepancy _ _ _ _ _ _ _ accepted left
  have hr := discrepancy _ _ _ _ _ _ _ accepted right
  linarith

theorem exact_comparison_iff (left right : Fin r × Fin d) :
    (q.report left).exact ≤ (q.report right).exact ↔
      (q.report left).value - (q.report right).value ≤
        (q.report left).discrepancy - (q.report right).discrepancy :=
  EmpiricalRoundedSlices.exact_comparison_iff _ _ _
    (importQuery_sound _ _ _ _ _ _ _ accepted).1 left right

theorem exact_strict_comparison_iff (left right : Fin r × Fin d) :
    (q.report left).exact < (q.report right).exact ↔
      (q.report left).value - (q.report right).value <
        (q.report left).discrepancy - (q.report right).discrepancy := by
  have h := exact_difference _ _ _ _ _ _ _ accepted left right
  constructor <;> intro less <;> linarith

theorem exact_jointChanges (cell : Fin r × Fin d) :
    q.exactJointChanges cell = q.jointChanges cell - q.discrepancyChanges cell :=
  exact_difference _ _ _ _ _ _ _ accepted cell (q.baseRate, q.baseDecay)

/-- Rounded negativity alone is insufficient: this computed correction is
necessary and sufficient for exact-count improvement at the same endpoints. -/
theorem exact_joint_improvement_iff (cell : Fin r × Fin d) :
    q.exactJointChanges cell < 0 ↔ q.jointChanges cell < q.discrepancyChanges cell := by
  rw [exact_jointChanges _ _ _ _ _ _ _ accepted cell, sub_neg]

theorem exact_rate_worse_iff (a : Fin r) :
    (q.report (q.baseRate, q.baseDecay)).exact < (q.report (a, q.baseDecay)).exact ↔
      q.discrepancyChanges (a, q.baseDecay) < q.rateChanges a := by
  have h := exact_jointChanges _ _ _ _ _ _ _ accepted (a, q.baseDecay)
  change (q.report (a, q.baseDecay)).exact - (q.report (q.baseRate, q.baseDecay)).exact =
    q.rateChanges a - q.discrepancyChanges (a, q.baseDecay) at h
  constructor <;> intro less <;> linarith

theorem exact_decay_worse_iff (b : Fin d) :
    (q.report (q.baseRate, q.baseDecay)).exact < (q.report (q.baseRate, b)).exact ↔
      q.discrepancyChanges (q.baseRate, b) < q.decayChanges b := by
  have h := exact_jointChanges _ _ _ _ _ _ _ accepted (q.baseRate, b)
  change (q.report (q.baseRate, b)).exact - (q.report (q.baseRate, q.baseDecay)).exact =
    q.decayChanges b - q.discrepancyChanges (q.baseRate, b) at h
  constructor <;> intro less <;> linarith

theorem improving_pair_exact_bound (cell : Fin r × Fin d)
    (member : cell ∈ q.improvingJointPairs) :
    q.exactJointChanges cell < -q.discrepancyChanges cell := by
  have less := (q.mem_improvingJointPairs_iff cell).mp member
  have h := exact_jointChanges _ _ _ _ _ _ _ accepted cell
  linarith [less.2.2]

end Original

/-- A computed positive answer on full declared axes yields the complete
original selection and its rounded axis/grid consequences together. -/
theorem checkInput_full_axis_consequences
    (input : EmpiricalPairedComparison.Input expected r d k trainBatches testBatches)
    (metric : ClassificationMetric) (a₀ : Fin r) (b₀ : Fin d)
    (computed : checkInput input metric Finset.univ Finset.univ a₀ b₀ = some true) :
    ∃ q : Query input metric,
      importQuery input metric Finset.univ Finset.univ a₀ b₀ = some q ∧
      input.select = some q.slices.selected ∧
      (∀ i, (input.entries i).status = .complete) ∧
      q.slices.bestRates b₀ = {a₀} ∧ q.slices.bestDecays a₀ = {b₀} ∧
      (a₀, b₀) ∉ q.slices.selected.configurations metric := by
  obtain ⟨q, imported, meaning⟩ := (checkInput_true_iff _ _ _ _ _ _).mp computed
  obtain ⟨_, rates, decays, baseRate, baseDecay⟩ := importQuery_sound _ _ _ _ _ _ _ imported
  obtain ⟨hr, hd, hg⟩ := q.full_axis_consequences (q.check_iff.mpr meaning) rates decays
  rw [baseRate, baseDecay] at hr hd hg
  exact ⟨q, imported, original_selection _ _ _ _ _ _ _ imported,
    fun i => original_complete _ _ _ _ _ _ _ imported i, hr, hd, hg⟩

section Rejection

variable (input : EmpiricalPairedComparison.Input expected r d k trainBatches testBatches)
  (metric : ClassificationMetric) (A : Finset (Fin r)) (D : Finset (Fin d))
  (a₀ : Fin r) (b₀ : Fin d)

theorem rejects_missing (i : ObservationIndex r d k)
    (missing : (input.entries i).payload = none) :
    importQuery input metric A D a₀ b₀ = none := by
  rw [importQuery, EmpiricalRoundedSlices.rejects_missing input metric i missing]
  rfl

theorem rejects_failed (i : ObservationIndex r d k)
    (failed : (input.entries i).status ≠ .complete) :
    importQuery input metric A D a₀ b₀ = none := by
  cases result : importQuery input metric A D a₀ b₀ with
  | none => rfl
  | some q => exact False.elim (failed (original_complete _ _ _ _ _ _ _ result i))

theorem rejects_malformed (i : ObservationIndex r d k)
    (malformed : EmpiricalLossExperiment.projectEntry expected i.1.val i.2.1.val
      (input.startEpoch + i.2.2.val) (input.sizes i) (input.entries i) = none) :
    importQuery input metric A D a₀ b₀ = none := by
  cases result : importQuery input metric A D a₀ b₀ with
  | none => rfl
  | some q =>
      have preserved := original_entry _ _ _ _ _ _ _ result i
      rw [malformed] at preserved
      cases preserved

theorem rejects_empty_eligible (empty : input.design.plan.eligible = ∅) :
    importQuery input metric A D a₀ b₀ = none := by
  cases result : importQuery input metric A D a₀ b₀ with
  | none => rfl
  | some q =>
      have nonempty := q.slices.selected.eligible
      rw [empty] at nonempty
      exact False.elim (Finset.not_nonempty_empty nonempty)

end Rejection

#print axioms importQuery_sound
#print axioms Query.rounded_changes
#print axioms Query.mem_improvingJointPairs_iff
#print axioms Query.check_iff
#print axioms Query.empty_alternatives
#print axioms Query.empty_domain
#print axioms Query.missing_base
#print axioms Query.no_improving_pairs_iff
#print axioms Query.no_improvement
#print axioms Query.nonpositive_single_rejects
#print axioms Query.improving_pairs_retain_ties
#print axioms Query.alternatives_nonempty
#print axioms Query.ambient_axes_nonempty
#print axioms Query.restricted_axis_minimizers
#print axioms Query.base_not_restricted_grid_minimizer
#print axioms Query.base_not_grid_minimizer
#print axioms Query.full_axis_consequences
#print axioms checkInput_true_iff
#print axioms original_selection
#print axioms original_complete
#print axioms original_pair
#print axioms original_entry
#print axioms original_selected_report
#print axioms original_loss
#print axioms original_budget
#print axioms original_jointBudgets
#print axioms endpoint_preserved
#print axioms original_endpoint_word_scan
#print axioms discrepancy
#print axioms exact_difference
#print axioms exact_comparison_iff
#print axioms exact_strict_comparison_iff
#print axioms exact_jointChanges
#print axioms exact_joint_improvement_iff
#print axioms exact_rate_worse_iff
#print axioms exact_decay_worse_iff
#print axioms improving_pair_exact_bound
#print axioms checkInput_full_axis_consequences
#print axioms rejects_missing
#print axioms rejects_failed
#print axioms rejects_malformed
#print axioms rejects_empty_eligible

end AdamW.EmpiricalRoundedCoordinates
