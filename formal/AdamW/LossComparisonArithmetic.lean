import AdamW.EmpiricalLossExperiment

/-! Loss matching on decoded original aggregate words and its relationship to
the exact batch-weighted reference. The finite query keeps every eligible pair,
including ties. The lower-level query omits pairs with missing readings; the
checked entry point rejects the whole query if either full table is incomplete.
Discrepancies are computed by the
accepted aggregation trace; no small-error or comparison-preservation premise
is introduced. -/

namespace AdamW.EmpiricalLossExperiment

open ExperimentComparisons ExperimentDesign MatchedLoss

variable {n classes trainBatches testBatches k r d : Nat}

def metricAt (expected : EvaluationSet n classes) (startEpoch : Nat)
    (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
    (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches))
    (i : ObservationIndex r d k) : Option LossArithmetic.Result :=
  (projectEntry expected i.1.val i.2.1.val (startEpoch + i.2.2.val) (sizes i) (entries i)).map
    (fun pair => pair.training.metric)

/-- The readings come from each original paired entry, before any eligibility
or configuration filter. The exact mean is the same imported experiment loss. -/
theorem metricAt_imported (expected : EvaluationSet n classes) (startEpoch : Nat)
    (design : Design .epochs k) (grid : ParameterGrid r d)
    (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
    (method : Method) (convention : CoefficientConvention)
    (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches))
    (experiment : LossExperiment expected design grid (fun i => List.ofFn (sizes i)))
    (accepted : importExperiment expected startEpoch design grid sizes method convention entries =
      some experiment) (i : ObservationIndex r d k) :
    ∃ result, metricAt expected startEpoch sizes entries i = some result ∧
      result.exact = experiment.loss i ∧
      result.discrepancy = result.value - experiment.loss i ∧
      ∃ raw, (entries i).status = .complete ∧ (entries i).payload = some raw ∧
        result.originalWord = raw.lossFinal ∧
        BinaryFloat.toRat raw.lossFinal = some result.value := by
  obtain ⟨pair, entry, observation⟩ :=
    (importExperiment_entries _ _ _ _ _ _ _ _ _ accepted).2 i
  obtain ⟨status, raw, payload, projected⟩ := projectEntry_sound _ _ _ _ _ _ _ entry
  have training := (projectObservation_sound _ _ _ _ _ _ _ projected).2.2.2.1
  have loss := EmpiricalLoss.projectEpoch_meanLoss _ _ _ _ _ _ training
  have exactLoss : pair.training.metric.exact = experiment.loss i := by
    have mean := experiment.loss_eq_meanLoss i
    rw [← observation] at mean
    exact Option.some.inj (loss.2.2.2.1.symm.trans mean)
  refine ⟨pair.training.metric, by simp [metricAt, entry], exactLoss, ?_,
    raw, status, payload, loss.2.1, loss.2.2.1⟩
  rw [← exactLoss]
  exact loss.2.2.2.2.2.1

end AdamW.EmpiricalLossExperiment

namespace AdamW.MatchedLoss

open ExperimentComparisons

variable {n classes rB dB kB rC dC kC : Nat} {s : EvaluationSet n classes}

def roundedWithin (baseline candidate : Option LossArithmetic.Result) (tolerance : Rat) : Bool :=
  match baseline, candidate with
  | some b, some c => decide (|c.value - b.value| ≤ tolerance)
  | _, _ => false

theorem roundedWithin_iff (baseline candidate : Option LossArithmetic.Result) (tolerance : Rat) :
    roundedWithin baseline candidate tolerance = true ↔
      ∃ b c, baseline = some b ∧ candidate = some c ∧ |c.value - b.value| ≤ tolerance := by
  cases baseline <;> cases candidate <;> simp [roundedWithin]

def roundedMatchedPairs (baseline : ComparisonSide s rB dB kB)
    (candidate : ComparisonSide s rC dC kC)
    (baselineRead : ObservationIndex rB dB kB → Option LossArithmetic.Result)
    (candidateRead : ObservationIndex rC dC kC → Option LossArithmetic.Result)
    (tolerance : Rat) : Finset (ObservationIndex rB dB kB × ObservationIndex rC dC kC) :=
  ((eligibleIndices baseline) ×ˢ (eligibleIndices candidate)).filter fun pair =>
    roundedWithin (baselineRead pair.1) (candidateRead pair.2) tolerance

theorem mem_roundedMatchedPairs_iff (baseline : ComparisonSide s rB dB kB)
    (candidate : ComparisonSide s rC dC kC)
    (baselineRead : ObservationIndex rB dB kB → Option LossArithmetic.Result)
    (candidateRead : ObservationIndex rC dC kC → Option LossArithmetic.Result)
    (tolerance : Rat) (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    pair ∈ roundedMatchedPairs baseline candidate baselineRead candidateRead tolerance ↔
      pair.1 ∈ eligibleIndices baseline ∧ pair.2 ∈ eligibleIndices candidate ∧
        ∃ b c, baselineRead pair.1 = some b ∧ candidateRead pair.2 = some c ∧
          |c.value - b.value| ≤ tolerance := by
  simp only [roundedMatchedPairs, Finset.mem_filter, Finset.mem_product,
    roundedWithin_iff, and_assoc]

/-- The error in a loss gap is the difference of its two signed discrepancies.
Using their difference can be sharper than adding their absolute values. -/
theorem loss_gap_discrepancy (b c : LossArithmetic.Result)
    (hb : b.discrepancy = b.value - b.exact)
    (hc : c.discrepancy = c.value - c.exact) :
    (c.value - b.value) - (c.exact - b.exact) = c.discrepancy - b.discrepancy := by
  rw [hb, hc]
  ring

theorem exact_gap_le_rounded (b c : LossArithmetic.Result)
    (hb : b.discrepancy = b.value - b.exact)
    (hc : c.discrepancy = c.value - c.exact) :
    |c.exact - b.exact| ≤ |c.value - b.value| + |c.discrepancy - b.discrepancy| := by
  have identity := loss_gap_discrepancy b c hb hc
  calc
    |c.exact - b.exact| = |(c.value - b.value) + -(c.discrepancy - b.discrepancy)| := by
      congr 1
      linarith
    _ ≤ |c.value - b.value| + |-(c.discrepancy - b.discrepancy)| := abs_add_le _ _
    _ = _ := by rw [abs_neg]

theorem rounded_gap_le_exact (b c : LossArithmetic.Result)
    (hb : b.discrepancy = b.value - b.exact)
    (hc : c.discrepancy = c.value - c.exact) :
    |c.value - b.value| ≤ |c.exact - b.exact| + |c.discrepancy - b.discrepancy| := by
  have identity := loss_gap_discrepancy b c hb hc
  calc
    |c.value - b.value| = |(c.exact - b.exact) + (c.discrepancy - b.discrepancy)| := by
      congr 1
      linarith
    _ ≤ _ := abs_add_le _ _

/-- A checked margin suffices for the same tolerance in both directions.
Without that margin the result explicitly enlarges the tolerance. -/
theorem rounded_match_exact_tolerance (b c : LossArithmetic.Result) (tolerance : Rat)
    (hb : b.discrepancy = b.value - b.exact)
    (hc : c.discrepancy = c.value - c.exact)
    (matched : |c.value - b.value| ≤ tolerance) :
    |c.exact - b.exact| ≤ tolerance + |c.discrepancy - b.discrepancy| := by
  have increased : |c.value - b.value| + |c.discrepancy - b.discrepancy| ≤
      tolerance + |c.discrepancy - b.discrepancy| := by linarith only [matched]
  exact (exact_gap_le_rounded b c hb hc).trans increased

theorem exact_match_rounded_tolerance (b c : LossArithmetic.Result) (tolerance : Rat)
    (hb : b.discrepancy = b.value - b.exact)
    (hc : c.discrepancy = c.value - c.exact)
    (matched : |c.exact - b.exact| ≤ tolerance) :
    |c.value - b.value| ≤ tolerance + |c.discrepancy - b.discrepancy| := by
  have increased : |c.exact - b.exact| + |c.discrepancy - b.discrepancy| ≤
      tolerance + |c.discrepancy - b.discrepancy| := by linarith only [matched]
  exact (rounded_gap_le_exact b c hb hc).trans increased

theorem rounded_match_exact_margin (b c : LossArithmetic.Result) (tolerance : Rat)
    (hb : b.discrepancy = b.value - b.exact)
    (hc : c.discrepancy = c.value - c.exact)
    (margin : |c.value - b.value| + |c.discrepancy - b.discrepancy| ≤ tolerance) :
    |c.exact - b.exact| ≤ tolerance := (exact_gap_le_rounded b c hb hc).trans margin

theorem exact_match_rounded_margin (b c : LossArithmetic.Result) (tolerance : Rat)
    (hb : b.discrepancy = b.value - b.exact)
    (hc : c.discrepancy = c.value - c.exact)
    (margin : |c.exact - b.exact| + |c.discrepancy - b.discrepancy| ≤ tolerance) :
    |c.value - b.value| ≤ tolerance := (rounded_gap_le_exact b c hb hc).trans margin

/-- Complete finite readings with the same exact losses as the comparison
side. `metricAt_readingsFor` derives this from the original-record importer. -/
def ReadingsFor (side : ComparisonSide s rB dB kB)
    (read : ObservationIndex rB dB kB → Option LossArithmetic.Result) : Prop :=
  ∀ i, ∃ result, read i = some result ∧ result.exact = side.data.loss i ∧
    result.discrepancy = result.value - result.exact

/-- Check all declared slots, including currently ineligible observations,
before constructing any rounded matching result. -/
def checkedRoundedMatchedPairs (baseline : ComparisonSide s rB dB kB)
    (candidate : ComparisonSide s rC dC kC)
    (baselineRead : ObservationIndex rB dB kB → Option LossArithmetic.Result)
    (candidateRead : ObservationIndex rC dC kC → Option LossArithmetic.Result)
    (tolerance : Rat) : Option (Finset (ObservationIndex rB dB kB × ObservationIndex rC dC kC)) :=
  if (∀ i, (baselineRead i).isSome = true) ∧ (∀ i, (candidateRead i).isSome = true) then
    some (roundedMatchedPairs baseline candidate baselineRead candidateRead tolerance)
  else none

theorem checkedRoundedMatchedPairs_of_readings (baseline : ComparisonSide s rB dB kB)
    (candidate : ComparisonSide s rC dC kC)
    (baselineRead : ObservationIndex rB dB kB → Option LossArithmetic.Result)
    (candidateRead : ObservationIndex rC dC kC → Option LossArithmetic.Result)
    (hb : ReadingsFor baseline baselineRead) (hc : ReadingsFor candidate candidateRead)
    (tolerance : Rat) :
    checkedRoundedMatchedPairs baseline candidate baselineRead candidateRead tolerance =
      some (roundedMatchedPairs baseline candidate baselineRead candidateRead tolerance) := by
  have completeB : ∀ i, (baselineRead i).isSome = true := by
    intro i
    obtain ⟨result, read, _⟩ := hb i
    simp only [read, Option.isSome_some]
  have completeC : ∀ i, (candidateRead i).isSome = true := by
    intro i
    obtain ⟨result, read, _⟩ := hc i
    simp only [read, Option.isSome_some]
  simp only [checkedRoundedMatchedPairs, if_pos (And.intro completeB completeC)]

theorem checkedRoundedMatchedPairs_rejects_left (baseline : ComparisonSide s rB dB kB)
    (candidate : ComparisonSide s rC dC kC)
    (baselineRead : ObservationIndex rB dB kB → Option LossArithmetic.Result)
    (candidateRead : ObservationIndex rC dC kC → Option LossArithmetic.Result)
    (tolerance : Rat) (i : ObservationIndex rB dB kB) (missing : baselineRead i = none) :
    checkedRoundedMatchedPairs baseline candidate baselineRead candidateRead tolerance = none := by
  unfold checkedRoundedMatchedPairs
  split_ifs with complete
  · have present := complete.1 i
    simp [missing] at present
  · rfl

theorem checkedRoundedMatchedPairs_rejects_right (baseline : ComparisonSide s rB dB kB)
    (candidate : ComparisonSide s rC dC kC)
    (baselineRead : ObservationIndex rB dB kB → Option LossArithmetic.Result)
    (candidateRead : ObservationIndex rC dC kC → Option LossArithmetic.Result)
    (tolerance : Rat) (i : ObservationIndex rC dC kC) (missing : candidateRead i = none) :
    checkedRoundedMatchedPairs baseline candidate baselineRead candidateRead tolerance = none := by
  unfold checkedRoundedMatchedPairs
  split_ifs with complete
  · have present := complete.2 i
    simp [missing] at present
  · rfl

theorem roundedMatchedPairs_to_exact (baseline : ComparisonSide s rB dB kB)
    (candidate : ComparisonSide s rC dC kC)
    (baselineRead : ObservationIndex rB dB kB → Option LossArithmetic.Result)
    (candidateRead : ObservationIndex rC dC kC → Option LossArithmetic.Result)
    (hb : ReadingsFor baseline baselineRead) (hc : ReadingsFor candidate candidateRead)
    (tolerance : Rat) (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC)
    (matched : pair ∈ roundedMatchedPairs baseline candidate baselineRead candidateRead tolerance) :
    ∃ b c, baselineRead pair.1 = some b ∧ candidateRead pair.2 = some c ∧
      pair ∈ matchedPairs baseline candidate (tolerance + |c.discrepancy - b.discrepancy|) := by
  obtain ⟨eligibleB, eligibleC, b, c, readB, readC, close⟩ :=
    (mem_roundedMatchedPairs_iff _ _ _ _ _ _).mp matched
  obtain ⟨b', readB', exactB, discrepancyB⟩ := hb pair.1
  obtain ⟨c', readC', exactC, discrepancyC⟩ := hc pair.2
  have equalB := Option.some.inj (readB.symm.trans readB')
  have equalC := Option.some.inj (readC.symm.trans readC')
  subst b'
  subst c'
  refine ⟨b, c, readB, readC, (mem_matchedPairs_iff _ _ _ _).mpr
    ⟨eligibleB, eligibleC, ?_⟩⟩
  rw [← exactB, ← exactC]
  exact rounded_match_exact_tolerance b c tolerance discrepancyB discrepancyC close

theorem exactMatchedPairs_to_rounded (baseline : ComparisonSide s rB dB kB)
    (candidate : ComparisonSide s rC dC kC)
    (baselineRead : ObservationIndex rB dB kB → Option LossArithmetic.Result)
    (candidateRead : ObservationIndex rC dC kC → Option LossArithmetic.Result)
    (hb : ReadingsFor baseline baselineRead) (hc : ReadingsFor candidate candidateRead)
    (tolerance : Rat) (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC)
    (matched : pair ∈ matchedPairs baseline candidate tolerance) :
    ∃ b c, baselineRead pair.1 = some b ∧ candidateRead pair.2 = some c ∧
      pair ∈ roundedMatchedPairs baseline candidate baselineRead candidateRead
        (tolerance + |c.discrepancy - b.discrepancy|) := by
  obtain ⟨eligibleB, eligibleC, close⟩ := (mem_matchedPairs_iff _ _ _ _).mp matched
  obtain ⟨b, readB, exactB, discrepancyB⟩ := hb pair.1
  obtain ⟨c, readC, exactC, discrepancyC⟩ := hc pair.2
  rw [← exactB, ← exactC] at close
  exact ⟨b, c, readB, readC, (mem_roundedMatchedPairs_iff _ _ _ _ _ _).mpr
    ⟨eligibleB, eligibleC, b, c, readB, readC,
      exact_match_rounded_tolerance b c tolerance discrepancyB discrepancyC close⟩⟩

end AdamW.MatchedLoss

namespace AdamW.EmpiricalLossExperiment

open ExperimentComparisons ExperimentDesign MatchedLoss

variable {n classes trainBatches testBatches k r d : Nat}

theorem metricAt_readingsFor (expected : EvaluationSet n classes) (startEpoch : Nat)
    (design : Design .epochs k) (grid : ParameterGrid r d)
    (sizes : ObservationIndex r d k → Fin trainBatches → Nat)
    (method : Method) (convention : CoefficientConvention)
    (entries : ObservationIndex r d k → ResultEntry (RawObservation trainBatches testBatches))
    (experiment : LossExperiment expected design grid (fun i => List.ofFn (sizes i)))
    (accepted : importExperiment expected startEpoch design grid sizes method convention entries =
      some experiment) (eligible : design.plan.eligible.Nonempty)
    (configurationMetric : ClassificationMetric) :
    ReadingsFor (selectedSide experiment eligible configurationMetric)
      (metricAt expected startEpoch sizes entries) := by
  intro i
  obtain ⟨result, read, exactLoss, discrepancy, _original⟩ :=
    metricAt_imported _ _ _ _ _ _ _ _ _ accepted i
  exact ⟨result, read, exactLoss, by rw [exactLoss]; exact discrepancy⟩

end AdamW.EmpiricalLossExperiment
