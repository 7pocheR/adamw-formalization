import AdamW.EmpiricalPairedSelection

/-! A public finite loss-matching query over two complete original capture
tables. Both endpoint and configuration choices use retained rounded test
metrics. Every selected configuration keeps its eligible loss curve. The query
returns all matching pairs and rejects incomplete tables before selection.
The tolerance is an explicit exact rational query parameter. -/

namespace AdamW.EmpiricalPairedComparison

open ExperimentComparisons ExperimentDesign MatchedLoss EmpiricalPairedSelection

variable {n classes rB dB kB trainB testB rC dC kC trainC testC : Nat}
  {expected : EvaluationSet n classes}

/-- Original table and its declared domain, without a preselected winner or
an assumed successful projection. The two sides share their evaluation set. -/
structure Input (expected : EvaluationSet n classes)
    (r d k trainBatches testBatches : Nat) where
  startEpoch : Nat
  design : Design .epochs k
  grid : ParameterGrid r d
  sizes : ObservationIndex r d k → Fin trainBatches → Nat
  method : Method
  convention : CoefficientConvention
  entries : ObservationIndex r d k →
    ResultEntry (EmpiricalLossExperiment.RawObservation trainBatches testBatches)

namespace Input

variable {r d k trainBatches testBatches : Nat}

def select (input : Input expected r d k trainBatches testBatches) :
    Option (Selected expected input.design input.grid input.sizes) :=
  importSelected expected input.startEpoch input.design input.grid input.sizes
    input.method input.convention input.entries

theorem readings (input : Input expected r d k trainBatches testBatches)
    (selected : Selected expected input.design input.grid input.sizes)
    (accepted : input.select = some selected) (metric : ClassificationMetric) :
    ReadingsFor (selected.side metric) selected.lossRead :=
  lossRead_readingsFor _ _ _ _ _ _ _ _ _ accepted metric

theorem original_loss (input : Input expected r d k trainBatches testBatches)
    (selected : Selected expected input.design input.grid input.sizes)
    (accepted : input.select = some selected) (i : ObservationIndex r d k) :
    ∃ result, selected.lossRead i = some result ∧
      result.exact = selected.experiment.loss i ∧
      result.discrepancy = result.value - result.exact ∧
      ∃ raw, (input.entries i).status = .complete ∧
        (input.entries i).payload = some raw ∧
        result.originalWord = raw.lossFinal ∧
        BinaryFloat.toRat raw.lossFinal = some result.value := by
  have imported := (importSelected_sound _ _ _ _ _ _ _ _ _ accepted).1
  obtain ⟨result, read, exactLoss, discrepancy, original⟩ :=
    EmpiricalLossExperiment.metricAt_imported _ _ _ _ _ _ _ _ _ imported i
  refine ⟨result, (lossRead_eq_original _ _ _ _ _ _ _ _ _ accepted i).trans read,
    exactLoss, ?_, original⟩
  rw [exactLoss]
  exact discrepancy

theorem rejects_missing (input : Input expected r d k trainBatches testBatches)
    (i : ObservationIndex r d k) (missing : (input.entries i).payload = none) :
    input.select = none :=
  importSelected_rejects_missing _ _ _ _ _ _ _ _ i missing

end Input

def compareInputs (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric : ClassificationMetric) (tolerance : Rat) :
    Option (Finset (ObservationIndex rB dB kB × ObservationIndex rC dC kC)) := do
  if 0 ≤ tolerance then
    let b ← baseline.select
    let c ← candidate.select
    checkedRoundedMatchedPairs (b.side baselineMetric) (c.side candidateMetric)
      b.lossRead c.lossRead tolerance
  else none

/-- Acceptance derives complete original imports and their exact-loss reading
semantics. No separate successful projection, selected configuration, matching
reading or small-error premise is supplied by the caller. -/
theorem compareInputs_sound (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric : ClassificationMetric) (tolerance : Rat)
    (pairs : Finset (ObservationIndex rB dB kB × ObservationIndex rC dC kC))
    (accepted : compareInputs baseline candidate baselineMetric candidateMetric tolerance =
      some pairs) :
    0 ≤ tolerance ∧
      ∃ b : Selected expected baseline.design baseline.grid baseline.sizes,
      ∃ c : Selected expected candidate.design candidate.grid candidate.sizes,
        baseline.select = some b ∧ candidate.select = some c ∧
        ReadingsFor (b.side baselineMetric) b.lossRead ∧
        ReadingsFor (c.side candidateMetric) c.lossRead ∧
        pairs = roundedMatchedPairs (b.side baselineMetric) (c.side candidateMetric)
          b.lossRead c.lossRead tolerance := by
  unfold compareInputs at accepted
  split_ifs at accepted with nonnegative
  · cases hb : baseline.select with
    | none => simp [hb] at accepted
    | some b =>
        simp only [hb, Option.bind_some] at accepted
        cases hc : candidate.select with
        | none => simp [hc] at accepted
        | some c =>
            simp only [hc, Option.bind_some] at accepted
            have rb := baseline.readings b hb baselineMetric
            have rc := candidate.readings c hc candidateMetric
            change checkedRoundedMatchedPairs (b.side baselineMetric) (c.side candidateMetric)
              b.lossRead c.lossRead tolerance = some pairs at accepted
            rw [checkedRoundedMatchedPairs_of_readings _ _ _ _ rb rc] at accepted
            exact ⟨nonnegative, b, c, rfl, rfl, rb, rc, (Option.some.inj accepted).symm⟩

theorem compareInputs_rejects_left (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric : ClassificationMetric) (tolerance : Rat)
    (i : ObservationIndex rB dB kB) (missing : (baseline.entries i).payload = none) :
    compareInputs baseline candidate baselineMetric candidateMetric tolerance = none := by
  simp [compareInputs, baseline.rejects_missing i missing]

theorem compareInputs_rejects_right (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric : ClassificationMetric) (tolerance : Rat)
    (i : ObservationIndex rC dC kC) (missing : (candidate.entries i).payload = none) :
    compareInputs baseline candidate baselineMetric candidateMetric tolerance = none := by
  simp [compareInputs, candidate.rejects_missing i missing]

/-- Every returned pair lies on a rounded-selected configuration and an
eligible epoch. The same pair matches exact weighted losses at its explicitly
computed discrepancy enlargement. Original loss words are retained below. -/
theorem compareInputs_pair (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (baselineMetric candidateMetric : ClassificationMetric) (tolerance : Rat)
    (pairs : Finset (ObservationIndex rB dB kB × ObservationIndex rC dC kC))
    (accepted : compareInputs baseline candidate baselineMetric candidateMetric tolerance =
      some pairs) (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC)
    (member : pair ∈ pairs) :
    ∃ b : Selected expected baseline.design baseline.grid baseline.sizes,
    ∃ c : Selected expected candidate.design candidate.grid candidate.sizes,
      baseline.select = some b ∧ candidate.select = some c ∧
      IsMinimizer Finset.univ (fun cell => (b.report baselineMetric cell).value)
        (pair.1.1, pair.1.2.1) ∧ pair.1.2.2 ∈ baseline.design.plan.eligible ∧
      IsMinimizer Finset.univ (fun cell => (c.report candidateMetric cell).value)
        (pair.2.1, pair.2.2.1) ∧ pair.2.2.2 ∈ candidate.design.plan.eligible ∧
      ∃ br cr, b.lossRead pair.1 = some br ∧ c.lossRead pair.2 = some cr ∧
        |cr.value - br.value| ≤ tolerance ∧
        pair ∈ matchedPairs (b.side baselineMetric) (c.side candidateMetric)
          (tolerance + |cr.discrepancy - br.discrepancy|) := by
  obtain ⟨_, b, c, hb, hc, rb, rc, result⟩ :=
    compareInputs_sound _ _ _ _ _ _ accepted
  rw [result] at member
  obtain ⟨eligibleB, eligibleC, br, cr, readB, readC, close⟩ :=
    (mem_roundedMatchedPairs_iff _ _ _ _ _ _).mp member
  obtain ⟨br', cr', readB', readC', exactPair⟩ :=
    roundedMatchedPairs_to_exact _ _ _ _ rb rc _ _ member
  have sameB := Option.some.inj (readB.symm.trans readB')
  have sameC := Option.some.inj (readC.symm.trans readC')
  subst br'
  subst cr'
  have selectedB := (b.side_eligible baselineMetric pair.1).mp eligibleB
  have selectedC := (c.side_eligible candidateMetric pair.2).mp eligibleC
  exact ⟨b, c, hb, hc, selectedB.1, selectedB.2, selectedC.1, selectedC.2,
    br, cr, readB, readC, close, exactPair⟩

end AdamW.EmpiricalPairedComparison
