import AdamW.ExecutionImportDeclaredMeasurement

/-!
# Comparing an imported quantity with a reported interval

The comparison consumes the same decoded collections and measurement function
as `readDeclaredReplication`. A successful import is not an assertion that the
bytes describe an actual execution. Numerical agreement does not establish the
historical observation, independence, or a population comparison.

The returned Boolean checks the existing refinement and tolerance relation.
Incompatible meanings cannot be compensated by a larger numerical tolerance.
Bounds involving the historical quantity additionally require the paper's
separate `ReportedHolds` premise, over its own designated runs.
-/

namespace AdamW.Execution

open EmpiricalV2 EmpiricalV2.Decode ExperimentComparisons ExperimentDesign

variable {C σ ρ : Type*} {m r d : ℕ}

/-- Return the computed value together with the result of the declared
comparison. A rejected import stays `none`, distinct from disagreement. -/
def readDeclaredAgreement (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (inputs : List (ℕ × DeclaredGridInput r d)) (meaning : MeasurementMeaning)
    (reported : ReportedObservation) (tolerance : Tolerance) :
    Option (ReplicatedQuantity × Bool) :=
  (readDeclaredReplication e des hs experiment valid inputs meaning).map
    (fun value => (value, decide (Agrees reported value tolerance)))

theorem readDeclaredAgreement_eq_some (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (inputs : List (ℕ × DeclaredGridInput r d)) (meaning : MeasurementMeaning)
    (reported : ReportedObservation) (tolerance : Tolerance)
    (value : ReplicatedQuantity) (agrees : Bool) :
    readDeclaredAgreement e des hs experiment valid inputs meaning reported tolerance =
        some (value, agrees) ↔
      readDeclaredReplication e des hs experiment valid inputs meaning = some value ∧
        decide (Agrees reported value tolerance) = agrees := by
  simp [readDeclaredAgreement, Option.map_eq_some_iff]

/-- The number in the comparison is the output of the decoded collection's
measurement, with the same meaning and no supplied equality premise. -/
theorem readDeclaredAgreement_measurement (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (inputs : List (ℕ × DeclaredGridInput r d)) (meaning : MeasurementMeaning)
    (reported : ReportedObservation) (tolerance : Tolerance)
    (value : ReplicatedQuantity) (agrees : Bool)
    (h : readDeclaredAgreement e des hs experiment valid inputs meaning reported tolerance =
      some (value, agrees)) :
    value.meaning = meaning ∧
      readDeclaredMeasurement e des hs experiment valid inputs meaning = some value.value := by
  have hr := ((readDeclaredAgreement_eq_some _ _ _ _ _ _ _ _ _ _ _).mp h).1
  rw [readDeclaredReplication_eq] at hr
  obtain ⟨q, hq, heq⟩ := Option.map_eq_some_iff.mp hr
  cases heq
  exact ⟨rfl, hq⟩

theorem readDeclaredAgreement_true_iff (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (inputs : List (ℕ × DeclaredGridInput r d)) (meaning : MeasurementMeaning)
    (reported : ReportedObservation) (tolerance : Tolerance) (value : ReplicatedQuantity) :
    readDeclaredAgreement e des hs experiment valid inputs meaning reported tolerance =
        some (value, true) ↔
      readDeclaredReplication e des hs experiment valid inputs meaning = some value ∧
        Agrees reported value tolerance := by
  rw [readDeclaredAgreement_eq_some]
  simp

/-- Agreement cannot hide an incompatible protocol or quantity definition. -/
theorem readDeclaredAgreement_not_refines (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (inputs : List (ℕ × DeclaredGridInput r d)) (meaning : MeasurementMeaning)
    (reported : ReportedObservation) (tolerance : Tolerance) (value : ReplicatedQuantity)
    (h : ¬ meaning.Refines reported.meaning) :
    readDeclaredAgreement e des hs experiment valid inputs meaning reported tolerance ≠
      some (value, true) := by
  intro accepted
  have hmeaning := (readDeclaredAgreement_measurement _ _ _ _ _ _ _ _ _ _ _ accepted).1
  have agrees := ((readDeclaredAgreement_true_iff _ _ _ _ _ _ _ _ _ _).mp accepted).2
  exact h (hmeaning ▸ agrees.1)

/-- The historical quantity has a bound only conditional on its own reported
observation premise. The imported computation neither supplies nor discharges
that premise. Historical and imported grids may have different dimensions. -/
theorem readDeclaredAgreement_history_bound (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (inputs : List (ℕ × DeclaredGridInput r d)) (meaning : MeasurementMeaning)
    (reported : ReportedObservation) (tolerance : Tolerance) (value : ReplicatedQuantity)
    (historical : DesignatedRuns)
    (hh : ReportedHolds reported historical.runs)
    (accepted : readDeclaredAgreement e des hs experiment valid inputs meaning reported tolerance =
      some (value, true)) :
    ∃ q, reported.meaning.quantity historical.runs = some q ∧
      |q - value.value| ≤
        (reported.reading.upper - reported.reading.lower) + tolerance.bound := by
  obtain ⟨q, hq, hreading⟩ := hh
  have ha := ((readDeclaredAgreement_true_iff _ _ _ _ _ _ _ _ _ _).mp accepted).2
  exact ⟨q, hq, agrees_bound hreading ha⟩

end AdamW.Execution
