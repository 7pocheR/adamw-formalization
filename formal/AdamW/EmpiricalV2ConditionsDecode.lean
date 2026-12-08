import AdamW.EmpiricalV2RationalDecode
import AdamW.ExperimentDesign

/-!
# Reading declared experimental conditions

Every Conditions member is read from the closed original object. Schedules
retain their declared rational values and epoch order. The structural reader
is separate from positivity and ordering checks; neither asserts that a
released program used these conditions. The three geometry parameters are
then taken from this same decoded record, not independently supplied numbers.
-/

namespace AdamW.EmpiricalV2.Decode

open EmpiricalWire ExperimentDesign

def readSchedule (v : V) : Option ScheduleDeclaration := do
  match ← field? v "kind" with
  | .string "fixed" =>
      let _ ← closedObject ["kind"] v
      pure .fixed
  | .string "stepDrop" =>
      let members ← closedObject ["epochs", "factor", "kind"] v
      let epochs ← memberRead members "epochs" (readArray readQ)
      let factor ← memberRead members "factor" readQ
      pure (.stepDrop epochs factor)
  | .string "cosine" =>
      let members ← closedObject ["initialPeriod", "kind", "periodMultiplier"] v
      let period ← memberRead members "initialPeriod" readQ
      let multiplier ← memberRead members "periodMultiplier" readQ
      pure (.cosine period multiplier)
  | _ => none

def ScheduleValid : ScheduleDeclaration → Prop
  | .fixed => True
  | .stepDrop epochs factor =>
      (∀ e ∈ epochs, 0 ≤ e) ∧ epochs.Pairwise (· < ·) ∧ 0 < factor
  | .cosine period multiplier => 0 < period ∧ 0 < multiplier

instance (s : ScheduleDeclaration) : Decidable (ScheduleValid s) := by
  cases s <;> unfold ScheduleValid <;> infer_instance

def conditionsKeys : List String :=
  ["backwardShake", "batchSize", "depth", "evaluationCrops", "firstBlockWidth",
    "forwardShake", "residualBranches", "schedule", "shakeImage", "trainingExamples"]

theorem conditionsKeys_strict : KeysStrict conditionsKeys := by decide +kernel

def readConditions (v : V) : Option DeclaredConditions := do
  let members ← closedObject conditionsKeys v
  let backwardShake ← memberRead members "backwardShake" readBool
  let batchSize ← memberRead members "batchSize" readN
  let depth ← memberRead members "depth" readN
  let evaluationCrops ← memberRead members "evaluationCrops" readN
  let firstBlockWidth ← memberRead members "firstBlockWidth" readN
  let forwardShake ← memberRead members "forwardShake" readBool
  let residualBranches ← memberRead members "residualBranches" readN
  let schedule ← memberRead members "schedule" readSchedule
  let shakeImage ← memberRead members "shakeImage" readBool
  let trainingExamples ← memberRead members "trainingExamples" readN
  some ⟨depth, residualBranches, firstBlockWidth, trainingExamples, batchSize,
    evaluationCrops, forwardShake, backwardShake, shakeImage, schedule⟩

def ConditionsFields (v : V) (c : DeclaredConditions) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = conditionsKeys ∧
    canonical v = true ∧
    memberRead members "backwardShake" readBool = some c.backwardShake ∧
    memberRead members "batchSize" readN = some c.batchSize ∧
    memberRead members "depth" readN = some c.depth ∧
    memberRead members "evaluationCrops" readN = some c.evaluationCrops ∧
    memberRead members "firstBlockWidth" readN = some c.firstBlockWidth ∧
    memberRead members "forwardShake" readBool = some c.forwardShake ∧
    memberRead members "residualBranches" readN = some c.residualBranches ∧
    memberRead members "schedule" readSchedule = some c.schedule ∧
    memberRead members "shakeImage" readBool = some c.shakeImage ∧
    memberRead members "trainingExamples" readN = some c.trainingExamples

theorem readConditions_eq_some (v : V) (c : DeclaredConditions) :
    readConditions v = some c ↔ ConditionsFields v c := by
  constructor
  · intro h
    unfold readConditions at h
    obtain ⟨members, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a4, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a5, h5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a6, h6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a7, h7, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a8, h8, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a9, h9, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨members, hv, hk, hc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    simp only [readConditions, Option.bind_eq_bind, hm, Option.bind_some,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- The format's consistency conditions concerning this record alone.
Equality with the Training counts is a separate joint check. -/
def ConditionsValid (c : DeclaredConditions) : Prop :=
  0 < c.evaluationCrops ∧ c.evaluationCrops ≤ c.batchSize ∧ ScheduleValid c.schedule

instance (c : DeclaredConditions) : Decidable (ConditionsValid c) := by
  unfold ConditionsValid
  infer_instance

def readValidConditions (v : V) : Option DeclaredConditions :=
  keep ConditionsValid (readConditions v)

theorem readValidConditions_eq_some (v : V) (c : DeclaredConditions) :
    readValidConditions v = some c ↔ ConditionsFields v c ∧ ConditionsValid c := by
  simp only [readValidConditions, keep_eq_some, readConditions_eq_some]

theorem readConditions_geometry_fields (v : V) (c : DeclaredConditions)
    (h : readConditions v = some c) :
    (∃ s, field? v "batchSize" = some (.string s) ∧ NatText s ∧
      decimalValue s = c.batchSize) ∧
    (∃ s, field? v "trainingExamples" = some (.string s) ∧ NatText s ∧
      decimalValue s = c.trainingExamples) ∧
    (∃ s, field? v "evaluationCrops" = some (.string s) ∧ NatText s ∧
      decimalValue s = c.evaluationCrops) := by
  obtain ⟨members, hv, _, _, _, hb, _, he, _, _, _, _, _, ht⟩ :=
    (readConditions_eq_some _ _).mp h
  have member : ∀ key n, memberRead members key readN = some n →
      ∃ s, field? v key = some (.string s) ∧ NatText s ∧ decimalValue s = n := by
    intro key n hn
    obtain ⟨child, hf, hr⟩ := fieldsRead hv hn
    obtain ⟨s, hs, hg, hv⟩ := (readN_eq_some _ _).mp hr
    exact ⟨s, hf.trans (congrArg some hs), hg, hv⟩
  exact ⟨member _ _ hb, member _ _ ht, member _ _ he⟩

end AdamW.EmpiricalV2.Decode

namespace AdamW.EmpiricalV2

open Decode ExperimentDesign EmpiricalWire

def expectedOfConditions (document : Ref) (purpose : Purpose) (experiment : String)
    (ev : EmpiricalV2.EvaluationRecord) (tr : TrainingRecord) (c : DeclaredConditions) :
    Expected :=
  expectedOfRecords document purpose experiment ev tr c.trainingExamples c.batchSize c.evaluationCrops

theorem expectedOfConditions_geometry (document : Ref) (purpose : Purpose) (experiment : String)
    (ev : EmpiricalV2.EvaluationRecord) (tr : TrainingRecord) (c : DeclaredConditions) :
    ExpectedGeometry (expectedOfConditions document purpose experiment ev tr c) ↔
      0 < tr.size ∧ 0 < tr.batchSize ∧ 0 < ev.size ∧ 5 ≤ ev.classes ∧
      tr.size = c.trainingExamples ∧ tr.batchSize = c.batchSize ∧
      0 < c.evaluationCrops ∧ c.evaluationCrops ≤ c.batchSize := Iff.rfl

/-- The consumer's three condition values are exactly the original syntax
of the decoded Conditions record. No runtime-use assertion is made. -/
theorem expectedOfConditions_original (document : Ref) (purpose : Purpose) (experiment : String)
    (ev : EmpiricalV2.EvaluationRecord) (tr : TrainingRecord) (v : V) (c : DeclaredConditions)
    (h : readConditions v = some c) :
    let e := expectedOfConditions document purpose experiment ev tr c
    (∃ s, field? v "batchSize" = some (.string s) ∧ NatText s ∧
      decimalValue s = e.conditionBatchSize) ∧
    (∃ s, field? v "trainingExamples" = some (.string s) ∧ NatText s ∧
      decimalValue s = e.conditionTrainingExamples) ∧
    (∃ s, field? v "evaluationCrops" = some (.string s) ∧ NatText s ∧
      decimalValue s = e.evaluationCrops) :=
  readConditions_geometry_fields v c h

end AdamW.EmpiricalV2
