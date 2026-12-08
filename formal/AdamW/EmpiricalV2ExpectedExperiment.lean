import AdamW.EmpiricalV2ExperimentDecode

/-!
# Evaluation resolution and complete declared run domains

An experiment resolves its evaluation by a unique identifier, not by identical
contents or an arbitrary first match. The resulting Expected subrecord is the
existing input to rank, loss and chronology projections. Training conditions,
evaluation labels and parameter-cell positions come from the decoded records.

Run and entry domains include every seed and cell, and every checkpoint,
including ineligible checkpoints. Exact occurrence counts reject missing,
unexpected and duplicated observations; no projection removes failed runs.
This component does not impose document order, produce diagnostic pointers,
resolve artifact bytes or establish source execution.
-/

namespace AdamW.EmpiricalV2

open Decode EmpiricalWire

def ExperimentRecord.expectedSubrecord (e : ExperimentRecord) (document : Ref)
    (purpose : Purpose) (ev : EmpiricalV2.EvaluationRecord) : Expected :=
  expectedOfRecords document purpose e.id ev e.training e.design.conditions.trainingExamples
    e.design.conditions.batchSize e.design.conditions.evaluationCrops

theorem ExperimentRecord.expectedSubrecord_supplies (e : ExperimentRecord)
    (document : Ref) (purpose : Purpose) (ev : EmpiricalV2.EvaluationRecord) :
    EvaluationSupplies ev (e.expectedSubrecord document purpose ev) ∧
      TrainingSupplies e.training (e.expectedSubrecord document purpose ev) :=
  expectedOfRecords_supplies _ _ _ _ _ _ _ _

def ExperimentRecord.resolveEvaluation (e : ExperimentRecord)
    (evaluations : List EmpiricalV2.EvaluationRecord) : Option EmpiricalV2.EvaluationRecord :=
  uniqueBy (fun ev => ev.id == e.evaluation) evaluations

theorem ExperimentRecord.resolveEvaluation_iff (e : ExperimentRecord)
    (evaluations : List EmpiricalV2.EvaluationRecord) (ev : EmpiricalV2.EvaluationRecord) :
    e.resolveEvaluation evaluations = some ev ↔
      evaluations.filter (fun ev => ev.id == e.evaluation) = [ev] :=
  uniqueBy_eq_some _ _ _

theorem ExperimentRecord.resolveEvaluation_fields (e : ExperimentRecord)
    (evaluations : List EmpiricalV2.EvaluationRecord) (ev : EmpiricalV2.EvaluationRecord)
    (h : e.resolveEvaluation evaluations = some ev) : ev ∈ evaluations ∧ ev.id = e.evaluation := by
  obtain ⟨hm, hid⟩ := uniqueBy_member h
  exact ⟨hm, by simpa only [beq_iff_eq] using hid⟩

def ExperimentRecord.resolveExpected (e : ExperimentRecord) (document : Ref)
    (purpose : Purpose) (evaluations : List EmpiricalV2.EvaluationRecord) : Option Expected := do
  let ev ← e.resolveEvaluation evaluations
  if ExperimentValid e ∧ EvaluationValid ev then
    some (e.expectedSubrecord document purpose ev)
  else none

theorem ExperimentRecord.resolveExpected_eq_some (e : ExperimentRecord) (document : Ref)
    (purpose : Purpose) (evaluations : List EmpiricalV2.EvaluationRecord) (out : Expected) :
    e.resolveExpected document purpose evaluations = some out ↔
      ∃ ev, e.resolveEvaluation evaluations = some ev ∧ ExperimentValid e ∧
        EvaluationValid ev ∧ out = e.expectedSubrecord document purpose ev := by
  constructor
  · intro h
    unfold ExperimentRecord.resolveExpected at h
    obtain ⟨ev, he, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with valid
    · exact ⟨ev, he, valid.1, valid.2, (Option.some.inj h).symm⟩
  · rintro ⟨ev, he, hexp, hev, rfl⟩
    simp [ExperimentRecord.resolveExpected, he, hexp, hev]

/-- Decoding discharges the geometry requirements, rather than assuming them
for a separately constructed Expected value. -/
theorem expectedSubrecord_geometry {ve vx : V} {ev : EmpiricalV2.EvaluationRecord}
    {e : ExperimentRecord} (hev : readEvaluationRecord ve = some ev)
    (he : readValidExperimentRecord vx = some e) (valid : EvaluationValid ev)
    (document : Ref) (purpose : Purpose) :
    ExpectedGeometry (e.expectedSubrecord document purpose ev) := by
  obtain ⟨her, hevalid⟩ := (readValidExperimentRecord_eq_some _ _).mp he
  obtain ⟨_, _, _, _, _, _, _, _, _, _, tv, _, ht⟩ :=
    readExperimentRecord_original _ _ her
  have supplied := e.expectedSubrecord_supplies document purpose ev
  apply (expectedGeometry_iff_conditions hev ht valid supplied.1 supplied.2).mpr
  have conditions := hevalid.2.1.2.2.2.2.2.2.2
  exact ⟨hevalid.2.2.2.1, hevalid.2.2.2.2, conditions.1, conditions.2.1⟩

/-- The two references and counts consumed by training projection are the
original nested Training fields, not replacements from the design. -/
theorem expectedSubrecord_training_syntax {vx : V} {e : ExperimentRecord}
    (he : readExperimentRecord vx = some e) (document : Ref) (purpose : Purpose)
    (ev : EmpiricalV2.EvaluationRecord) :
    ∃ tv, field? vx "training" = some tv ∧
      field? tv "dataset" = some (writeRef (e.expectedSubrecord document purpose ev).trainingDataset) ∧
      field? tv "preprocessing" =
        some (writeRef (e.expectedSubrecord document purpose ev).trainingPreprocessing) ∧
      (∃ s, field? tv "size" = some (.string s) ∧ NatText s ∧
        decimalValue s = (e.expectedSubrecord document purpose ev).trainingSize) ∧
      (∃ s, field? tv "batchSize" = some (.string s) ∧ NatText s ∧
        decimalValue s = (e.expectedSubrecord document purpose ev).trainingBatchSize) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, tv, hv, ht⟩ :=
    readExperimentRecord_original _ _ he
  exact ⟨tv, hv, suppliedTraining_original ht
    (e.expectedSubrecord_supplies document purpose ev).2⟩

/-- Component assembly from the actual two syntax fields. The enclosing
document still supplies its purpose and reference; those are not authenticated. -/
def readResolvedExpected (evaluationsSyntax experimentSyntax : V) (document : Ref)
    (purpose : Purpose) : Option Expected := do
  let evaluations ← readArray readEvaluationRecord evaluationsSyntax
  let e ← readValidExperimentRecord experimentSyntax
  e.resolveExpected document purpose evaluations

theorem readResolvedExpected_fields (evaluationsSyntax experimentSyntax : V)
    (document : Ref) (purpose : Purpose) (out : Expected)
    (h : readResolvedExpected evaluationsSyntax experimentSyntax document purpose = some out) :
    ∃ evaluations e ev,
      readArray readEvaluationRecord evaluationsSyntax = some evaluations ∧
      readValidExperimentRecord experimentSyntax = some e ∧
      e.resolveEvaluation evaluations = some ev ∧ EvaluationValid ev ∧
      ev.id = e.evaluation ∧ out = e.expectedSubrecord document purpose ev := by
  unfold readResolvedExpected at h
  obtain ⟨evaluations, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ev, hr, _, hv, ho⟩ := (e.resolveExpected_eq_some _ _ _ _).mp h
  exact ⟨evaluations, e, ev, ha, he, hr, hv, (e.resolveEvaluation_fields _ _ hr).2, ho⟩

theorem readResolvedExpected_geometry (evaluationsSyntax experimentSyntax : V)
    (document : Ref) (purpose : Purpose) (out : Expected)
    (h : readResolvedExpected evaluationsSyntax experimentSyntax document purpose = some out) :
    ExpectedGeometry out := by
  obtain ⟨evaluations, e, ev, ha, he, hr, hv, _, rfl⟩ :=
    readResolvedExpected_fields _ _ _ _ _ h
  obtain ⟨xs, _, hf⟩ := (readArray_eq_some _ _ _).mp ha
  obtain ⟨x, _, hx⟩ := forall₂_right_mem hf ev (e.resolveEvaluation_fields _ _ hr).1
  exact expectedSubrecord_geometry hx he hv document purpose

def ExperimentRecord.runKeys (e : ExperimentRecord) : List RunKey :=
  e.seeds.flatMap fun seed =>
    (List.range e.rates.length).flatMap fun rate =>
      (List.range e.decays.length).map fun decay =>
        { experiment := e.id, seed := seed.id, rate := rate, decay := decay }

def ExperimentRecord.entryKeys (e : ExperimentRecord) : List EntryKey :=
  e.runKeys.flatMap fun k => (List.range e.design.checkpoints.length).map fun checkpoint =>
    ⟨k.experiment, k.seed, k.rate, k.decay, checkpoint⟩

def ExperimentRecord.ContainsRun (e : ExperimentRecord) (k : RunKey) : Prop :=
  k.experiment = e.id ∧ (∃ s ∈ e.seeds, s.id = k.seed) ∧
    k.rate < e.rates.length ∧ k.decay < e.decays.length

instance (e : ExperimentRecord) (k : RunKey) : Decidable (e.ContainsRun k) := by
  unfold ExperimentRecord.ContainsRun
  infer_instance

theorem ExperimentRecord.mem_runKeys (e : ExperimentRecord) (k : RunKey) :
    k ∈ e.runKeys ↔ e.ContainsRun k := by
  rcases k with ⟨decay, ex, rate, seed⟩
  simp only [ExperimentRecord.runKeys, List.mem_flatMap, List.mem_map, List.mem_range,
    RunKey.mk.injEq, ExperimentRecord.ContainsRun]
  constructor
  · rintro ⟨s, hs, r, hr, d, hd, rfl, he, rfl, hseed⟩
    exact ⟨he.symm, ⟨s, hs, hseed⟩, hr, hd⟩
  · rintro ⟨he, ⟨s, hs, hseed⟩, hr, hd⟩
    exact ⟨s, hs, rate, hr, decay, hd, rfl, he.symm, rfl, hseed⟩

theorem ExperimentRecord.mem_entryKeys (e : ExperimentRecord) (k : EntryKey) :
    k ∈ e.entryKeys ↔
      ({ experiment := k.experiment, seed := k.seed, rate := k.rate, decay := k.decay } : RunKey)
        ∈ e.runKeys ∧
        k.checkpoint < e.design.checkpoints.length := by
  rcases k with ⟨ex, seed, rate, decay, checkpoint⟩
  simp only [ExperimentRecord.entryKeys, List.mem_flatMap, List.mem_map, List.mem_range,
    EntryKey.mk.injEq]
  constructor
  · rintro ⟨k, hk, c, hc, h1, h2, h3, h4, h5⟩
    have he : k = ({ experiment := ex, seed := seed, rate := rate, decay := decay } : RunKey) := by
      cases k
      simp_all
    cases he
    cases h5
    exact ⟨hk, hc⟩
  · rintro ⟨hk, hc⟩
    exact ⟨{ experiment := ex, seed := seed, rate := rate, decay := decay },
      hk, checkpoint, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- Both occurrence counts are used: the expected declaration must itself
be unique, and the observed domain contains each expected key exactly once. -/
def ExactDomain {α : Type} [DecidableEq α] (expected observed : List α) : Prop :=
  expected.Nodup ∧ (∀ k ∈ expected, observed.count k = 1) ∧
    ∀ k ∈ observed, k ∈ expected

instance {α : Type} [DecidableEq α] (expected observed : List α) :
    Decidable (ExactDomain expected observed) := by
  unfold ExactDomain
  infer_instance

theorem exactDomain_occurrence {α : Type} [DecidableEq α] {expected observed : List α}
    (h : ExactDomain expected observed) {k : α} (hk : k ∈ expected) : observed.count k = 1 :=
  h.2.1 k hk

theorem exactDomain_rejects_count {α : Type} [DecidableEq α] {expected observed : List α}
    {k : α} (hk : k ∈ expected) (hc : observed.count k ≠ 1) : ¬ ExactDomain expected observed :=
  fun h => hc (h.2.1 k hk)

theorem exactDomain_rejects_unexpected {α : Type} [DecidableEq α] {expected observed : List α}
    {k : α} (ho : k ∈ observed) (he : k ∉ expected) : ¬ ExactDomain expected observed :=
  fun h => he (h.2.2 k ho)

theorem keyFilter_length {α β : Type} [DecidableEq β] (key : α → β)
    (wanted : β) (xs : List α) :
    (xs.filter (fun x => decide (key x = wanted))).length = (xs.map key).count wanted := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      by_cases h : key x = wanted
      · simp [h, ih]
      · simp [h, ih]

/-- Exactly one observed occurrence makes unique lookup succeed, irrespective
of the observations' order or payload contents. -/
theorem uniqueBy_of_key_count {α β : Type} [DecidableEq β] (key : α → β)
    (wanted : β) (xs : List α) (h : (xs.map key).count wanted = 1) :
    ∃ x, uniqueBy (fun x => decide (key x = wanted)) xs = some x := by
  have hl := (keyFilter_length key wanted xs).trans h
  cases hf : xs.filter (fun x => decide (key x = wanted)) with
  | nil => simp [hf] at hl
  | cons x tail =>
      cases tail with
      | nil => exact ⟨x, (uniqueBy_eq_some _ _ _).mpr hf⟩
      | cons y rest => simp [hf] at hl

def expectedDomain (experiments : List ExperimentRecord) (doc : ObservedRecord) : Prop :=
  ExactDomain (experiments.flatMap ExperimentRecord.runKeys) (doc.runs.map RunRecord.key) ∧
    ExactDomain (experiments.flatMap ExperimentRecord.entryKeys) (doc.entries.map EntryRecord.key)

instance (experiments : List ExperimentRecord) (doc : ObservedRecord) :
    Decidable (expectedDomain experiments doc) := by
  unfold expectedDomain
  infer_instance

theorem expectedDomain_findRun {experiments : List ExperimentRecord} {doc : ObservedRecord}
    (h : expectedDomain experiments doc) {k : RunKey}
    (hk : k ∈ experiments.flatMap ExperimentRecord.runKeys) : ∃ run, doc.findRun k = some run := by
  obtain ⟨run, hr⟩ := uniqueBy_of_key_count RunRecord.key k doc.runs (h.1.2.1 k hk)
  have hp : (fun r : RunRecord => decide (r.key = k)) = (fun r => r.key == k) := by
    funext r
    by_cases he : r.key = k <;> simp [he]
  exact ⟨run, by simpa only [hp, ObservedRecord.findRun] using hr⟩

theorem expectedDomain_findEntry {experiments : List ExperimentRecord} {doc : ObservedRecord}
    (h : expectedDomain experiments doc) {k : EntryKey}
    (hk : k ∈ experiments.flatMap ExperimentRecord.entryKeys) : ∃ entry, doc.findEntry k = some entry := by
  obtain ⟨entry, he⟩ := uniqueBy_of_key_count EntryRecord.key k doc.entries (h.2.2.1 k hk)
  have hp : (fun e : EntryRecord => decide (e.key = k)) = (fun e => e.key == k) := by
    funext e
    by_cases he : e.key = k <;> simp [he]
  exact ⟨entry, by simpa only [hp, ObservedRecord.findEntry] using he⟩

end AdamW.EmpiricalV2
