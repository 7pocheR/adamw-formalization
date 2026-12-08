import AdamW.EmpiricalV2Chronology
import AdamW.EmpiricalV2ObservedDecode

/-!
# Matching a captured training pass to its segment history

The capture's segment is an array index. Its history pass is resolved uniquely
by identifier in that segment, and the supplied geometry, consumption, ended
flag and starting count must agree. Batch records remain in enqueue order;
invocation order is the history's consumption order. An observed update is
required for each invocation, and only the noninvoked complement may retain
`unobserved/notReached`.

The whole-run history checker supplies ordinal coverage and valid call prefixes.
This component supplies the additional association for one represented pass.
Neither check proves actual execution, successful optimizer return, or a
training budget. Tensor values, losses and unrelated capture fields remain
untouched and require their own projections.
-/

namespace AdamW.EmpiricalV2.Chronology

open Decode

def BatchUpdateChecks (history : UpdateHistory) (hp : HistoryPass) (batch : Batch) : Prop :=
  let position := hp.consumption.idxOf batch.enqueue
  if position < (callsFor history hp).length then
    batch.update = .observed .wrapper_update (hp.updateStart + position)
  else batch.update = .unobserved .notReached

instance (history : UpdateHistory) (hp : HistoryPass) (batch : Batch) :
    Decidable (BatchUpdateChecks history hp batch) := by
  unfold BatchUpdateChecks
  infer_instance

def CapturedPassChecks (history : UpdateHistory) (hp : HistoryPass) (pass : Pass) : Prop :=
  pass.kind = .train ∧ hp.id = pass.id ∧ hp.size = pass.size ∧
  hp.batchSize = pass.batchSize ∧ hp.consumption = pass.consumption ∧
  hp.ended = pass.ended ∧ pass.updateStart = .observed .wrapper_update hp.updateStart ∧
  pass.batches.map (·.enqueue) = List.range pass.batches.length ∧
  pass.batches.length ≤ ScheduleProperties.batchCount pass.size pass.batchSize ∧
  (∀ enqueue ∈ pass.consumption, enqueue < pass.batches.length) ∧
  (∀ batch ∈ pass.batches, BatchUpdateChecks history hp batch)

instance (history : UpdateHistory) (hp : HistoryPass) (pass : Pass) :
    Decidable (CapturedPassChecks history hp pass) := by
  unfold CapturedPassChecks
  infer_instance

def projectPassHistory (run : RunRecord) (index : Nat) (pass : Pass) : Option HistoryPass := do
  let segment ← run.segments[index]?
  let history ← segment.history.atSite .wrapper_update
  let hp ← uniqueBy (fun p => p.id == pass.id) history.passes
  if CapturedPassChecks history hp pass then some hp else none

theorem projectPassHistory_fields {run : RunRecord} {index : Nat} {pass : Pass}
    {hp : HistoryPass} (h : projectPassHistory run index pass = some hp) :
    ∃ segment history,
      run.segments[index]? = some segment ∧
      segment.history = .observed .wrapper_update history ∧
      uniqueBy (fun p => p.id == pass.id) history.passes = some hp ∧
      CapturedPassChecks history hp pass := by
  unfold projectPassHistory at h
  obtain ⟨segment, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨history, hh, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨found, hf, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with valid
  · cases h
    exact ⟨segment, history, hs, (Observation.atSite_eq_some _ _ _).mp hh, hf, valid⟩

/-- Invocation ordinals retain the pass's starting count, not merely its
local consumption position. -/
theorem captured_update_ordinal {history : UpdateHistory} {hp : HistoryPass}
    {pass : Pass} (checked : CapturedPassChecks history hp pass) {batch : Batch}
    (member : batch ∈ pass.batches)
    (invoked : hp.consumption.idxOf batch.enqueue < (callsFor history hp).length) :
    batch.update = .observed .wrapper_update
      (hp.updateStart + hp.consumption.idxOf batch.enqueue) := by
  have h := checked.2.2.2.2.2.2.2.2.2.2 batch member
  simpa only [BatchUpdateChecks, if_pos invoked] using h

theorem captured_noninvoked_update {history : UpdateHistory} {hp : HistoryPass}
    {pass : Pass} (checked : CapturedPassChecks history hp pass) {batch : Batch}
    (member : batch ∈ pass.batches)
    (notInvoked : ¬ hp.consumption.idxOf batch.enqueue < (callsFor history hp).length) :
    batch.update = .unobserved .notReached := by
  have h := checked.2.2.2.2.2.2.2.2.2.2 batch member
  simpa only [BatchUpdateChecks, if_neg notInvoked] using h

/-- A missing payload or missing training observation represents no training
Pass. An actual supplied Pass must retain its site and segment association.
This does not waive the independent attachment-completeness requirements. -/
def trainingCapture (capture : Capture) : Option (List (Nat × Pass)) :=
  match capture.payload with
  | none => some []
  | some payload =>
      match payload.train with
      | .observed .pass_return pass =>
          match capture.segment with
          | some index => some [(index, pass)]
          | none => none
      | .unknown _ | .unobserved _ => some []
      | _ => none

def capturesForRun (doc : ObservedRecord) (key : RunKey) : List Capture :=
  (doc.entries.filter fun entry =>
    entry.key.experiment == key.experiment && entry.key.seed == key.seed &&
    entry.key.rate == key.rate && entry.key.decay == key.decay).flatMap (·.captures)

/-- Every matching entry and capture is visited, not only selected endpoints.
No failed reader is removed from the list. -/
def representedTraining (doc : ObservedRecord) (key : RunKey) : Option (List (Nat × Pass)) :=
  (readList trainingCapture (capturesForRun doc key)).map List.flatten

theorem representedTraining_fields {doc : ObservedRecord} {key : RunKey}
    {out : List (Nat × Pass)} (h : representedTraining doc key = some out) :
    ∃ rows,
      List.Forall₂ (fun capture row => trainingCapture capture = some row)
        (capturesForRun doc key) rows ∧ rows.flatten = out := by
  obtain ⟨rows, hr, ho⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rows, (readList_eq_some _ _ _).mp hr, ho⟩

def TrainingHistoryChecks (run : RunRecord) (represented : List (Nat × Pass)) : Prop :=
  (∀ pair ∈ represented, (projectPassHistory run pair.1 pair.2).isSome = true) ∧
  (∀ a ∈ represented, ∀ b ∈ represented, a.2.id = b.2.id → a = b)

instance (run : RunRecord) (represented : List (Nat × Pass)) :
    Decidable (TrainingHistoryChecks run represented) := by
  unfold TrainingHistoryChecks
  infer_instance

theorem repeated_training_pass_preserves_record {run : RunRecord}
    {represented : List (Nat × Pass)} (checked : TrainingHistoryChecks run represented)
    {a b : Nat × Pass} (ha : a ∈ represented) (hb : b ∈ represented)
    (same : a.2.id = b.2.id) : a.1 = b.1 ∧ a.2 = b.2 := by
  exact Prod.mk.inj (checked.2 a ha b hb same)

end AdamW.EmpiricalV2.Chronology
