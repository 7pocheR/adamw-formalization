import AdamW.EmpiricalV2RunDecode

/-!
# Checking the supplied optimizer-call history of one process segment

This finite check implements the history-pass and call-order conditions of
the version-2 record format. Calls count attempted optimizer invocations,
including failed invocations. An unfinished pass may consume a batch without
invoking the optimizer. Calls must be an initial prefix of consumption, not
an arbitrary subsequence. Both array order and multiplicity are retained.

This component does not establish actual execution. Cross-segment boundaries,
run-wide pass-name uniqueness, capture-to-history association, observation
tags/sites, and the complete declared domain require additional checks. The
first count is supplied explicitly: a later fresh retry need not start at zero.
-/

namespace AdamW.EmpiricalV2.Chronology

def callsFor (history : UpdateHistory) (pass : HistoryPass) : List UpdateRecord :=
  history.calls.filter (fun call => call.pass == pass.id)

def expectedCalls (pass : HistoryPass) (count : Nat) : List UpdateRecord :=
  (pass.consumption.take count).zipIdx.map fun (enqueue, index) =>
    ⟨enqueue, pass.updateStart + index, pass.id⟩

def PassChecks (size batchSize : Nat) (history : UpdateHistory) (pass : HistoryPass) : Prop :=
  0 < size ∧ 0 < batchSize ∧ pass.size = size ∧ pass.batchSize = batchSize ∧
  pass.consumption.Nodup ∧
  (∀ enqueue ∈ pass.consumption, enqueue < ScheduleProperties.batchCount size batchSize) ∧
  (callsFor history pass).length ≤ pass.consumption.length ∧
  callsFor history pass = expectedCalls pass (callsFor history pass).length ∧
  (pass.ended = true →
    pass.consumption.length = ScheduleProperties.batchCount size batchSize ∧
    (callsFor history pass).length = pass.consumption.length)

instance (size batchSize : Nat) (history : UpdateHistory) (pass : HistoryPass) :
    Decidable (PassChecks size batchSize history pass) := by
  unfold PassChecks
  infer_instance

/-- A history pass begins where the preceding pass's attempted calls end. -/
def passChain (history : UpdateHistory) (next : Nat) : Nat → List HistoryPass → Prop
  | first, [] => first = next
  | first, pass :: rest => pass.updateStart = first ∧
      passChain history next (pass.updateStart + (callsFor history pass).length) rest

instance (history : UpdateHistory) (next first : Nat) (passes : List HistoryPass) :
    Decidable (passChain history next first passes) := by
  induction passes generalizing first with
  | nil => unfold passChain; infer_instance
  | cons pass rest ih =>
      unfold passChain
      letI := ih (pass.updateStart + (callsFor history pass).length)
      infer_instance

def HistoryChecks (size batchSize first next : Nat) (history : UpdateHistory) : Prop :=
  first ≤ next ∧
  history.calls.map (·.ordinal) = List.range' first (next - first) ∧
  (history.passes.map (·.id)).Nodup ∧
  (∀ pass ∈ history.passes, PassChecks size batchSize history pass) ∧
  history.calls = history.passes.flatMap (callsFor history) ∧
  passChain history next first history.passes

instance (size batchSize first next : Nat) (history : UpdateHistory) :
    Decidable (HistoryChecks size batchSize first next history) := by
  unfold HistoryChecks
  infer_instance

abbrev CheckedHistory (size batchSize first next : Nat) :=
  {history : UpdateHistory // HistoryChecks size batchSize first next history}

def projectHistory (size batchSize first next : Nat) (history : UpdateHistory) :
    Option (CheckedHistory size batchSize first next) :=
  if valid : HistoryChecks size batchSize first next history then
    some ⟨history, valid⟩
  else none

theorem projectHistory_acceptance (size batchSize first next : Nat) (history : UpdateHistory) :
    (projectHistory size batchSize first next history).isSome = true ↔
      HistoryChecks size batchSize first next history := by
  by_cases valid : HistoryChecks size batchSize first next history <;>
    simp [projectHistory, valid]

/-- The checker returns the original records; it never reconstructs a history
from the counts, removes a call, or fills a missing update. -/
theorem projectHistory_preserves {size batchSize first next : Nat}
    {history : UpdateHistory} {out : CheckedHistory size batchSize first next}
    (h : projectHistory size batchSize first next history = some out) :
    out.val = history := by
  unfold projectHistory at h
  split_ifs at h
  · cases h
    rfl

theorem consecutive_ordinals {size batchSize first next : Nat}
    (out : CheckedHistory size batchSize first next) :
    out.val.calls.map (·.ordinal) = List.range' first (next - first) :=
  out.property.2.1

theorem consumed_prefix {size batchSize first next : Nat}
    (out : CheckedHistory size batchSize first next) (pass : HistoryPass)
    (member : pass ∈ out.val.passes) :
    callsFor out.val pass = expectedCalls pass (callsFor out.val pass).length :=
  (out.property.2.2.2.1 pass member).2.2.2.2.2.2.2.1

theorem history_order {size batchSize first next : Nat}
    (out : CheckedHistory size batchSize first next) :
    out.val.calls = out.val.passes.flatMap (callsFor out.val) :=
  out.property.2.2.2.2.1

end AdamW.EmpiricalV2.Chronology
