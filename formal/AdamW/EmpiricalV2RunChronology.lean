import AdamW.EmpiricalV2Chronology

/-!
# Continuing optimizer-call counts across process segments

Counts are read only at `wrapper_update`. The first segment begins at zero;
later segments retain the preceding count even after a fresh restart or a
checkpoint restore. Every segment's complete supplied history is checked,
including histories with no selected evaluation captures. Pass identifiers
are unique across the run. Missing observations are not replaced by counts
inferred from epochs, budgets, or optimizer state.

These checks preserve the original run. They establish relationships among
supplied records, not execution, restoration fidelity, or a retained-training
budget. Association of captured training passes with these histories and
the complete version-2 report diagnostics require separate checks.
-/

namespace AdamW.EmpiricalV2.Chronology

def readBoundary (segment : SegmentRecord) : Option (Nat × Nat × UpdateHistory) := do
  let first ← segment.firstUpdate.atSite .wrapper_update
  let next ← segment.nextUpdate.atSite .wrapper_update
  let history ← segment.history.atSite .wrapper_update
  some (first, next, history)

theorem readBoundary_fields {segment : SegmentRecord} {first next : Nat}
    {history : UpdateHistory} (h : readBoundary segment = some (first, next, history)) :
    segment.firstUpdate = .observed .wrapper_update first ∧
    segment.nextUpdate = .observed .wrapper_update next ∧
    segment.history = .observed .wrapper_update history := by
  unfold readBoundary at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, hrest⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
  exact ⟨(Observation.atSite_eq_some _ _ _).mp ha,
    (Observation.atSite_eq_some _ _ _).mp hb,
    (Observation.atSite_eq_some _ _ _).mp hc⟩

def segmentChain (size batchSize : Nat) : Nat → Nat → List SegmentRecord → Prop
  | _, _, [] => True
  | index, first, segment :: rest =>
      segment.ordinal = index ∧
      match readBoundary segment with
      | none => False
      | some (start, next, history) =>
          start = first ∧ HistoryChecks size batchSize start next history ∧
          segmentChain size batchSize (index + 1) next rest

instance (size batchSize index first : Nat) (segments : List SegmentRecord) :
    Decidable (segmentChain size batchSize index first segments) := by
  induction segments generalizing index first with
  | nil => unfold segmentChain; infer_instance
  | cons segment rest ih =>
      unfold segmentChain
      cases readBoundary segment with
      | none => infer_instance
      | some boundary =>
          rcases boundary with ⟨start, next, history⟩
          letI := ih (index + 1) next
          infer_instance

/-- An invalid or absent history contributes no names here, but can never
pass `segmentChain`; the two conditions are used together. -/
def historyPassIds (segments : List SegmentRecord) : List String :=
  segments.flatMap fun segment =>
    match segment.history.atSite .wrapper_update with
    | none => []
    | some history => history.passes.map (·.id)

def RunChecks (size batchSize : Nat) (run : RunRecord) : Prop :=
  run.segments ≠ [] ∧ segmentChain size batchSize 0 0 run.segments ∧
    (historyPassIds run.segments).Nodup

instance (size batchSize : Nat) (run : RunRecord) : Decidable (RunChecks size batchSize run) := by
  unfold RunChecks
  infer_instance

abbrev CheckedRun (size batchSize : Nat) := {run : RunRecord // RunChecks size batchSize run}

def projectRun (size batchSize : Nat) (run : RunRecord) : Option (CheckedRun size batchSize) :=
  if valid : RunChecks size batchSize run then some ⟨run, valid⟩ else none

theorem projectRun_acceptance (size batchSize : Nat) (run : RunRecord) :
    (projectRun size batchSize run).isSome = true ↔ RunChecks size batchSize run := by
  by_cases valid : RunChecks size batchSize run <;> simp [projectRun, valid]

theorem projectRun_preserves {size batchSize : Nat} {run : RunRecord}
    {out : CheckedRun size batchSize} (h : projectRun size batchSize run = some out) :
    out.val = run := by
  unfold projectRun at h
  split_ifs at h
  · cases h
    rfl

/-- A chain's first history is read from the segment, checked in its entirety,
and followed at exactly its ending count. -/
theorem segmentChain_head {size batchSize index first : Nat} {segment : SegmentRecord}
    {rest : List SegmentRecord} (h : segmentChain size batchSize index first (segment :: rest)) :
    ∃ next history,
      segment.ordinal = index ∧ readBoundary segment = some (first, next, history) ∧
      HistoryChecks size batchSize first next history ∧
      segmentChain size batchSize (index + 1) next rest := by
  cases hb : readBoundary segment with
  | none => simp [segmentChain, hb] at h
  | some boundary =>
      rcases boundary with ⟨start, next, history⟩
      have hs : segment.ordinal = index ∧ start = first ∧
          HistoryChecks size batchSize start next history ∧
          segmentChain size batchSize (index + 1) next rest := by
        simpa only [segmentChain, hb] using h
      rcases hs with ⟨hi, rfl, hh, ht⟩
      exact ⟨next, history, hi, rfl, hh, ht⟩

theorem first_segment_starts_at_zero {size batchSize : Nat} (out : CheckedRun size batchSize) :
    ∃ segment rest next history,
      out.val.segments = segment :: rest ∧
      segment.firstUpdate = .observed .wrapper_update 0 ∧
      readBoundary segment = some (0, next, history) := by
  cases hs : out.val.segments with
  | nil => exact False.elim (out.property.1 hs)
  | cons segment rest =>
      have hc : segmentChain size batchSize 0 0 (segment :: rest) := by
        simpa only [hs] using out.property.2.1
      obtain ⟨next, history, _, hb, _, _⟩ := segmentChain_head hc
      exact ⟨segment, rest, next, history, rfl, (readBoundary_fields hb).1, hb⟩

theorem run_pass_names_unique {size batchSize : Nat} (out : CheckedRun size batchSize) :
    (historyPassIds out.val.segments).Nodup := out.property.2.2

end AdamW.EmpiricalV2.Chronology
