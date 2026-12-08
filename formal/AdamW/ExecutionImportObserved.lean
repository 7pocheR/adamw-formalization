import AdamW.ExecutionImport
import AdamW.ExecutionObservedOptions
import AdamW.EmpiricalV2ObservedDecode

/-!
# Importing explicitly selected captures from the decoded observed document

The source of context, run, segment and entry records is one byte-decoded
document. Selection is explicit: one segment array index and one capture
array index for each consecutive checkpoint. Duplicate lookup targets,
absent entries and failed decodings reject; records are not replaced by
expected values. All unselected records remain in the decoded document.

The source-associated domain additionally checks a fresh segment, its stored
ordinal, context-local tag/site rules, all modeled option values, and exact
LR/weightDecay words. This is not complete version-2 conformance or proof
that execution occurred. Expected decoding, complete-domain/attachment and
chronology checks, actual artifact resolution and execution remain separate.
-/

namespace AdamW.Execution

open EmpiricalV2.Decode

def selectObservedEntry (doc : EmpiricalV2.ObservedRecord) (run : EmpiricalV2.RunRecord)
    (key : EmpiricalV2.RunKey) (position : ℕ × ℕ) :
    Option (ℕ × EmpiricalV2.Entry) := do
  let entry ← doc.findEntry ⟨key.experiment, key.seed, key.rate, key.decay, position.2⟩
  some (position.1, ⟨doc.id, doc.expected, doc.purpose, entry.key,
    run.segments.map (·.context), entry.captures⟩)

def selectObservedRun (doc : EmpiricalV2.ObservedRecord) (key : EmpiricalV2.RunKey)
    (segment : ℕ) (positions : List ℕ) : Option RunCaptures := do
  let run ← doc.findRun key
  let entries ← readList (selectObservedEntry doc run key) positions.zipIdx
  some ⟨doc.id, run.segments.map (·.context), segment, key.experiment, key.seed,
    key.rate, key.decay, entries⟩

/-- The selections retain the source entry and enclosing document, not supplied substitutes. -/
theorem selectObservedEntry_fields (doc : EmpiricalV2.ObservedRecord)
    (run : EmpiricalV2.RunRecord) (key : EmpiricalV2.RunKey) (position : ℕ × ℕ)
    (out : ℕ × EmpiricalV2.Entry) (h : selectObservedEntry doc run key position = some out) :
    ∃ entry, doc.findEntry ⟨key.experiment, key.seed, key.rate, key.decay, position.2⟩ =
      some entry ∧ out.1 = position.1 ∧ out.2.documentId = doc.id ∧
      out.2.expected = doc.expected ∧ out.2.purpose = doc.purpose ∧
      out.2.key = entry.key ∧ out.2.segmentContexts = run.segments.map (·.context) ∧
      out.2.captures = entry.captures := by
  unfold selectObservedEntry at h
  obtain ⟨entry, he, h⟩ := Option.bind_eq_some_iff.mp h
  have eq := Option.some.inj h
  subst out
  exact ⟨entry, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every requested position is processed; no absent or failed reader is dropped. -/
theorem selectObservedRun_fields (doc : EmpiricalV2.ObservedRecord) (key : EmpiricalV2.RunKey)
    (segment : ℕ) (positions : List ℕ) (out : RunCaptures)
    (h : selectObservedRun doc key segment positions = some out) :
    ∃ run, doc.findRun key = some run ∧ out.document = doc.id ∧
      out.segments = run.segments.map (·.context) ∧ out.segment = segment ∧
      out.experiment = key.experiment ∧ out.seed = key.seed ∧ out.rate = key.rate ∧
      out.decay = key.decay ∧
      List.Forall₂ (fun p e => selectObservedEntry doc run key p = some e)
        positions.zipIdx out.captures := by
  unfold selectObservedRun at h
  obtain ⟨run, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entries, he, h⟩ := Option.bind_eq_some_iff.mp h
  have eq := Option.some.inj h
  subst out
  exact ⟨run, hr, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (readList_eq_some _ _ _).mp he⟩

variable {C σ ρ : Type*} {m r d : ℕ} {e : EmpiricalV2.Expected}

/-- Exact words supplement rational option matching, retaining the sign of zero. -/
def observedOptionsAgree (des : ImportDesignation C σ ρ m e r d)
    (key : EmpiricalV2.RunKey) (context : EmpiricalV2.ContextRecord) : Bool :=
  if ha : key.rate < r then
    if hb : key.decay < d then
      match des.seedOf key.seed with
      | none => false
      | some seed =>
          ObservedOptions.agrees context.options (des.options (⟨key.rate, ha⟩, ⟨key.decay, hb⟩) seed) &&
          decide (optionWord context "LR" = some (des.loading.rate ⟨key.rate, ha⟩).word) &&
          decide (optionWord context "weightDecay" = some (des.loading.decay ⟨key.decay, hb⟩).word)
    else false
  else false

theorem observedOptionsAgree_fields (des : ImportDesignation C σ ρ m e r d)
    (key : EmpiricalV2.RunKey) (context : EmpiricalV2.ContextRecord)
    (h : observedOptionsAgree des key context = true) :
    ∃ (ha : key.rate < r) (hb : key.decay < d) (seed : ℕ),
      des.seedOf key.seed = some seed ∧
      ObservedOptions.agrees context.options (des.options (⟨key.rate, ha⟩, ⟨key.decay, hb⟩) seed) = true ∧
      optionWord context "LR" = some (des.loading.rate ⟨key.rate, ha⟩).word ∧
      optionWord context "weightDecay" = some (des.loading.decay ⟨key.decay, hb⟩).word := by
  unfold observedOptionsAgree at h
  split_ifs at h with ha hb
  · cases hs : des.seedOf key.seed with
    | none => simp [hs] at h
    | some seed =>
        simp only [hs, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
        exact ⟨ha, hb, seed, rfl, h⟩
  all_goals cases h

def observedFreshChecks (doc : EmpiricalV2.ObservedRecord) (e : EmpiricalV2.Expected)
    (index : ℕ) (segment : EmpiricalV2.SegmentRecord) (context : EmpiricalV2.ContextRecord) : Prop :=
  doc.expected = e.document ∧ doc.purpose = e.purpose ∧
  segment.ordinal = index ∧ segment.start = .fresh ∧
  segment.restore = .notApplicable .freshSegment ∧
  contextTagsApplicable context = true ∧ contextSitesCorrect context = true

instance (doc : EmpiricalV2.ObservedRecord) (e : EmpiricalV2.Expected) (index : ℕ)
    (segment : EmpiricalV2.SegmentRecord) (context : EmpiricalV2.ContextRecord) :
    Decidable (observedFreshChecks doc e index segment context) := by
  unfold observedFreshChecks
  infer_instance

def importObserved (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (bytes : List UInt8) (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ) :
    Option (ImportedRun e.evaluationSize e.classes) := do
  let doc ← readObservedBytes bytes
  let (_, episode, context) ← doc.segmentContext key segment
  if observedFreshChecks doc e segment episode context ∧ observedOptionsAgree des key context = true then
    let selected ← selectObservedRun doc key segment positions
    importKeyed e des selected
  else none

/-- Both source context and imported entries come from the same decoded bytes. -/
theorem importObserved_fields {des : ImportDesignation C σ ρ m e r d}
    {bytes : List UInt8} {key : EmpiricalV2.RunKey} {segment : ℕ} {positions : List ℕ}
    {out : ImportedRun e.evaluationSize e.classes}
    (h : importObserved e des bytes key segment positions = some out) :
    ∃ doc run episode context selected,
      readObservedBytes bytes = some doc ∧
      doc.segmentContext key segment = some (run, episode, context) ∧
      observedFreshChecks doc e segment episode context ∧ observedOptionsAgree des key context = true ∧
      selectObservedRun doc key segment positions = some selected ∧
      importKeyed e des selected = some out := by
  unfold importObserved at h
  obtain ⟨doc, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨run, episode, context⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with checks
  · obtain ⟨selected, hs, hi⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨doc, run, episode, context, selected, hd, hc, checks.1, checks.2, hs, hi⟩

end AdamW.Execution
