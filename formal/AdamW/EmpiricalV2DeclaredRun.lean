import AdamW.EmpiricalV2ExpectedExperiment

/-!
# Matching a supplied run to its declared parameter cell

The experiment identifier, unique declared seed identifier and original axis
indices are checked before comparing observed option words. Segment contexts
resolve uniquely from the same Observed record. Additional expected options
remain conjuncts, including explicit nil and unspecified expectations.

A seed identifier selects a declaration; it does not prove native seeding,
independence or a random-generator trace. Matching options does not prove
method dispatch, checkpoint/epoch correspondence, artifact resolution,
whole-document validity or execution. An empty segment list has no context
from which a checked cell can be obtained.
-/

namespace AdamW.EmpiricalV2

open Decode EmpiricalWire

structure DeclaredRunCell (e : ExperimentRecord) where
  seed : SeedRecord
  rate : Fin e.rates.length
  decay : Fin e.decays.length
  deriving DecidableEq, Repr

def readDeclaredRunCell (e : ExperimentRecord) (key : RunKey) : Option (DeclaredRunCell e) := do
  if key.experiment = e.id then
    let seed ← uniqueBy (fun s => s.id == key.seed) e.seeds
    if hr : key.rate < e.rates.length then
      if hd : key.decay < e.decays.length then some ⟨seed, ⟨key.rate, hr⟩, ⟨key.decay, hd⟩⟩
      else none
    else none
  else none

theorem readDeclaredRunCell_fields {e : ExperimentRecord} {key : RunKey}
    {cell : DeclaredRunCell e} (h : readDeclaredRunCell e key = some cell) :
    key.experiment = e.id ∧
    uniqueBy (fun s => s.id == key.seed) e.seeds = some cell.seed ∧
    cell.seed ∈ e.seeds ∧ cell.seed.id = key.seed ∧
    cell.rate.val = key.rate ∧ cell.decay.val = key.decay := by
  unfold readDeclaredRunCell at h
  by_cases hi : key.experiment = e.id
  · rw [if_pos hi] at h
    obtain ⟨seed, hs, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hr hd
    · cases Option.some.inj h
      obtain ⟨hm, hid⟩ := uniqueBy_member hs
      exact ⟨hi, hs, hm, by simpa only [beq_iff_eq] using hid, rfl, rfl⟩
  · simp [hi] at h

theorem readDeclaredRunCell_in_domain {e : ExperimentRecord} {key : RunKey}
    {cell : DeclaredRunCell e} (h : readDeclaredRunCell e key = some cell) : key ∈ e.runKeys := by
  have hf := readDeclaredRunCell_fields h
  apply (e.mem_runKeys key).mpr
  refine ⟨hf.1, ⟨cell.seed, hf.2.2.1, hf.2.2.2.1⟩, ?_, ?_⟩
  · simpa only [← hf.2.2.2.2.1] using cell.rate.isLt
  · simpa only [← hf.2.2.2.2.2] using cell.decay.isLt

structure MatchedRunContext (e : ExperimentRecord) where
  cell : DeclaredRunCell e
  context : ContextRecord
  deriving DecidableEq, Repr

def matchRunContext (doc : ObservedRecord) (e : ExperimentRecord) (key : RunKey)
    (contextId : String) : Option (MatchedRunContext e) := do
  let cell ← readDeclaredRunCell e key
  let context ← doc.findContext contextId
  if experimentCellOptionsMatch e cell.rate cell.decay context.options = true then
    some ⟨cell, context⟩
  else none

theorem matchRunContext_fields {doc : ObservedRecord} {e : ExperimentRecord} {key : RunKey}
    {contextId : String} {out : MatchedRunContext e}
    (h : matchRunContext doc e key contextId = some out) :
    readDeclaredRunCell e key = some out.cell ∧ doc.findContext contextId = some out.context ∧
      experimentCellOptionsMatch e out.cell.rate out.cell.decay out.context.options = true := by
  unfold matchRunContext at h
  obtain ⟨cell, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨context, ho, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hm
  · cases Option.some.inj h
    exact ⟨hc, ho, hm⟩

/-- Selects the segment by array index, never by the stored ordinal. -/
def matchRunSegment (doc : ObservedRecord) (e : ExperimentRecord) (key : RunKey)
    (index : Nat) : Option (MatchedRunContext e) := do
  let run ← doc.findRun key
  let segment ← run.segments[index]?
  matchRunContext doc e key segment.context

theorem matchRunSegment_fields {doc : ObservedRecord} {e : ExperimentRecord} {key : RunKey}
    {index : Nat} {out : MatchedRunContext e} (h : matchRunSegment doc e key index = some out) :
    ∃ run segment, doc.findRun key = some run ∧ run.segments[index]? = some segment ∧
      readDeclaredRunCell e key = some out.cell ∧
      doc.findContext segment.context = some out.context ∧
      experimentCellOptionsMatch e out.cell.rate out.cell.decay out.context.options = true := by
  unfold matchRunSegment at h
  obtain ⟨run, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨segment, hs, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨run, segment, hr, hs, matchRunContext_fields h⟩

/-- Both words in a successful segment match denote the values of its declared
grid cell. The nominal rational need not equal either word's loaded value. -/
theorem matchRunSegment_values {doc : ObservedRecord} {v : V} {e : ExperimentRecord}
    {key : RunKey} {index : Nat} {out : MatchedRunContext e}
    (he : readExperimentRecord v = some e)
    (grid : ExperimentComparisons.ParameterGrid e.rates.length e.decays.length)
    (hg : experimentGrid e = some grid) (h : matchRunSegment doc e key index = some out) :
    key ∈ e.runKeys ∧ out.cell.rate.val = key.rate ∧ out.cell.decay.val = key.decay ∧
    (∃ w, lookupOption out.context.options "LR" = some (.observed .options_after_parse (.number w)) ∧
      BinaryFloat.toRat w = some (grid.learningRate out.cell.rate)) ∧
    (∃ w, lookupOption out.context.options "weightDecay" =
      some (.observed .options_after_parse (.number w)) ∧
      BinaryFloat.toRat w = some (grid.decay out.cell.decay)) := by
  obtain ⟨_, _, _, _, hc, _, hm⟩ := matchRunSegment_fields h
  have hf := readDeclaredRunCell_fields hc
  exact ⟨readDeclaredRunCell_in_domain hc, hf.2.2.2.2.1, hf.2.2.2.2.2,
    experimentCell_values he grid hg out.cell.rate out.cell.decay out.context.options hm⟩

/-- No capture or observed value is altered to make a context match. -/
theorem matchRunContext_member {doc : ObservedRecord} {e : ExperimentRecord} {key : RunKey}
    {contextId : String} {out : MatchedRunContext e}
    (h : matchRunContext doc e key contextId = some out) :
    out.context ∈ doc.contexts ∧ out.context.id = contextId := by
  have hc := (matchRunContext_fields h).2.1
  obtain ⟨hm, hi⟩ := uniqueBy_member hc
  exact ⟨hm, by simpa only [beq_iff_eq] using hi⟩

end AdamW.EmpiricalV2
