import AdamW.EmpiricalV2ContextDecode
import AdamW.EmpiricalV2CaptureDecode
import AdamW.EmpiricalWireParser

/-!
# Reading a complete observed record and retaining its enclosing associations

The structural decoder consumes every member of the observed document and
all contained records, preserving collection order and multiplicity. It checks
the literal version and kind. This does not implement every stage of the
version-2 report contract: Expected decoding, contextual applicability,
chronology, reference resolution and complete declared-domain comparison
remain separate obligations. Tensor storage is inline-only.

The byte reader uses the existing canonical JSON parser, not an assumed
correspondence to a separately supplied tree. Unique lookup rejects duplicate
targets; it never selects the first or last of them.
-/

namespace AdamW.EmpiricalV2

structure ObservedRecord where
  contexts : List ContextRecord
  entries : List EntryRecord
  expected : Ref
  format : String
  id : String
  kind : String
  purpose : Purpose
  runs : List RunRecord
  deriving DecidableEq, Repr

end AdamW.EmpiricalV2

namespace AdamW.EmpiricalV2.Decode

open EmpiricalWire

def readLiteral (text : String) (v : V) : Option String :=
  keep (fun s => s = text) (readString v)

theorem readLiteral_eq_some (text : String) (v : V) (s : String) :
    readLiteral text v = some s ↔ v = .string text ∧ s = text := by
  simp only [readLiteral, keep_eq_some, readString_eq_some]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

def purposeText : Purpose → String
  | .synthetic => "synthetic"
  | .empirical => "empirical"

def readPurpose : V → Option Purpose :=
  readEnum [.synthetic, .empirical] purposeText

theorem readPurpose_eq_some (v : V) (p : Purpose) :
    readPurpose v = some p ↔ v = .string (purposeText p) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases p <;> decide +kernel

def observedKeys : List String := ["contexts", "entries", "expected", "format", "id", "kind", "purpose", "runs"]

theorem observedKeys_strict : KeysStrict observedKeys := by decide +kernel

def readObservedRecord (v : V) : Option ObservedRecord := do
  let members ← closedObject observedKeys v
  let a0 ← memberRead members "contexts" (readArray readContextRecord)
  let a1 ← memberRead members "entries" (readArray readEntryRecord)
  let a2 ← memberRead members "expected" readRef
  let a3 ← memberRead members "format" (readLiteral "adamw-empirical/2")
  let a4 ← memberRead members "id" readID
  let a5 ← memberRead members "kind" (readLiteral "observed")
  let a6 ← memberRead members "purpose" readPurpose
  let a7 ← memberRead members "runs" (readArray readRunRecord)
  some ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩

def ObservedRecordFields (v : V) (r : ObservedRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = observedKeys ∧
    canonical v = true ∧
    memberRead members "contexts" (readArray readContextRecord) = some r.contexts ∧
    memberRead members "entries" (readArray readEntryRecord) = some r.entries ∧
    memberRead members "expected" readRef = some r.expected ∧
    memberRead members "format" (readLiteral "adamw-empirical/2") = some r.format ∧
    memberRead members "id" readID = some r.id ∧
    memberRead members "kind" (readLiteral "observed") = some r.kind ∧
    memberRead members "purpose" readPurpose = some r.purpose ∧
    memberRead members "runs" (readArray readRunRecord) = some r.runs

theorem readObservedRecord_eq_some (v : V) (r : ObservedRecord) :
    readObservedRecord v = some r ↔ ObservedRecordFields v r := by
  constructor
  · intro accepted
    unfold readObservedRecord at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a0, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a1, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a2, h3, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a3, h4, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a4, h5, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a5, h6, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a6, h7, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a7, h8, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst r
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨members, hv, hk, hc, h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readObservedRecord
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.contexts, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.entries, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.expected, h3, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.format, h4, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.id, h5, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.kind, h6, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.purpose, h7, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.runs, h8, ?_⟩
    rfl

def readObservedBytes (bytes : List UInt8) : Option ObservedRecord := do
  let tree ← EmpiricalWire.decode bytes
  readObservedRecord tree

/-- Every context, run and entry remains at its original collection position. -/
theorem readObservedRecord_collections (v : V) (r : ObservedRecord)
    (h : readObservedRecord v = some r) :
    (∃ xs, field? v "contexts" = some (.array xs) ∧
      List.Forall₂ (fun x c => readContextRecord x = some c) xs r.contexts) ∧
    (∃ xs, field? v "entries" = some (.array xs) ∧
      List.Forall₂ (fun x e => readEntryRecord x = some e) xs r.entries) ∧
    (∃ xs, field? v "runs" = some (.array xs) ∧
      List.Forall₂ (fun x a => readRunRecord x = some a) xs r.runs) := by
  obtain ⟨members, hv, _, _, hc, he, _, _, _, _, _, hr⟩ :=
    (readObservedRecord_eq_some v r).mp h
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨child, hfield, hread⟩ := fieldsRead hv hc
    obtain ⟨xs, rfl, hxs⟩ := (readArray_eq_some _ _ _).mp hread
    exact ⟨xs, hfield, hxs⟩
  · obtain ⟨child, hfield, hread⟩ := fieldsRead hv he
    obtain ⟨xs, rfl, hxs⟩ := (readArray_eq_some _ _ _).mp hread
    exact ⟨xs, hfield, hxs⟩
  · obtain ⟨child, hfield, hread⟩ := fieldsRead hv hr
    obtain ⟨xs, rfl, hxs⟩ := (readArray_eq_some _ _ _).mp hread
    exact ⟨xs, hfield, hxs⟩

/-- The enclosing syntax is computed from these exact bytes. -/
theorem readObservedBytes_fields (bytes : List UInt8) (r : ObservedRecord)
    (h : readObservedBytes bytes = some r) :
    ∃ tree, EmpiricalWire.decode bytes = some tree ∧
      encodeDocument tree = bytes ∧ ObservedRecordFields tree r := by
  obtain ⟨tree, ht, hr⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨tree, ht, EmpiricalWire.decode_preserves ht,
    (readObservedRecord_eq_some tree r).mp hr⟩

/-- Duplicate targets are unresolved, even when their records are identical. -/
def uniqueBy {α : Type} (p : α → Bool) (xs : List α) : Option α :=
  match xs.filter p with
  | [x] => some x
  | _ => none

theorem uniqueBy_eq_some {α : Type} (p : α → Bool) (xs : List α) (x : α) :
    uniqueBy p xs = some x ↔ xs.filter p = [x] := by
  unfold uniqueBy
  cases h : xs.filter p with
  | nil => simp
  | cons a rest =>
      cases rest with
      | nil => simp
      | cons b rest => simp

theorem uniqueBy_member {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : uniqueBy p xs = some x) : x ∈ xs ∧ p x = true := by
  have hf := (uniqueBy_eq_some p xs x).mp h
  have hx : x ∈ xs.filter p := by rw [hf]; simp
  exact List.mem_filter.mp hx

end AdamW.EmpiricalV2.Decode

namespace AdamW.EmpiricalV2

open Decode

def ObservedRecord.findRun (doc : ObservedRecord) (key : RunKey) : Option RunRecord :=
  uniqueBy (fun r => r.key == key) doc.runs

def ObservedRecord.findEntry (doc : ObservedRecord) (key : EntryKey) : Option EntryRecord :=
  uniqueBy (fun e => e.key == key) doc.entries

def ObservedRecord.findContext (doc : ObservedRecord) (id : String) : Option ContextRecord :=
  uniqueBy (fun c => c.id == id) doc.contexts

/-- Segment references resolve by array index, not by stored ordinal. -/
def ObservedRecord.segmentContext (doc : ObservedRecord) (key : RunKey) (index : Nat) :
    Option (RunRecord × SegmentRecord × ContextRecord) := do
  let run ← doc.findRun key
  let segment ← run.segments[index]?
  let context ← doc.findContext segment.context
  some (run, segment, context)

theorem ObservedRecord.segmentContext_fields (doc : ObservedRecord) (key : RunKey)
    (index : Nat) (run : RunRecord) (segment : SegmentRecord) (context : ContextRecord)
    (h : doc.segmentContext key index = some (run, segment, context)) :
    doc.findRun key = some run ∧ run.segments[index]? = some segment ∧
      doc.findContext segment.context = some context := by
  unfold ObservedRecord.segmentContext at h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, heq⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨hr, hs, hc⟩

end AdamW.EmpiricalV2

