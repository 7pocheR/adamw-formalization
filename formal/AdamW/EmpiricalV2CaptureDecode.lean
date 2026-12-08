import AdamW.EmpiricalV2RunDecode

/-!
# Structural readers of version-2 entry and capture records

All captures and their order are retained, including failure flags, null
payloads, diagnostics, selection records and checkpoint references. Nullable
members are distinguished from undecodable members. These readers do not
select a successful retry, certify whole-document conformance, resolve
external references or establish execution. Tensor storage has the same
explicit inline-only successful domain as readPassRecord.
-/

namespace AdamW.EmpiricalV2

/-- A wire Entry before enclosing document and run associations are resolved. -/
structure EntryRecord where
  key : EntryKey
  captures : List Capture
  deriving DecidableEq, Repr

end AdamW.EmpiricalV2

namespace AdamW.EmpiricalV2.Decode

open EmpiricalWire

def selectionKeys : List String := ["afterTop1", "afterTop5", "beforeTop1", "beforeTop5", "bestModel", "testTop1", "testTop5"]

theorem selectionKeys_strict : KeysStrict selectionKeys := by decide +kernel

def readSelection (v : V) : Option Selection := do
  let members ← closedObject selectionKeys v
  let a0 ← memberRead members "afterTop1" readM
  let a1 ← memberRead members "afterTop5" readM
  let a2 ← memberRead members "beforeTop1" readM
  let a3 ← memberRead members "beforeTop5" readM
  let a4 ← memberRead members "bestModel" readBool
  let a5 ← memberRead members "testTop1" readM
  let a6 ← memberRead members "testTop5" readM
  some ⟨a2, a3, a5, a6, a4, a0, a1⟩

def SelectionFields (v : V) (r : Selection) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = selectionKeys ∧
    canonical v = true ∧
    memberRead members "afterTop1" readM = some r.afterTop1 ∧
    memberRead members "afterTop5" readM = some r.afterTop5 ∧
    memberRead members "beforeTop1" readM = some r.beforeTop1 ∧
    memberRead members "beforeTop5" readM = some r.beforeTop5 ∧
    memberRead members "bestModel" readBool = some r.bestModel ∧
    memberRead members "testTop1" readM = some r.testTop1 ∧
    memberRead members "testTop5" readM = some r.testTop5

theorem readSelection_eq_some (v : V) (r : Selection) :
    readSelection v = some r ↔ SelectionFields v r := by
  constructor
  · intro accepted
    unfold readSelection at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a0, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a1, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a2, h3, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a3, h4, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a4, h5, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a5, h6, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a6, h7, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst r
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨members, hv, hk, hc, h1, h2, h3, h4, h5, h6, h7⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readSelection
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.afterTop1, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.afterTop5, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.beforeTop1, h3, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.beforeTop5, h4, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.bestModel, h5, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.testTop1, h6, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.testTop5, h7, ?_⟩
    rfl

def snapshotKeys : List String := ["model", "optimizer"]

theorem snapshotKeys_strict : KeysStrict snapshotKeys := by decide +kernel

def readSnapshot (v : V) : Option Snapshot := do
  let members ← closedObject snapshotKeys v
  let a0 ← memberRead members "model" readRef
  let a1 ← memberRead members "optimizer" readRef
  some ⟨a0, a1⟩

def SnapshotFields (v : V) (r : Snapshot) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = snapshotKeys ∧
    canonical v = true ∧
    memberRead members "model" readRef = some r.model ∧
    memberRead members "optimizer" readRef = some r.optimizer

theorem readSnapshot_eq_some (v : V) (r : Snapshot) :
    readSnapshot v = some r ↔ SnapshotFields v r := by
  constructor
  · intro accepted
    unfold readSnapshot at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a0, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a1, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst r
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2⟩
  · rintro ⟨members, hv, hk, hc, h1, h2⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readSnapshot
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.model, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.optimizer, h2, ?_⟩
    rfl

def payloadKeys : List String := ["checkpoint", "selection", "test", "train"]

theorem payloadKeys_strict : KeysStrict payloadKeys := by decide +kernel

def readPayload (v : V) : Option Payload := do
  let members ← closedObject payloadKeys v
  let a0 ← memberRead members "checkpoint" (readObservation readSnapshot)
  let a1 ← memberRead members "selection" (readObservation readSelection)
  let a2 ← memberRead members "test" readPassRecord
  let a3 ← memberRead members "train" (readObservation readPassRecord)
  some ⟨a2, a3, a1, a0⟩

def PayloadFields (v : V) (r : Payload) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = payloadKeys ∧
    canonical v = true ∧
    memberRead members "checkpoint" (readObservation readSnapshot) = some r.checkpoint ∧
    memberRead members "selection" (readObservation readSelection) = some r.selection ∧
    memberRead members "test" readPassRecord = some r.test ∧
    memberRead members "train" (readObservation readPassRecord) = some r.train

theorem readPayload_eq_some (v : V) (r : Payload) :
    readPayload v = some r ↔ PayloadFields v r := by
  constructor
  · intro accepted
    unfold readPayload at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a0, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a1, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a2, h3, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a3, h4, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst r
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2, h3, h4⟩
  · rintro ⟨members, hv, hk, hc, h1, h2, h3, h4⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readPayload
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.checkpoint, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.selection, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.test, h3, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.train, h4, ?_⟩
    rfl

def captureKeys : List String := ["diagnostic", "evaluationError", "payload", "returned", "segment", "started"]

theorem captureKeys_strict : KeysStrict captureKeys := by decide +kernel

def readCapture (v : V) : Option Capture := do
  let members ← closedObject captureKeys v
  let a0 ← memberRead members "diagnostic" (readObservation readRef)
  let a1 ← memberRead members "evaluationError" readBool
  let a2 ← memberRead members "payload" (readNullable readPayload)
  let a3 ← memberRead members "returned" readBool
  let a4 ← memberRead members "segment" (readNullable readN)
  let a5 ← memberRead members "started" readBool
  some ⟨a4, a5, a3, a1, a2, a0⟩

def CaptureFields (v : V) (r : Capture) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = captureKeys ∧
    canonical v = true ∧
    memberRead members "diagnostic" (readObservation readRef) = some r.diagnostic ∧
    memberRead members "evaluationError" readBool = some r.evaluationError ∧
    memberRead members "payload" (readNullable readPayload) = some r.payload ∧
    memberRead members "returned" readBool = some r.returned ∧
    memberRead members "segment" (readNullable readN) = some r.segment ∧
    memberRead members "started" readBool = some r.started

theorem readCapture_eq_some (v : V) (r : Capture) :
    readCapture v = some r ↔ CaptureFields v r := by
  constructor
  · intro accepted
    unfold readCapture at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a0, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a1, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a2, h3, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a3, h4, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a4, h5, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a5, h6, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst r
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨members, hv, hk, hc, h1, h2, h3, h4, h5, h6⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readCapture
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.diagnostic, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.evaluationError, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.payload, h3, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.returned, h4, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.segment, h5, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.started, h6, ?_⟩
    rfl

def entryKeyKeys : List String := ["checkpoint", "decay", "experiment", "rate", "seed"]

theorem entryKeyKeys_strict : KeysStrict entryKeyKeys := by decide +kernel

def readEntryKey (v : V) : Option EntryKey := do
  let members ← closedObject entryKeyKeys v
  let a0 ← memberRead members "checkpoint" readN
  let a1 ← memberRead members "decay" readN
  let a2 ← memberRead members "experiment" readID
  let a3 ← memberRead members "rate" readN
  let a4 ← memberRead members "seed" readID
  some ⟨a2, a4, a3, a1, a0⟩

def EntryKeyFields (v : V) (r : EntryKey) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = entryKeyKeys ∧
    canonical v = true ∧
    memberRead members "checkpoint" readN = some r.checkpoint ∧
    memberRead members "decay" readN = some r.decay ∧
    memberRead members "experiment" readID = some r.experiment ∧
    memberRead members "rate" readN = some r.rate ∧
    memberRead members "seed" readID = some r.seed

theorem readEntryKey_eq_some (v : V) (r : EntryKey) :
    readEntryKey v = some r ↔ EntryKeyFields v r := by
  constructor
  · intro accepted
    unfold readEntryKey at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a0, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a1, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a2, h3, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a3, h4, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a4, h5, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst r
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2, h3, h4, h5⟩
  · rintro ⟨members, hv, hk, hc, h1, h2, h3, h4, h5⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readEntryKey
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.checkpoint, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.decay, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.experiment, h3, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.rate, h4, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.seed, h5, ?_⟩
    rfl

def entryRecordKeys : List String := ["captures", "key"]

theorem entryRecordKeys_strict : KeysStrict entryRecordKeys := by decide +kernel

def readEntryRecord (v : V) : Option EntryRecord := do
  let members ← closedObject entryRecordKeys v
  let a0 ← memberRead members "captures" (readArray readCapture)
  let a1 ← memberRead members "key" readEntryKey
  some ⟨a1, a0⟩

def EntryRecordFields (v : V) (r : EntryRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = entryRecordKeys ∧
    canonical v = true ∧
    memberRead members "captures" (readArray readCapture) = some r.captures ∧
    memberRead members "key" readEntryKey = some r.key

theorem readEntryRecord_eq_some (v : V) (r : EntryRecord) :
    readEntryRecord v = some r ↔ EntryRecordFields v r := by
  constructor
  · intro accepted
    unfold readEntryRecord at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a0, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a1, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst r
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2⟩
  · rintro ⟨members, hv, hk, hc, h1, h2⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readEntryRecord
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.captures, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.key, h2, ?_⟩
    rfl

/-- The capture count and order are those of the original entry. -/
theorem readEntryRecord_captures (v : V) (r : EntryRecord)
    (accepted : readEntryRecord v = some r) :
    ∃ xs, field? v "captures" = some (.array xs) ∧
      List.Forall₂ (fun x c => readCapture x = some c) xs r.captures := by
  obtain ⟨members, hv, _, _, hc, _⟩ := (readEntryRecord_eq_some v r).mp accepted
  obtain ⟨child, hfield, hread⟩ := fieldsRead hv hc
  obtain ⟨xs, rfl, hxs⟩ := (readArray_eq_some _ _ _).mp hread
  exact ⟨xs, hfield, hxs⟩

/-- Payload presence is a decoded fact, not inferred from a success flag. -/
theorem readCapture_payload (v : V) (r : Capture) (p : Payload)
    (accepted : readCapture v = some r) (hp : r.payload = some p) :
    ∃ child, field? v "payload" = some child ∧ child ≠ .null ∧
      readPayload child = some p := by
  obtain ⟨members, hv, _, _, _, _, hr, _, _, _⟩ := (readCapture_eq_some v r).mp accepted
  obtain ⟨child, hfield, hread⟩ := fieldsRead hv hr
  rw [hp] at hread
  exact ⟨child, hfield, (readNullable_some _ _ _).mp hread⟩

/-- A decoded capture's test pass is the original payload child. -/
theorem readCapture_test (v : V) (r : Capture) (p : Payload)
    (accepted : readCapture v = some r) (hp : r.payload = some p) :
    ∃ child test, field? v "payload" = some child ∧
      field? child "test" = some test ∧ readPassRecord test = some p.test := by
  obtain ⟨child, hchild, _, hr⟩ := readCapture_payload v r p accepted hp
  obtain ⟨members, hv, _, _, _, _, ht, _⟩ := (readPayload_eq_some child p).mp hr
  obtain ⟨test, htest, hread⟩ := fieldsRead hv ht
  exact ⟨child, test, hchild, htest, hread⟩

end AdamW.EmpiricalV2.Decode

