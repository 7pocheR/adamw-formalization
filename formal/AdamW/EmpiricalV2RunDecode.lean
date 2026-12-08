import AdamW.EmpiricalV2PassDecode

/-!
# Structural readers for version-2 run and segment records

Every member of Run, Segment, Start, CaptureRef, Restore, UpdateHistory,
HistoryPass, UpdateRecord and Supervisor is retained. Reader success requires
the exact canonical object keys and successful reading of every array member
in its supplied order. An unsupported member rejects its containing record;
it is never removed from a history.

These are structural readers, not whole-document acceptance. Site and
start/restore applicability, ordinal and update chronology, supervisor
contradictions, reference resolution, and association with entries and contexts
are separate checks. In particular, decoding neither selects a successful
retry nor establishes restoration fidelity or execution.
-/

namespace AdamW.EmpiricalV2

structure CaptureRef where
  capture : Nat
  checkpoint : Nat
  deriving DecidableEq, Repr

structure RestoreRecord where
  latest : Ref
  model : Ref
  optimizer : Ref
  deriving DecidableEq, Repr

structure HistoryPass where
  batchSize : Nat
  consumption : List Nat
  ended : Bool
  id : String
  size : Nat
  updateStart : Nat
  deriving DecidableEq, Repr

structure UpdateRecord where
  enqueue : Nat
  ordinal : Nat
  pass : String
  deriving DecidableEq, Repr

structure UpdateHistory where
  calls : List UpdateRecord
  passes : List HistoryPass
  deriving DecidableEq, Repr

structure SupervisorRecord where
  ended : Bool
  exitCode : Option Nat
  interrupted : Bool
  signal : Option Nat
  timedOut : Bool
  deriving DecidableEq, Repr

structure RunKey where
  decay : Nat
  experiment : String
  rate : Nat
  seed : String
  deriving DecidableEq, Repr

inductive SegmentStart where
  | fresh
  | restore (parent : Option CaptureRef)
  | unknown
  deriving DecidableEq, Repr

structure SegmentRecord where
  context : String
  firstUpdate : Observation Nat
  history : Observation UpdateHistory
  nextUpdate : Observation Nat
  ordinal : Nat
  restore : Observation RestoreRecord
  start : SegmentStart
  supervisor : Observation SupervisorRecord
  deriving DecidableEq, Repr

structure RunRecord where
  key : RunKey
  segments : List SegmentRecord
  deriving DecidableEq, Repr

end AdamW.EmpiricalV2

namespace AdamW.EmpiricalV2.Decode

open EmpiricalWire

/-- JSON null is retained as None; an invalid nonnull value is rejection. -/
def readNullable {α : Type} (reader : V → Option α) : V → Option (Option α)
  | .null => some none
  | v => (reader v).map some

theorem readNullable_none {α : Type} (reader : V → Option α) (v : V) :
    readNullable reader v = some none ↔ v = .null := by
  cases v <;> simp [readNullable, Option.map_eq_some_iff]

theorem readNullable_some {α : Type} (reader : V → Option α) (v : V) (a : α) :
    readNullable reader v = some (some a) ↔ v ≠ .null ∧ reader v = some a := by
  cases v <;> simp [readNullable, Option.map_eq_some_iff]

def captureRefKeys : List String := ["capture", "checkpoint"]

theorem captureRefKeys_strict : KeysStrict captureRefKeys := by decide +kernel

def readCaptureRef (v : V) : Option CaptureRef := do
  let members ← closedObject captureRefKeys v
  let a0 ← memberRead members "capture" readN
  let a1 ← memberRead members "checkpoint" readN
  some ⟨a0, a1⟩

/-- Every original field is consumed by its designated reader. -/
def CaptureRefFields (v : V) (r : CaptureRef) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = captureRefKeys ∧
    canonical v = true ∧
    memberRead members "capture" readN = some r.capture ∧
    memberRead members "checkpoint" readN = some r.checkpoint

theorem readCaptureRef_eq_some (v : V) (r : CaptureRef) :
    readCaptureRef v = some r ↔ CaptureRefFields v r := by
  constructor
  · intro accepted
    unfold readCaptureRef at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a0, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a1, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst r
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2⟩
  · rintro ⟨members, hv, hk, hc, h1, h2⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readCaptureRef
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.capture, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.checkpoint, h2, ?_⟩
    rfl

def restoreRecordKeys : List String := ["latest", "model", "optimizer"]

theorem restoreRecordKeys_strict : KeysStrict restoreRecordKeys := by decide +kernel

def readRestoreRecord (v : V) : Option RestoreRecord := do
  let members ← closedObject restoreRecordKeys v
  let a0 ← memberRead members "latest" readRef
  let a1 ← memberRead members "model" readRef
  let a2 ← memberRead members "optimizer" readRef
  some ⟨a0, a1, a2⟩

/-- Every original field is consumed by its designated reader. -/
def RestoreRecordFields (v : V) (r : RestoreRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = restoreRecordKeys ∧
    canonical v = true ∧
    memberRead members "latest" readRef = some r.latest ∧
    memberRead members "model" readRef = some r.model ∧
    memberRead members "optimizer" readRef = some r.optimizer

theorem readRestoreRecord_eq_some (v : V) (r : RestoreRecord) :
    readRestoreRecord v = some r ↔ RestoreRecordFields v r := by
  constructor
  · intro accepted
    unfold readRestoreRecord at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a0, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a1, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a2, h3, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst r
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2, h3⟩
  · rintro ⟨members, hv, hk, hc, h1, h2, h3⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readRestoreRecord
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.latest, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.model, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.optimizer, h3, ?_⟩
    rfl

def historyPassKeys : List String := ["batchSize", "consumption", "ended", "id", "size", "updateStart"]

theorem historyPassKeys_strict : KeysStrict historyPassKeys := by decide +kernel

def readHistoryPass (v : V) : Option HistoryPass := do
  let members ← closedObject historyPassKeys v
  let a0 ← memberRead members "batchSize" readP
  let a1 ← memberRead members "consumption" (readArray readN)
  let a2 ← memberRead members "ended" readBool
  let a3 ← memberRead members "id" readID
  let a4 ← memberRead members "size" readP
  let a5 ← memberRead members "updateStart" readN
  some ⟨a0, a1, a2, a3, a4, a5⟩

/-- Every original field is consumed by its designated reader. -/
def HistoryPassFields (v : V) (r : HistoryPass) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = historyPassKeys ∧
    canonical v = true ∧
    memberRead members "batchSize" readP = some r.batchSize ∧
    memberRead members "consumption" (readArray readN) = some r.consumption ∧
    memberRead members "ended" readBool = some r.ended ∧
    memberRead members "id" readID = some r.id ∧
    memberRead members "size" readP = some r.size ∧
    memberRead members "updateStart" readN = some r.updateStart

theorem readHistoryPass_eq_some (v : V) (r : HistoryPass) :
    readHistoryPass v = some r ↔ HistoryPassFields v r := by
  constructor
  · intro accepted
    unfold readHistoryPass at accepted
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
    unfold readHistoryPass
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.batchSize, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.consumption, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.ended, h3, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.id, h4, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.size, h5, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.updateStart, h6, ?_⟩
    rfl

def updateRecordKeys : List String := ["enqueue", "ordinal", "pass"]

theorem updateRecordKeys_strict : KeysStrict updateRecordKeys := by decide +kernel

def readUpdateRecord (v : V) : Option UpdateRecord := do
  let members ← closedObject updateRecordKeys v
  let a0 ← memberRead members "enqueue" readN
  let a1 ← memberRead members "ordinal" readN
  let a2 ← memberRead members "pass" readID
  some ⟨a0, a1, a2⟩

/-- Every original field is consumed by its designated reader. -/
def UpdateRecordFields (v : V) (r : UpdateRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = updateRecordKeys ∧
    canonical v = true ∧
    memberRead members "enqueue" readN = some r.enqueue ∧
    memberRead members "ordinal" readN = some r.ordinal ∧
    memberRead members "pass" readID = some r.pass

theorem readUpdateRecord_eq_some (v : V) (r : UpdateRecord) :
    readUpdateRecord v = some r ↔ UpdateRecordFields v r := by
  constructor
  · intro accepted
    unfold readUpdateRecord at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a0, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a1, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a2, h3, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst r
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2, h3⟩
  · rintro ⟨members, hv, hk, hc, h1, h2, h3⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readUpdateRecord
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.enqueue, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.ordinal, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.pass, h3, ?_⟩
    rfl

def updateHistoryKeys : List String := ["calls", "passes"]

theorem updateHistoryKeys_strict : KeysStrict updateHistoryKeys := by decide +kernel

def readUpdateHistory (v : V) : Option UpdateHistory := do
  let members ← closedObject updateHistoryKeys v
  let a0 ← memberRead members "calls" (readArray readUpdateRecord)
  let a1 ← memberRead members "passes" (readArray readHistoryPass)
  some ⟨a0, a1⟩

/-- Every original field is consumed by its designated reader. -/
def UpdateHistoryFields (v : V) (r : UpdateHistory) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = updateHistoryKeys ∧
    canonical v = true ∧
    memberRead members "calls" (readArray readUpdateRecord) = some r.calls ∧
    memberRead members "passes" (readArray readHistoryPass) = some r.passes

theorem readUpdateHistory_eq_some (v : V) (r : UpdateHistory) :
    readUpdateHistory v = some r ↔ UpdateHistoryFields v r := by
  constructor
  · intro accepted
    unfold readUpdateHistory at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a0, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a1, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst r
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2⟩
  · rintro ⟨members, hv, hk, hc, h1, h2⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readUpdateHistory
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.calls, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.passes, h2, ?_⟩
    rfl

def supervisorRecordKeys : List String := ["ended", "exitCode", "interrupted", "signal", "timedOut"]

theorem supervisorRecordKeys_strict : KeysStrict supervisorRecordKeys := by decide +kernel

def readSupervisorRecord (v : V) : Option SupervisorRecord := do
  let members ← closedObject supervisorRecordKeys v
  let a0 ← memberRead members "ended" readBool
  let a1 ← memberRead members "exitCode" (readNullable readN)
  let a2 ← memberRead members "interrupted" readBool
  let a3 ← memberRead members "signal" (readNullable readP)
  let a4 ← memberRead members "timedOut" readBool
  some ⟨a0, a1, a2, a3, a4⟩

/-- Every original field is consumed by its designated reader. -/
def SupervisorRecordFields (v : V) (r : SupervisorRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = supervisorRecordKeys ∧
    canonical v = true ∧
    memberRead members "ended" readBool = some r.ended ∧
    memberRead members "exitCode" (readNullable readN) = some r.exitCode ∧
    memberRead members "interrupted" readBool = some r.interrupted ∧
    memberRead members "signal" (readNullable readP) = some r.signal ∧
    memberRead members "timedOut" readBool = some r.timedOut

theorem readSupervisorRecord_eq_some (v : V) (r : SupervisorRecord) :
    readSupervisorRecord v = some r ↔ SupervisorRecordFields v r := by
  constructor
  · intro accepted
    unfold readSupervisorRecord at accepted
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
    unfold readSupervisorRecord
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.ended, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.exitCode, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.interrupted, h3, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.signal, h4, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.timedOut, h5, ?_⟩
    rfl

def runKeyKeys : List String := ["decay", "experiment", "rate", "seed"]

theorem runKeyKeys_strict : KeysStrict runKeyKeys := by decide +kernel

def readRunKey (v : V) : Option RunKey := do
  let members ← closedObject runKeyKeys v
  let a0 ← memberRead members "decay" readN
  let a1 ← memberRead members "experiment" readID
  let a2 ← memberRead members "rate" readN
  let a3 ← memberRead members "seed" readID
  some ⟨a0, a1, a2, a3⟩

/-- Every original field is consumed by its designated reader. -/
def RunKeyFields (v : V) (r : RunKey) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = runKeyKeys ∧
    canonical v = true ∧
    memberRead members "decay" readN = some r.decay ∧
    memberRead members "experiment" readID = some r.experiment ∧
    memberRead members "rate" readN = some r.rate ∧
    memberRead members "seed" readID = some r.seed

theorem readRunKey_eq_some (v : V) (r : RunKey) :
    readRunKey v = some r ↔ RunKeyFields v r := by
  constructor
  · intro accepted
    unfold readRunKey at accepted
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
    unfold readRunKey
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.decay, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.experiment, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.rate, h3, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.seed, h4, ?_⟩
    rfl

/-- Start's tag selects a closed object, not an open record. -/
def readSegmentStart (v : V) : Option SegmentStart := do
  let kind ← (field? v "kind").bind readString
  if kind = "fresh" then
    let _ ← closedObject ["kind"] v
    some .fresh
  else if kind = "unknown" then
    let _ ← closedObject ["kind"] v
    some .unknown
  else if kind = "restore" then
    let members ← closedObject ["kind", "parent"] v
    let parent ← memberRead members "parent" (readNullable readCaptureRef)
    some (.restore parent)
  else none

/-- No implicit restoration or freshness is inferred from another field. -/
theorem readSegmentStart_fresh (v : V) :
    readSegmentStart v = some .fresh ↔
      (field? v "kind").bind readString = some "fresh" ∧
      ∃ members, closedObject ["kind"] v = some members := by
  constructor
  · intro h
    unfold readSegmentStart at h
    obtain ⟨kind, hk, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases hf : kind = "fresh"
    · rw [if_pos hf] at h
      obtain ⟨members, hm, _⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨hf ▸ hk, members, hm⟩
    · rw [if_neg hf] at h
      by_cases hu : kind = "unknown"
      · rw [if_pos hu] at h
        obtain ⟨members, hm, he⟩ := Option.bind_eq_some_iff.mp h
        cases he
      · rw [if_neg hu] at h
        by_cases hr : kind = "restore"
        · rw [if_pos hr] at h
          obtain ⟨members, hm, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨parent, hp, he⟩ := Option.bind_eq_some_iff.mp h
          cases he
        · rw [if_neg hr] at h
          cases h
  · rintro ⟨hk, members, hm⟩
    simp [readSegmentStart, hk, hm]

def segmentRecordKeys : List String := ["context", "firstUpdate", "history", "nextUpdate", "ordinal", "restore", "start", "supervisor"]

theorem segmentRecordKeys_strict : KeysStrict segmentRecordKeys := by decide +kernel

def readSegmentRecord (v : V) : Option SegmentRecord := do
  let members ← closedObject segmentRecordKeys v
  let a0 ← memberRead members "context" readID
  let a1 ← memberRead members "firstUpdate" (readObservation readN)
  let a2 ← memberRead members "history" (readObservation readUpdateHistory)
  let a3 ← memberRead members "nextUpdate" (readObservation readN)
  let a4 ← memberRead members "ordinal" readN
  let a5 ← memberRead members "restore" (readObservation readRestoreRecord)
  let a6 ← memberRead members "start" readSegmentStart
  let a7 ← memberRead members "supervisor" (readObservation readSupervisorRecord)
  some ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩

/-- Every original field is consumed by its designated reader. -/
def SegmentRecordFields (v : V) (r : SegmentRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = segmentRecordKeys ∧
    canonical v = true ∧
    memberRead members "context" readID = some r.context ∧
    memberRead members "firstUpdate" (readObservation readN) = some r.firstUpdate ∧
    memberRead members "history" (readObservation readUpdateHistory) = some r.history ∧
    memberRead members "nextUpdate" (readObservation readN) = some r.nextUpdate ∧
    memberRead members "ordinal" readN = some r.ordinal ∧
    memberRead members "restore" (readObservation readRestoreRecord) = some r.restore ∧
    memberRead members "start" readSegmentStart = some r.start ∧
    memberRead members "supervisor" (readObservation readSupervisorRecord) = some r.supervisor

theorem readSegmentRecord_eq_some (v : V) (r : SegmentRecord) :
    readSegmentRecord v = some r ↔ SegmentRecordFields v r := by
  constructor
  · intro accepted
    unfold readSegmentRecord at accepted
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
    unfold readSegmentRecord
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.context, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.firstUpdate, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.history, h3, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.nextUpdate, h4, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.ordinal, h5, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.restore, h6, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.start, h7, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.supervisor, h8, ?_⟩
    rfl

def runRecordKeys : List String := ["key", "segments"]

theorem runRecordKeys_strict : KeysStrict runRecordKeys := by decide +kernel

def readRunRecord (v : V) : Option RunRecord := do
  let members ← closedObject runRecordKeys v
  let a0 ← memberRead members "key" readRunKey
  let a1 ← memberRead members "segments" (readArray readSegmentRecord)
  some ⟨a0, a1⟩

/-- Every original field is consumed by its designated reader. -/
def RunRecordFields (v : V) (r : RunRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = runRecordKeys ∧
    canonical v = true ∧
    memberRead members "key" readRunKey = some r.key ∧
    memberRead members "segments" (readArray readSegmentRecord) = some r.segments

theorem readRunRecord_eq_some (v : V) (r : RunRecord) :
    readRunRecord v = some r ↔ RunRecordFields v r := by
  constructor
  · intro accepted
    unfold readRunRecord at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a0, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨a1, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst r
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2⟩
  · rintro ⟨members, hv, hk, hc, h1, h2⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readRunRecord
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.key, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.segments, h2, ?_⟩
    rfl

/-- Segment positions refer to the original array, not a search by stored ordinal. -/
theorem readRunRecord_segments (v : V) (r : RunRecord)
    (accepted : readRunRecord v = some r) :
    ∃ xs, field? v "segments" = some (.array xs) ∧
      List.Forall₂ (fun x s => readSegmentRecord x = some s) xs r.segments := by
  obtain ⟨members, hv, _, _, _, hs⟩ := (readRunRecord_eq_some v r).mp accepted
  obtain ⟨child, hc, hr⟩ := fieldsRead hv hs
  obtain ⟨xs, rfl, hxs⟩ := (readArray_eq_some _ _ _).mp hr
  exact ⟨xs, hc, hxs⟩

/-- Calls and history passes, including unsuccessful ones, are retained in order. -/
theorem readUpdateHistory_lists (v : V) (r : UpdateHistory)
    (accepted : readUpdateHistory v = some r) :
    (∃ xs, field? v "calls" = some (.array xs) ∧
      List.Forall₂ (fun x c => readUpdateRecord x = some c) xs r.calls) ∧
    (∃ xs, field? v "passes" = some (.array xs) ∧
      List.Forall₂ (fun x p => readHistoryPass x = some p) xs r.passes) := by
  obtain ⟨members, hv, _, _, hc, hp⟩ := (readUpdateHistory_eq_some v r).mp accepted
  constructor
  · obtain ⟨child, hfield, hread⟩ := fieldsRead hv hc
    obtain ⟨xs, rfl, hxs⟩ := (readArray_eq_some _ _ _).mp hread
    exact ⟨xs, hfield, hxs⟩
  · obtain ⟨child, hfield, hread⟩ := fieldsRead hv hp
    obtain ⟨xs, rfl, hxs⟩ := (readArray_eq_some _ _ _).mp hread
    exact ⟨xs, hfield, hxs⟩

/-- Known wrong sites remain represented; no wrapper count is invented. -/
theorem readSegmentRecord_counts (v : V) (r : SegmentRecord)
    (accepted : readSegmentRecord v = some r) :
    (∃ child, field? v "firstUpdate" = some child ∧
      ObservationRep (fun x n => readN x = some n) child r.firstUpdate) ∧
    (∃ child, field? v "nextUpdate" = some child ∧
      ObservationRep (fun x n => readN x = some n) child r.nextUpdate) := by
  obtain ⟨members, hv, _, _, _, hf, _, hn, _, _, _, _⟩ :=
    (readSegmentRecord_eq_some v r).mp accepted
  exact ⟨memberRep hv hf, memberRep hv hn⟩

/-- Start/restore tag applicability is independent of the structural read. -/
def restoreTagsApplicable (s : SegmentRecord) : Bool :=
  match s.start, s.restore with
  | .fresh, .notApplicable .freshSegment => true
  | .restore _, .observed _ _ => true
  | .restore _, .unknown _ | .unknown, .unknown _ => true
  | .restore _, .unobserved .captureInterrupted
  | .restore _, .unobserved .captureError
  | .restore _, .unobserved .notReached
  | .unknown, .unobserved .captureInterrupted
  | .unknown, .unobserved .captureError
  | .unknown, .unobserved .notReached => true
  | _, _ => false

end AdamW.EmpiricalV2.Decode

