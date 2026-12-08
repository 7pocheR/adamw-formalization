import AdamW.EmpiricalV2ObservationDecode
import AdamW.EmpiricalV2TensorDecode

/-!
# Structural readers of version-2 `Batch` and `Pass` records

Readers from the ordered structural syntax `EmpiricalV2.Decode.V` into the typed records
`EmpiricalV2.Batch` and `EmpiricalV2.Pass` of section 5 of the version-2 format, with the
subreaders of `LuaValue`, `Field`, field lists, `OptimizerObservation` and `NativeScore`.
Every wire member of these records has a field of the typed record; no member is dropped.

Successful domain.
* `Batch` and `Pass`: a canonical object (`EmpiricalWire.canonical`, recursively) whose keys
  are, in order, exactly `batchKeys` or `passKeys`, every member accepted by its member
  reader (`readBatchRecord_eq_some`, `readPassRecord_eq_some`).
* Member readers: `readN`, `readP`, `readID`, `readBool`, `readPassKind`; binary64 words by
  `readM`, which accepts every bit pattern (signed zeros, infinities, NaN payloads);
  observations by `readObservation`, which keeps all five alternatives with their sites and
  reasons (`readObservation_rep`); tensors by `readTensorRecord`; arrays by `readArray`,
  every position in order.
* `readTensorRecord` accepts inline hexadecimal storage only, materializes the bytes and
  requires `EmpiricalTensor.WellFormed`. A tensor with external storage is rejected
  (`readTensorRecord_external`); reference resolution is a separate component.
* `LuaValue`, `Field`, field lists, `OptimizerObservation` and `NativeScore` are read by
  exact re-encoding: the reader accepts exactly the canonical encoding of a record, with
  state names restricted to `stateNames` and field-list names strictly increasing.

Outside this component: contextual missingness applicability and capture sites by role
(section 6), Expected-dependent requirements (attachments, optimizer family, all-name field
coverage), external-reference resolution, chronology, capture status, the containing Payload,
Capture, Entry and document. A successful read is not whole-document conformance.
-/

namespace AdamW.EmpiricalV2.Decode

open EmpiricalWire EmpiricalTensor

/-! ## Declared keys -/

/-- Strictly increasing in Unicode scalar order, as canonical object keys must be. -/
def KeysStrict (keys : List String) : Prop :=
  keys.Pairwise (fun a b => scalarLess a.toList b.toList = true)

instance (keys : List String) : Decidable (KeysStrict keys) := by
  unfold KeysStrict
  infer_instance

def luaValueKeys : List String := ["kind", "value"]
def fieldKeys : List String := ["name", "observation"]
def optimizerKeys : List String := ["after", "before", "schedule"]
def nativeScoreKeys : List String := ["correct1", "correct5", "top1", "top5"]

/-- `Batch` keys in canonical order. -/
def batchKeys : List String :=
  ["cropOutput", "enqueue", "indices", "loss", "nativeScore", "optimizer",
   "rankInput", "ranks", "targets", "update"]

/-- `Pass` keys in canonical order. -/
def passKeys : List String :=
  ["batchSize", "batches", "consumption", "crops", "drawnPermutation",
   "effectivePermutation", "ended", "epoch", "id", "kind", "nativeLoss",
   "nativeTop1", "nativeTop5", "size", "updateStart"]

/-! The declared key lists are in canonical order, so no reader is vacuous for that reason. -/

theorem luaValueKeys_strict : KeysStrict luaValueKeys := by decide +kernel
theorem fieldKeys_strict : KeysStrict fieldKeys := by decide +kernel
theorem optimizerKeys_strict : KeysStrict optimizerKeys := by decide +kernel
theorem nativeScoreKeys_strict : KeysStrict nativeScoreKeys := by decide +kernel
theorem batchKeys_strict : KeysStrict batchKeys := by decide +kernel
theorem passKeys_strict : KeysStrict passKeys := by decide +kernel

theorem strictKeys_of_keys {members : List (String × V)}
    (h : KeysStrict (members.map Prod.fst)) : StrictKeys members := by
  unfold KeysStrict at h
  unfold StrictKeys
  rw [List.pairwise_map] at h
  exact h

theorem canonical_object_of {members : List (String × V)}
    (hk : KeysStrict (members.map Prod.fst)) (hc : ∀ p ∈ members, canonical p.2 = true) :
    canonical (.object members) = true :=
  (canonical_object_iff members).mpr ⟨strictKeys_of_keys hk, hc⟩

/-! ## Observations -/

/-- The original syntax of each observation alternative; an observed value is related to
its canonical child by `R`. -/
def ObservationRep {α : Type} (R : V → α → Prop) (v : V) : Observation α → Prop
  | .observed site a => ∃ child, v = observedV site child ∧ canonical child = true ∧ R child a
  | .observedNil site => v = nilV site
  | .unobserved r => v = reasonV "unobserved" (unobservedText r)
  | .unknown r => v = reasonV "unknown" (unknownText r)
  | .notApplicable r => v = reasonV "notApplicable" (inapplicableText r)

/-- A grammar condition on the observed value only; missingness alternatives carry none. -/
def ObservedGrammar {α : Type} (G : α → Prop) : Observation α → Prop
  | .observed _ a => G a
  | .observedNil _ => True
  | .unobserved _ => True
  | .unknown _ => True
  | .notApplicable _ => True

/-- Exact acceptance condition of the generic observation reader: every alternative,
site and reason is that of the original syntax. -/
theorem readObservation_rep {α : Type} (reader : V → Option α) (v : V) (o : Observation α) :
    readObservation reader v = some o ↔
      ObservationRep (fun c a => reader c = some a) v o := by
  cases o with
  | observed site a => exact readObservation_observed reader v site a
  | observedNil site => exact readObservation_nil reader v site
  | unobserved r => exact readObservation_unobserved reader v r
  | unknown r => exact readObservation_unknown reader v r
  | notApplicable r => exact readObservation_inapplicable reader v r

theorem canonical_writeObservation {α : Type} (encode : α → V)
    (hcanon : ∀ a, canonical (encode a) = true) (o : Observation α) :
    canonical (writeObservation encode o) = true := by
  cases o with
  | observed site a => exact (canonical_observedV site (encode a)).trans (hcanon a)
  | observedNil site => exact canonical_nilV site
  | unobserved _ => exact canonical_reasonV _ _
  | unknown _ => exact canonical_reasonV _ _
  | notApplicable _ => exact canonical_reasonV _ _

/-- For a reader that accepts exactly the encodings of a canonical writer, the observation
reader accepts exactly the encodings of observations. -/
theorem readObservation_exact {α : Type} (reader : V → Option α) (encode : α → V)
    (hread : ∀ v a, reader v = some a ↔ v = encode a)
    (hcanon : ∀ a, canonical (encode a) = true) (v : V) (o : Observation α) :
    readObservation reader v = some o ↔ v = writeObservation encode o := by
  rw [readObservation_rep]
  cases o with
  | observed site a =>
      constructor
      · rintro ⟨child, rfl, _, hr⟩
        obtain rfl := (hread child a).mp hr
        rfl
      · intro hv
        exact ⟨encode a, hv, hcanon a, (hread _ _).mpr rfl⟩
  | observedNil _ => exact Iff.rfl
  | unobserved _ => exact Iff.rfl
  | unknown _ => exact Iff.rfl
  | notApplicable _ => exact Iff.rfl

/-- As `readObservation_exact`, for a reader whose accepted encodings also satisfy a
grammar condition. -/
theorem readObservation_exactGrammar {α : Type} (reader : V → Option α) (encode : α → V)
    (G : α → Prop) (hread : ∀ v a, reader v = some a ↔ v = encode a ∧ G a)
    (hcanon : ∀ a, canonical (encode a) = true) (v : V) (o : Observation α) :
    readObservation reader v = some o ↔
      v = writeObservation encode o ∧ ObservedGrammar G o := by
  rw [readObservation_rep]
  cases o with
  | observed site a =>
      constructor
      · rintro ⟨child, rfl, _, hr⟩
        obtain ⟨rfl, hg⟩ := (hread child a).mp hr
        exact ⟨rfl, hg⟩
      · rintro ⟨hv, hg⟩
        exact ⟨encode a, hv, hcanon a, (hread _ _).mpr ⟨rfl, hg⟩⟩
  | observedNil _ => exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | unobserved _ => exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | unknown _ => exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | notApplicable _ => exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

theorem readM_writeM (w : Scalar) : readM (writeM w) = some w := (readM_eq_some _ _).mpr rfl

/-- Binary64 observations: all five alternatives and every bit pattern, exactly. -/
theorem readObservation_word (v : V) (o : Observation Scalar) :
    readObservation readM v = some o ↔ v = writeObservation writeM o :=
  readObservation_exact readM writeM readM_eq_some canonical_writeM v o

theorem readObservationValue_observedV (site : Site) (child : V) :
    readObservationValue (observedV site child) =
      if canonical child = true then some (.observed site child) else none := by
  by_cases hc : canonical child = true
  · rw [if_pos hc]
    exact (readObservationValue_eq_some _ _).mpr
      ⟨rfl, (canonical_observedV site child).trans hc⟩
  · rw [if_neg hc]
    cases h : readObservationValue (observedV site child) with
    | none => rfl
    | some raw =>
        obtain ⟨_, hcan⟩ := (readObservationValue_eq_some _ _).mp h
        rw [canonical_observedV] at hcan
        exact absurd hcan hc

/-- An observed child is decoded by the value reader; there is no fallback alternative. -/
theorem readObservation_observedV {α : Type} (reader : V → Option α) (site : Site)
    (child : V) :
    readObservation reader (observedV site child) =
      if canonical child = true then (reader child).map (Observation.observed site)
      else none := by
  unfold readObservation
  rw [readObservationValue_observedV]
  by_cases hc : canonical child = true
  · simp [hc, decodeObserved]
  · simp [hc]

theorem readObservation_observedV_none {α : Type} (reader : V → Option α) (site : Site)
    (child : V) (h : reader child = none) :
    readObservation reader (observedV site child) = none := by
  rw [readObservation_observedV, h]
  simp

/-! ## Lua values -/

def writeLuaValue : LuaValue → V
  | .boolean b => .object [("kind", .string "boolean"), ("value", .boolean b)]
  | .string s => .object [("kind", .string "string"), ("value", .string s)]
  | .number w => .object [("kind", .string "number"), ("value", writeM w)]

/-- Produces a candidate only; `readLuaValue` compares its complete encoding. -/
def luaValueCandidate (v : V) : Option LuaValue :=
  match field? v "kind" with
  | some (.string "boolean") => ((field? v "value").bind readBool).map LuaValue.boolean
  | some (.string "string") => ((field? v "value").bind readString).map LuaValue.string
  | some (.string "number") => ((field? v "value").bind readM).map LuaValue.number
  | _ => none

/-- Nil is an observation tag, never a `LuaValue` kind. -/
def readLuaValue (v : V) : Option LuaValue :=
  exactEncoding writeLuaValue v (luaValueCandidate v)

theorem luaValueCandidate_encoded (x : LuaValue) :
    luaValueCandidate (writeLuaValue x) = some x := by
  cases x <;> simp [luaValueCandidate, writeLuaValue, field?, members?, lookupMember,
    readBool, readString, boolean?, string?, readM_writeM]

theorem readLuaValue_eq_some (v : V) (x : LuaValue) :
    readLuaValue v = some x ↔ v = writeLuaValue x := by
  rw [readLuaValue, exactEncoding_eq_some]
  constructor
  · rintro ⟨_, he⟩
    exact he.symm
  · rintro rfl
    exact ⟨luaValueCandidate_encoded x, rfl⟩

theorem canonical_writeLuaValue (x : LuaValue) : canonical (writeLuaValue x) = true := by
  cases x with
  | boolean b =>
      simp only [writeLuaValue]
      refine canonical_object_of ?_ ?_
      · exact luaValueKeys_strict
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp [canonical]
  | string s =>
      simp only [writeLuaValue]
      refine canonical_object_of ?_ ?_
      · exact luaValueKeys_strict
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp [canonical]
  | number w =>
      simp only [writeLuaValue]
      refine canonical_object_of ?_ ?_
      · exact luaValueKeys_strict
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp [canonical]
        · exact canonical_writeM w

theorem readObservation_lua (v : V) (o : Observation LuaValue) :
    readObservation readLuaValue v = some o ↔ v = writeObservation writeLuaValue o :=
  readObservation_exact readLuaValue writeLuaValue readLuaValue_eq_some
    canonical_writeLuaValue v o

/-! ## Optimizer fields -/

/-- The closed `StateName` set, in canonical order. -/
def stateNames : List String :=
  ["EpochNext", "Multiplier", "T_cur", "Te", "adam_type", "evalCounter", "learningRate",
   "learningRateDecay", "sgd_type", "t", "weightDecay", "weightDecaycurrent"]

theorem stateNames_strict : KeysStrict stateNames := by decide +kernel

def readStateName (v : V) : Option String := keep (fun s => s ∈ stateNames) (readString v)

theorem readStateName_eq_some (v : V) (s : String) :
    readStateName v = some s ↔ v = .string s ∧ s ∈ stateNames := by
  rw [readStateName, keep_eq_some]
  cases v <;> simp [readString, string?]

def writeField (f : Field) : V :=
  .object [("name", .string f.name),
    ("observation", writeObservation writeLuaValue f.observation)]

def fieldCandidate (v : V) : Option Field := do
  let name ← (field? v "name").bind readStateName
  let observation ← (field? v "observation").bind (readObservation readLuaValue)
  some ⟨name, observation⟩

def readField (v : V) : Option Field := exactEncoding writeField v (fieldCandidate v)

theorem canonical_writeField (f : Field) : canonical (writeField f) = true := by
  rw [writeField]
  refine canonical_object_of ?_ ?_
  · exact fieldKeys_strict
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [canonical]
    · exact canonical_writeObservation writeLuaValue canonical_writeLuaValue f.observation

theorem fieldCandidate_encoded (f : Field) (hn : f.name ∈ stateNames) :
    fieldCandidate (writeField f) = some f := by
  have hname : readStateName (.string f.name) = some f.name :=
    (readStateName_eq_some _ _).mpr ⟨rfl, hn⟩
  have hobs : readObservation readLuaValue (writeObservation writeLuaValue f.observation) =
      some f.observation := (readObservation_lua _ _).mpr rfl
  simp [fieldCandidate, writeField, field?, members?, lookupMember, hname, hobs]

/-- A field is accepted exactly in its canonical encoding, with a declared state name. -/
theorem readField_eq_some (v : V) (f : Field) :
    readField v = some f ↔ v = writeField f ∧ f.name ∈ stateNames := by
  rw [readField, exactEncoding_eq_some]
  constructor
  · rintro ⟨hc, he⟩
    refine ⟨he.symm, ?_⟩
    obtain ⟨name, hname, rest⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨observation, _, hf⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨child, _, hs⟩ := Option.bind_eq_some_iff.mp hname
    have hf' : (⟨name, observation⟩ : Field) = f := Option.some.inj hf
    subst hf'
    exact ((readStateName_eq_some _ _).mp hs).2
  · rintro ⟨rfl, hn⟩
    exact ⟨fieldCandidate_encoded f hn, rfl⟩

/-- Name-sorted without duplicates: names strictly increase in Unicode scalar order. -/
def FieldNamesStrict (fields : List Field) : Prop :=
  fields.Pairwise (fun a b => scalarLess a.name.toList b.name.toList = true)

instance (fields : List Field) : Decidable (FieldNamesStrict fields) := by
  unfold FieldNamesStrict
  infer_instance

def FieldListGrammar (fields : List Field) : Prop :=
  (∀ f ∈ fields, f.name ∈ stateNames) ∧ FieldNamesStrict fields

instance (fields : List Field) : Decidable (FieldListGrammar fields) := by
  unfold FieldListGrammar
  infer_instance

def writeFieldList (fields : List Field) : V := .array (fields.map writeField)

/-- Every position must decode; nothing is removed, merged or reordered. -/
def readFieldList (v : V) : Option (List Field) :=
  keep FieldNamesStrict (readArray readField v)

theorem forall₂_encode_iff {α : Type} (encode : α → V) (G : α → Prop) (xs : List V)
    (ys : List α) :
    List.Forall₂ (fun x y => x = encode y ∧ G y) xs ys ↔
      xs = ys.map encode ∧ ∀ y ∈ ys, G y := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
      cases ys with
      | nil => simp
      | cons y ys =>
          rw [List.forall₂_cons, ih ys]
          simp only [List.map_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp]
          tauto

/-- A field list is accepted exactly in its canonical encoding, with declared, strictly
increasing names. -/
theorem readFieldList_eq_some (v : V) (fields : List Field) :
    readFieldList v = some fields ↔ v = writeFieldList fields ∧ FieldListGrammar fields := by
  rw [readFieldList, keep_eq_some, readArray_eq_some]
  constructor
  · rintro ⟨⟨xs, rfl, hxs⟩, hs⟩
    have h := (forall₂_encode_iff writeField (fun f => f.name ∈ stateNames) xs fields).mp
      (hxs.imp (fun x f hf => (readField_eq_some x f).mp hf))
    refine ⟨?_, h.2, hs⟩
    show Value.array xs = Value.array (fields.map writeField)
    rw [h.1]
  · rintro ⟨rfl, hg⟩
    refine ⟨⟨fields.map writeField, rfl, ?_⟩, hg.2⟩
    exact ((forall₂_encode_iff writeField (fun f => f.name ∈ stateNames)
      (fields.map writeField) fields).mpr ⟨rfl, hg.1⟩).imp
      (fun x f hf => (readField_eq_some x f).mpr hf)

theorem canonical_array_iff (elements : List V) :
    canonical (.array elements) = true ↔ ∀ v ∈ elements, canonical v = true := by
  simp [canonical, canonicalElements_iff]

theorem canonical_writeFieldList (fields : List Field) :
    canonical (writeFieldList fields) = true := by
  rw [writeFieldList, canonical_array_iff]
  intro x hx
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
  exact canonical_writeField f

def OptimizerGrammar (o : OptimizerObservation) : Prop :=
  FieldListGrammar o.before ∧ FieldListGrammar o.after ∧ FieldListGrammar o.schedule

instance (o : OptimizerObservation) : Decidable (OptimizerGrammar o) := by
  unfold OptimizerGrammar
  infer_instance

def writeOptimizerObservation (o : OptimizerObservation) : V :=
  .object [("after", writeFieldList o.after), ("before", writeFieldList o.before),
    ("schedule", writeFieldList o.schedule)]

def optimizerCandidate (v : V) : Option OptimizerObservation := do
  let after ← (field? v "after").bind readFieldList
  let before ← (field? v "before").bind readFieldList
  let schedule ← (field? v "schedule").bind readFieldList
  some ⟨before, after, schedule⟩

/-- Field-name coverage under `updates` and the optimizer-family applicability of
`differentOptimizer` depend on Expected and are not checked here. -/
def readOptimizerObservation (v : V) : Option OptimizerObservation :=
  exactEncoding writeOptimizerObservation v (optimizerCandidate v)

theorem canonical_writeOptimizerObservation (o : OptimizerObservation) :
    canonical (writeOptimizerObservation o) = true := by
  rw [writeOptimizerObservation]
  refine canonical_object_of ?_ ?_
  · exact optimizerKeys_strict
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact canonical_writeFieldList _

theorem optimizerCandidate_encoded (o : OptimizerObservation) (h : OptimizerGrammar o) :
    optimizerCandidate (writeOptimizerObservation o) = some o := by
  have ha : readFieldList (writeFieldList o.after) = some o.after :=
    (readFieldList_eq_some _ _).mpr ⟨rfl, h.2.1⟩
  have hb : readFieldList (writeFieldList o.before) = some o.before :=
    (readFieldList_eq_some _ _).mpr ⟨rfl, h.1⟩
  have hs : readFieldList (writeFieldList o.schedule) = some o.schedule :=
    (readFieldList_eq_some _ _).mpr ⟨rfl, h.2.2⟩
  simp [optimizerCandidate, writeOptimizerObservation, field?, members?, lookupMember,
    ha, hb, hs]

theorem readOptimizerObservation_eq_some (v : V) (o : OptimizerObservation) :
    readOptimizerObservation v = some o ↔
      v = writeOptimizerObservation o ∧ OptimizerGrammar o := by
  rw [readOptimizerObservation, exactEncoding_eq_some]
  constructor
  · rintro ⟨hc, he⟩
    refine ⟨he.symm, ?_⟩
    obtain ⟨after, hafter, rest⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨before, hbefore, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨schedule, hschedule, ho⟩ := Option.bind_eq_some_iff.mp rest
    have ho' : (⟨before, after, schedule⟩ : OptimizerObservation) = o := Option.some.inj ho
    subst ho'
    obtain ⟨_, _, ha⟩ := Option.bind_eq_some_iff.mp hafter
    obtain ⟨_, _, hb⟩ := Option.bind_eq_some_iff.mp hbefore
    obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hschedule
    exact ⟨((readFieldList_eq_some _ _).mp hb).2, ((readFieldList_eq_some _ _).mp ha).2,
      ((readFieldList_eq_some _ _).mp hs).2⟩
  · rintro ⟨rfl, hg⟩
    exact ⟨optimizerCandidate_encoded o hg, rfl⟩

theorem readObservation_optimizer (v : V) (o : Observation OptimizerObservation) :
    readObservation readOptimizerObservation v = some o ↔
      v = writeObservation writeOptimizerObservation o ∧ ObservedGrammar OptimizerGrammar o :=
  readObservation_exactGrammar readOptimizerObservation writeOptimizerObservation
    OptimizerGrammar readOptimizerObservation_eq_some canonical_writeOptimizerObservation v o

/-! ## Native scores -/

def writeNativeScore (s : NativeScore) : V :=
  .object [("correct1", writeM s.correct1), ("correct5", writeM s.correct5),
    ("top1", writeM s.top1), ("top5", writeM s.top5)]

def nativeScoreCandidate (v : V) : Option NativeScore := do
  let correct1 ← (field? v "correct1").bind readM
  let correct5 ← (field? v "correct5").bind readM
  let top1 ← (field? v "top1").bind readM
  let top5 ← (field? v "top5").bind readM
  some ⟨correct1, correct5, top1, top5⟩

def readNativeScore (v : V) : Option NativeScore :=
  exactEncoding writeNativeScore v (nativeScoreCandidate v)

theorem nativeScoreCandidate_encoded (s : NativeScore) :
    nativeScoreCandidate (writeNativeScore s) = some s := by
  simp [nativeScoreCandidate, writeNativeScore, field?, members?, lookupMember, readM_writeM]

theorem readNativeScore_eq_some (v : V) (s : NativeScore) :
    readNativeScore v = some s ↔ v = writeNativeScore s := by
  rw [readNativeScore, exactEncoding_eq_some]
  constructor
  · rintro ⟨_, he⟩
    exact he.symm
  · rintro rfl
    exact ⟨nativeScoreCandidate_encoded s, rfl⟩

theorem canonical_writeNativeScore (s : NativeScore) :
    canonical (writeNativeScore s) = true := by
  rw [writeNativeScore]
  refine canonical_object_of ?_ ?_
  · exact nativeScoreKeys_strict
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact canonical_writeM _

theorem readObservation_nativeScore (v : V) (o : Observation NativeScore) :
    readObservation readNativeScore v = some o ↔ v = writeObservation writeNativeScore o :=
  readObservation_exact readNativeScore writeNativeScore readNativeScore_eq_some
    canonical_writeNativeScore v o

/-! ## Tensors -/

/-- Inline storage only: the hexadecimal bytes are materialized and the layout must be
well formed. An external reference is rejected, not resolved. -/
def readTensorRecord (v : V) : Option Tensor := do
  let source ← readTensorSyntax v
  inlineTensor source

theorem readTensorRecord_eq_some (v : V) (t : Tensor) :
    readTensorRecord v = some t ↔
      ∃ source, TensorFields v source ∧ DescriptorSyntax source.descriptor ∧
        inlineTensor source = some t := by
  constructor
  · intro accepted
    obtain ⟨source, hs, ht⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨hf, hd⟩ := (readTensorSyntax_eq_some _ _).mp hs
    exact ⟨source, hf, hd, ht⟩
  · rintro ⟨source, hf, hd, ht⟩
    have hs := (readTensorSyntax_eq_some v source).mpr ⟨hf, hd⟩
    simp [readTensorRecord, hs, ht]

/-- Every descriptor member is the original one and the storage bytes are exactly those
of the original hexadecimal text. -/
theorem readTensorRecord_preserves (v : V) (t : Tensor) (accepted : readTensorRecord v = some t) :
    ∃ source text bytes, TensorFields v source ∧ t.descriptor = source.descriptor ∧
      WellFormed t ∧ source.storage = .inlineHex text ∧ text = writeHex bytes ∧
      t.storage = toTensorBytes bytes := by
  obtain ⟨source, hf, _, hi⟩ := (readTensorRecord_eq_some v t).mp accepted
  obtain ⟨hd, hw, text, bytes, hs, hx, hb, _⟩ := inlineTensor_preserves source t hi
  exact ⟨source, text, bytes, hf, hd, hw, hs, hx, hb⟩

/-- Unsupported, not reinterpreted: external storage is rejected. -/
theorem readTensorRecord_external (v : V) (d : Descriptor) (r : Ref)
    (h : readTensorSyntax v = some ⟨d, .external r⟩) : readTensorRecord v = none := by
  cases hr : readTensorRecord v with
  | none => rfl
  | some t =>
      obtain ⟨source, hs, ht⟩ := Option.bind_eq_some_iff.mp hr
      rw [h] at hs
      cases hs
      simp [external_not_inline] at ht

/-- Observed tensors: the decoded tensor is the materialized original child. -/
theorem tensorRep_observed {v : V} {site : Site} {t : Tensor}
    (h : ObservationRep (fun x u => readTensorRecord x = some u) v (.observed site t)) :
    ∃ child source text bytes, v = observedV site child ∧ TensorFields child source ∧
      t.descriptor = source.descriptor ∧ WellFormed t ∧
      source.storage = .inlineHex text ∧ text = writeHex bytes ∧
      t.storage = toTensorBytes bytes := by
  obtain ⟨child, hv, _, hr⟩ := h
  obtain ⟨source, text, bytes, hf, hd, hw, hs, hx, hb⟩ := readTensorRecord_preserves child t hr
  exact ⟨child, source, text, bytes, hv, hf, hd, hw, hs, hx, hb⟩

/-! ## Lists and members -/

/-- No silent removal: a single undecodable position rejects the whole list. -/
theorem readList_none_of_mem {α β : Type} (f : α → Option β) {xs : List α} {x : α}
    (hx : x ∈ xs) (hf : f x = none) : readList f xs = none := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp [readList, hf]
      · cases hy : f y <;> simp [readList, hy, ih hx']

theorem readFieldList_rejects_member (xs : List V) (x : V) (hx : x ∈ xs)
    (hf : readField x = none) : readFieldList (.array xs) = none := by
  have h : readArray readField (.array xs) = none := readList_none_of_mem readField hx hf
  simp [readFieldList, h, keep]

theorem fieldsRead {α : Type} {v : V} {members : List (String × V)} (hv : v = .object members)
    {key : String} {reader : V → Option α} {a : α}
    (h : memberRead members key reader = some a) :
    ∃ child, field? v key = some child ∧ reader child = some a := by
  subst hv
  exact (memberRead_eq_some _ _ _ _).mp h

theorem memberRep {α : Type} {v : V} {members : List (String × V)} (hv : v = .object members)
    {key : String} {reader : V → Option α} {o : Observation α}
    (h : memberRead members key (readObservation reader) = some o) :
    ∃ child, field? v key = some child ∧
      ObservationRep (fun c a => reader c = some a) child o := by
  obtain ⟨child, hc, hr⟩ := fieldsRead hv h
  exact ⟨child, hc, (readObservation_rep reader child o).mp hr⟩

theorem memberRead_none {α : Type} {v : V} {members : List (String × V)}
    (hv : v = .object members) {key : String} {child : V} (hc : field? v key = some child)
    {reader : V → Option α} (hr : reader child = none) :
    memberRead members key reader = none := by
  subst hv
  unfold memberRead
  change lookupMember members key = some child at hc
  rw [hc]
  exact hr

/-! ## Batch -/

def readBatchRecord (v : V) : Option Batch := do
  let members ← closedObject batchKeys v
  let cropOutput ← memberRead members "cropOutput" (readObservation readTensorRecord)
  let enqueue ← memberRead members "enqueue" readN
  let indices ← memberRead members "indices" (readObservation readTensorRecord)
  let loss ← memberRead members "loss" (readObservation readM)
  let nativeScore ← memberRead members "nativeScore" (readObservation readNativeScore)
  let optimizer ← memberRead members "optimizer" (readObservation readOptimizerObservation)
  let rankInput ← memberRead members "rankInput" (readObservation readTensorRecord)
  let ranks ← memberRead members "ranks" (readObservation readTensorRecord)
  let targets ← memberRead members "targets" (readObservation readTensorRecord)
  let update ← memberRead members "update" (readObservation readN)
  some ⟨enqueue, indices, targets, ranks, rankInput, cropOutput, loss, update,
    nativeScore, optimizer⟩

/-- Every `Batch` member, in canonical key order, read by its member reader. -/
def BatchFields (v : V) (b : Batch) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = batchKeys ∧
    canonical v = true ∧
    memberRead members "cropOutput" (readObservation readTensorRecord) = some b.cropOutput ∧
    memberRead members "enqueue" readN = some b.enqueue ∧
    memberRead members "indices" (readObservation readTensorRecord) = some b.indices ∧
    memberRead members "loss" (readObservation readM) = some b.loss ∧
    memberRead members "nativeScore" (readObservation readNativeScore) = some b.nativeScore ∧
    memberRead members "optimizer" (readObservation readOptimizerObservation) =
      some b.optimizer ∧
    memberRead members "rankInput" (readObservation readTensorRecord) = some b.rankInput ∧
    memberRead members "ranks" (readObservation readTensorRecord) = some b.ranks ∧
    memberRead members "targets" (readObservation readTensorRecord) = some b.targets ∧
    memberRead members "update" (readObservation readN) = some b.update

/-- Exact parser-success characterization of the `Batch` reader. -/
theorem readBatchRecord_eq_some (v : V) (b : Batch) :
    readBatchRecord v = some b ↔ BatchFields v b := by
  constructor
  · intro accepted
    obtain ⟨members, hm, cropOutput, h1, enqueue, h2, indices, h3, loss, h4,
      nativeScore, h5, optimizer, h6, rankInput, h7, ranks, h8, targets, h9,
      update, h10, eq⟩ :
        ∃ members, closedObject batchKeys v = some members ∧
        ∃ cropOutput, memberRead members "cropOutput" (readObservation readTensorRecord) =
          some cropOutput ∧
        ∃ enqueue, memberRead members "enqueue" readN = some enqueue ∧
        ∃ indices, memberRead members "indices" (readObservation readTensorRecord) =
          some indices ∧
        ∃ loss, memberRead members "loss" (readObservation readM) = some loss ∧
        ∃ nativeScore, memberRead members "nativeScore" (readObservation readNativeScore) =
          some nativeScore ∧
        ∃ optimizer, memberRead members "optimizer"
          (readObservation readOptimizerObservation) = some optimizer ∧
        ∃ rankInput, memberRead members "rankInput" (readObservation readTensorRecord) =
          some rankInput ∧
        ∃ ranks, memberRead members "ranks" (readObservation readTensorRecord) =
          some ranks ∧
        ∃ targets, memberRead members "targets" (readObservation readTensorRecord) =
          some targets ∧
        ∃ update, memberRead members "update" (readObservation readN) = some update ∧
          (⟨enqueue, indices, targets, ranks, rankInput, cropOutput, loss, update,
            nativeScore, optimizer⟩ : Batch) = b := by
      simpa only [readBatchRecord, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] using accepted
    subst b
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · rintro ⟨members, hv, hk, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    simp [readBatchRecord, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem readBatchRecord_keys (v : V) (b : Batch) (accepted : readBatchRecord v = some b) :
    ∃ members, v = .object members ∧ members.map Prod.fst = batchKeys ∧
      (members.map Prod.fst).Nodup := by
  obtain ⟨members, hv, hk, hc, _⟩ := (readBatchRecord_eq_some v b).mp accepted
  subst hv
  exact ⟨members, rfl, hk, canonical_object_nodup hc⟩

/-- Word and composite members are exactly the canonical encodings of their decoded
observations, all alternatives included; ordinals keep their decimal text. -/
theorem readBatchRecord_preserves (v : V) (b : Batch) (accepted : readBatchRecord v = some b) :
    (∃ s, field? v "enqueue" = some (.string s) ∧ NatText s ∧ decimalValue s = b.enqueue) ∧
    field? v "loss" = some (writeObservation writeM b.loss) ∧
    field? v "nativeScore" = some (writeObservation writeNativeScore b.nativeScore) ∧
    (field? v "optimizer" = some (writeObservation writeOptimizerObservation b.optimizer) ∧
      ObservedGrammar OptimizerGrammar b.optimizer) ∧
    (∃ child, field? v "update" = some child ∧
      ObservationRep (fun c n => readN c = some n) child b.update) := by
  obtain ⟨members, hv, _, _, _, h2, _, h4, h5, h6, _, _, _, h10⟩ :=
    (readBatchRecord_eq_some v b).mp accepted
  obtain ⟨c2, hc2, hr2⟩ := fieldsRead hv h2
  obtain ⟨c4, hc4, hr4⟩ := fieldsRead hv h4
  obtain ⟨c5, hc5, hr5⟩ := fieldsRead hv h5
  obtain ⟨c6, hc6, hr6⟩ := fieldsRead hv h6
  obtain ⟨s, hs, hn, hd⟩ := (readN_eq_some _ _).mp hr2
  obtain ⟨ho, hg⟩ := (readObservation_optimizer _ _).mp hr6
  refine ⟨⟨s, hc2.trans (congrArg some hs), hn, hd⟩,
    hc4.trans (congrArg some ((readObservation_word _ _).mp hr4)),
    hc5.trans (congrArg some ((readObservation_nativeScore _ _).mp hr5)),
    ⟨hc6.trans (congrArg some ho), hg⟩, memberRep hv h10⟩

/-- Tensor members: every alternative as in the original syntax; an observed tensor is the
materialized inline child (`tensorRep_observed`). -/
theorem readBatchRecord_tensors (v : V) (b : Batch) (accepted : readBatchRecord v = some b) :
    (∃ child, field? v "cropOutput" = some child ∧
      ObservationRep (fun x t => readTensorRecord x = some t) child b.cropOutput) ∧
    (∃ child, field? v "indices" = some child ∧
      ObservationRep (fun x t => readTensorRecord x = some t) child b.indices) ∧
    (∃ child, field? v "rankInput" = some child ∧
      ObservationRep (fun x t => readTensorRecord x = some t) child b.rankInput) ∧
    (∃ child, field? v "ranks" = some child ∧
      ObservationRep (fun x t => readTensorRecord x = some t) child b.ranks) ∧
    (∃ child, field? v "targets" = some child ∧
      ObservationRep (fun x t => readTensorRecord x = some t) child b.targets) := by
  obtain ⟨members, hv, _, _, h1, _, h3, _, _, _, h7, h8, h9, _⟩ :=
    (readBatchRecord_eq_some v b).mp accepted
  exact ⟨memberRep hv h1, memberRep hv h3, memberRep hv h7, memberRep hv h8, memberRep hv h9⟩

/-- The five tensor-valued `Batch` members. -/
def batchTensorKeys : List String := ["cropOutput", "indices", "rankInput", "ranks", "targets"]

theorem readBatchRecord_rejects_tensor (v : V) (key : String) (hkey : key ∈ batchTensorKeys)
    (child : V) (hc : field? v key = some child)
    (hr : readObservation readTensorRecord child = none) : readBatchRecord v = none := by
  cases hb : readBatchRecord v with
  | none => rfl
  | some b =>
      exfalso
      obtain ⟨members, hv, _, _, h1, _, h3, _, _, _, h7, h8, h9, _⟩ :=
        (readBatchRecord_eq_some v b).mp hb
      have hnone := memberRead_none (reader := readObservation readTensorRecord) hv hc hr
      simp only [batchTensorKeys, List.mem_cons, List.not_mem_nil, or_false] at hkey
      rcases hkey with rfl | rfl | rfl | rfl | rfl
      · rw [hnone] at h1
        cases h1
      · rw [hnone] at h3
        cases h3
      · rw [hnone] at h7
        cases h7
      · rw [hnone] at h8
        cases h8
      · rw [hnone] at h9
        cases h9

/-- An observed tensor member with external storage rejects the whole `Batch`. -/
theorem readBatchRecord_rejects_external (v : V) (key : String) (hkey : key ∈ batchTensorKeys)
    (site : Site) (child : V) (d : Descriptor) (r : Ref)
    (hm : field? v key = some (observedV site child))
    (hs : readTensorSyntax child = some ⟨d, .external r⟩) : readBatchRecord v = none :=
  readBatchRecord_rejects_tensor v key hkey (observedV site child) hm
    (readObservation_observedV_none readTensorRecord site child
      (readTensorRecord_external child d r hs))

/-! ## Pass -/

def passKindText : PassKind → String
  | .train => "train"
  | .test => "test"

def readPassKind : V → Option PassKind := readEnum [.train, .test] passKindText

theorem readPassKind_eq_some (v : V) (k : PassKind) :
    readPassKind v = some k ↔ v = .string (passKindText k) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases k <;> decide +kernel

/-- `Pass.kind` is retained as supplied; the payload location, not this field, determines
the pass role in a containing document. -/
def readPassRecord (v : V) : Option Pass := do
  let members ← closedObject passKeys v
  let batchSize ← memberRead members "batchSize" readP
  let batches ← memberRead members "batches" (readArray readBatchRecord)
  let consumption ← memberRead members "consumption" (readArray readN)
  let crops ← memberRead members "crops" readP
  let drawnPermutation ← memberRead members "drawnPermutation" (readObservation readTensorRecord)
  let effectivePermutation ←
    memberRead members "effectivePermutation" (readObservation readTensorRecord)
  let ended ← memberRead members "ended" readBool
  let epoch ← memberRead members "epoch" (readObservation readM)
  let passId ← memberRead members "id" readID
  let passKind ← memberRead members "kind" readPassKind
  let nativeLoss ← memberRead members "nativeLoss" (readObservation readM)
  let nativeTop1 ← memberRead members "nativeTop1" (readObservation readM)
  let nativeTop5 ← memberRead members "nativeTop5" (readObservation readM)
  let size ← memberRead members "size" readP
  let updateStart ← memberRead members "updateStart" (readObservation readN)
  some ⟨passId, passKind, size, batchSize, crops, epoch, updateStart, drawnPermutation,
    effectivePermutation, batches, consumption, ended, nativeLoss, nativeTop1, nativeTop5⟩

/-- Every `Pass` member, in canonical key order, read by its member reader. -/
def PassFields (v : V) (p : Pass) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = passKeys ∧
    canonical v = true ∧
    memberRead members "batchSize" readP = some p.batchSize ∧
    memberRead members "batches" (readArray readBatchRecord) = some p.batches ∧
    memberRead members "consumption" (readArray readN) = some p.consumption ∧
    memberRead members "crops" readP = some p.crops ∧
    memberRead members "drawnPermutation" (readObservation readTensorRecord) =
      some p.drawnPermutation ∧
    memberRead members "effectivePermutation" (readObservation readTensorRecord) =
      some p.effectivePermutation ∧
    memberRead members "ended" readBool = some p.ended ∧
    memberRead members "epoch" (readObservation readM) = some p.epoch ∧
    memberRead members "id" readID = some p.id ∧
    memberRead members "kind" readPassKind = some p.kind ∧
    memberRead members "nativeLoss" (readObservation readM) = some p.nativeLoss ∧
    memberRead members "nativeTop1" (readObservation readM) = some p.nativeTop1 ∧
    memberRead members "nativeTop5" (readObservation readM) = some p.nativeTop5 ∧
    memberRead members "size" readP = some p.size ∧
    memberRead members "updateStart" (readObservation readN) = some p.updateStart

/-- Exact parser-success characterization of the `Pass` reader. -/
theorem readPassRecord_eq_some (v : V) (p : Pass) :
    readPassRecord v = some p ↔ PassFields v p := by
  constructor
  · intro accepted
    unfold readPassRecord at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨batchSize, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨batches, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨consumption, h3, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨crops, h4, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨drawnPermutation, h5, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨effectivePermutation, h6, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨ended, h7, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨epoch, h8, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨passId, h9, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨passKind, h10, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨nativeLoss, h11, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨nativeTop1, h12, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨nativeTop5, h13, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨size, h14, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨updateStart, h15, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst p
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15⟩
  · rintro ⟨members, hv, hk, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readPassRecord
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.batchSize, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.batches, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.consumption, h3, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.crops, h4, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.drawnPermutation, h5, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.effectivePermutation, h6, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.ended, h7, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.epoch, h8, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.id, h9, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.kind, h10, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.nativeLoss, h11, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.nativeTop1, h12, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.nativeTop5, h13, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.size, h14, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨p.updateStart, h15, ?_⟩
    rfl

theorem readPassRecord_keys (v : V) (p : Pass) (accepted : readPassRecord v = some p) :
    ∃ members, v = .object members ∧ members.map Prod.fst = passKeys ∧
      (members.map Prod.fst).Nodup := by
  obtain ⟨members, hv, hk, hc, _⟩ := (readPassRecord_eq_some v p).mp accepted
  subst hv
  exact ⟨members, rfl, hk, canonical_object_nodup hc⟩

/-- Identifier, kind, end flag and scalar members: exact original syntax. -/
theorem readPassRecord_preserves (v : V) (p : Pass) (accepted : readPassRecord v = some p) :
    (field? v "id" = some (.string p.id) ∧ IDText p.id) ∧
    field? v "kind" = some (.string (passKindText p.kind)) ∧
    field? v "ended" = some (.boolean p.ended) ∧
    field? v "epoch" = some (writeObservation writeM p.epoch) ∧
    field? v "nativeLoss" = some (writeObservation writeM p.nativeLoss) ∧
    field? v "nativeTop1" = some (writeObservation writeM p.nativeTop1) ∧
    field? v "nativeTop5" = some (writeObservation writeM p.nativeTop5) ∧
    (∃ child, field? v "updateStart" = some child ∧
      ObservationRep (fun c n => readN c = some n) child p.updateStart) := by
  obtain ⟨members, hv, _, _, _, _, _, _, _, _, h7, h8, h9, h10, h11, h12, h13, _, h15⟩ :=
    (readPassRecord_eq_some v p).mp accepted
  obtain ⟨c7, hc7, hr7⟩ := fieldsRead hv h7
  obtain ⟨c8, hc8, hr8⟩ := fieldsRead hv h8
  obtain ⟨c9, hc9, hr9⟩ := fieldsRead hv h9
  obtain ⟨c10, hc10, hr10⟩ := fieldsRead hv h10
  obtain ⟨c11, hc11, hr11⟩ := fieldsRead hv h11
  obtain ⟨c12, hc12, hr12⟩ := fieldsRead hv h12
  obtain ⟨c13, hc13, hr13⟩ := fieldsRead hv h13
  obtain ⟨hid, hidText⟩ := (readID_eq_some _ _).mp hr9
  refine ⟨⟨hc9.trans (congrArg some hid), hidText⟩,
    hc10.trans (congrArg some ((readPassKind_eq_some _ _).mp hr10)),
    hc7.trans (congrArg some ((readBool_eq_some _ _).mp hr7)),
    hc8.trans (congrArg some ((readObservation_word _ _).mp hr8)),
    hc11.trans (congrArg some ((readObservation_word _ _).mp hr11)),
    hc12.trans (congrArg some ((readObservation_word _ _).mp hr12)),
    hc13.trans (congrArg some ((readObservation_word _ _).mp hr13)),
    memberRep hv h15⟩

/-- Positive counts keep their decimal text. -/
theorem readPassRecord_counts (v : V) (p : Pass) (accepted : readPassRecord v = some p) :
    ((∃ s, field? v "size" = some (.string s) ∧ NatText s ∧ decimalValue s = p.size) ∧
      0 < p.size) ∧
    ((∃ s, field? v "batchSize" = some (.string s) ∧ NatText s ∧
      decimalValue s = p.batchSize) ∧ 0 < p.batchSize) ∧
    ((∃ s, field? v "crops" = some (.string s) ∧ NatText s ∧ decimalValue s = p.crops) ∧
      0 < p.crops) := by
  obtain ⟨members, hv, _, _, h1, _, _, h4, _, _, _, _, _, _, _, _, _, h14, _⟩ :=
    (readPassRecord_eq_some v p).mp accepted
  obtain ⟨c1, hc1, hr1⟩ := fieldsRead hv h1
  obtain ⟨c4, hc4, hr4⟩ := fieldsRead hv h4
  obtain ⟨c14, hc14, hr14⟩ := fieldsRead hv h14
  obtain ⟨hn1, hp1⟩ := (readP_eq_some _ _).mp hr1
  obtain ⟨hn4, hp4⟩ := (readP_eq_some _ _).mp hr4
  obtain ⟨hn14, hp14⟩ := (readP_eq_some _ _).mp hr14
  obtain ⟨s1, hs1, ht1, hd1⟩ := (readN_eq_some _ _).mp hn1
  obtain ⟨s4, hs4, ht4, hd4⟩ := (readN_eq_some _ _).mp hn4
  obtain ⟨s14, hs14, ht14, hd14⟩ := (readN_eq_some _ _).mp hn14
  exact ⟨⟨⟨s14, hc14.trans (congrArg some hs14), ht14, hd14⟩, hp14⟩,
    ⟨⟨s1, hc1.trans (congrArg some hs1), ht1, hd1⟩, hp1⟩,
    ⟨⟨s4, hc4.trans (congrArg some hs4), ht4, hd4⟩, hp4⟩⟩

/-- Batches and consumption: every original array position decodes, in order, to the
record at the same position; in particular no position is dropped. -/
theorem readPassRecord_lists (v : V) (p : Pass) (accepted : readPassRecord v = some p) :
    (∃ xs, field? v "batches" = some (.array xs) ∧
      List.Forall₂ (fun x b => readBatchRecord x = some b) xs p.batches) ∧
    (∃ xs, field? v "consumption" = some (.array xs) ∧
      List.Forall₂ (fun x n => readN x = some n) xs p.consumption) := by
  obtain ⟨members, hv, _, _, _, h2, h3, _⟩ := (readPassRecord_eq_some v p).mp accepted
  obtain ⟨c2, hc2, hr2⟩ := fieldsRead hv h2
  obtain ⟨c3, hc3, hr3⟩ := fieldsRead hv h3
  obtain ⟨xs2, hx2, hf2⟩ := (readArray_eq_some _ _ _).mp hr2
  obtain ⟨xs3, hx3, hf3⟩ := (readArray_eq_some _ _ _).mp hr3
  exact ⟨⟨xs2, hc2.trans (congrArg some hx2), hf2⟩, ⟨xs3, hc3.trans (congrArg some hx3), hf3⟩⟩

theorem readPassRecord_batch_count (v : V) (p : Pass) (accepted : readPassRecord v = some p) :
    ∃ xs, field? v "batches" = some (.array xs) ∧ xs.length = p.batches.length := by
  obtain ⟨⟨xs, hx, hf⟩, _⟩ := readPassRecord_lists v p accepted
  exact ⟨xs, hx, hf.length_eq⟩

/-- Permutation members: every alternative as in the original syntax. -/
theorem readPassRecord_tensors (v : V) (p : Pass) (accepted : readPassRecord v = some p) :
    (∃ child, field? v "drawnPermutation" = some child ∧
      ObservationRep (fun x t => readTensorRecord x = some t) child p.drawnPermutation) ∧
    (∃ child, field? v "effectivePermutation" = some child ∧
      ObservationRep (fun x t => readTensorRecord x = some t) child
        p.effectivePermutation) := by
  obtain ⟨members, hv, _, _, _, _, _, _, h5, h6, _⟩ := (readPassRecord_eq_some v p).mp accepted
  exact ⟨memberRep hv h5, memberRep hv h6⟩

/-- No silent removal: one undecodable batch rejects the whole `Pass`. -/
theorem readPassRecord_rejects_batch (v : V) (xs : List V) (x : V)
    (hb : field? v "batches" = some (.array xs)) (hx : x ∈ xs)
    (hf : readBatchRecord x = none) : readPassRecord v = none := by
  cases hp : readPassRecord v with
  | none => rfl
  | some p =>
      exfalso
      obtain ⟨members, hv, _, _, _, h2, _⟩ := (readPassRecord_eq_some v p).mp hp
      have hnone := memberRead_none (reader := readArray readBatchRecord) hv hb
        (readList_none_of_mem readBatchRecord hx hf)
      rw [hnone] at h2
      cases h2

end AdamW.EmpiricalV2.Decode
