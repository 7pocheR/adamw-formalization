import AdamW.EmpiricalV2ValueDecode

/-! Retained storage syntax and inline materialization. External references are
represented, not resolved. Layout checking is not role or capture acceptance. -/

namespace AdamW.EmpiricalV2.Decode

open EmpiricalWire EmpiricalTensor

def dtypeText : DType → String
  | .int32 => "int32"
  | .int64 => "int64"
  | .binary32 => "binary32"
  | .binary64 => "binary64"

def readDType : V → Option DType :=
  readEnum [.int32, .int64, .binary32, .binary64] dtypeText

theorem readDType_eq_some (v : V) (d : DType) :
    readDType v = some d ↔ v = .string (dtypeText d) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases d <;> decide +kernel

inductive StorageSyntax where
  | inlineHex (text : String)
  | external (ref : Ref)
  deriving DecidableEq, Repr

def readStorage (v : V) : Option StorageSyntax :=
  match field? v "kind" with
  | some (.string "hex") => do
      let members ← closedObject ["hex", "kind"] v
      let text ← (lookupMember members "hex").bind readString
      keep (fun _ => (readHex text).isSome = true) (some (.inlineHex text))
  | some (.string "external") => do
      let members ← closedObject ["kind", "ref"] v
      let ref ← (lookupMember members "ref").bind readRef
      some (.external ref)
  | _ => none

/-- Explicit structural alternatives, not a successful-parser assumption. -/
def StorageRep (v : V) : StorageSyntax → Prop
  | .inlineHex text =>
      ∃ members, v = .object members ∧ members.map Prod.fst = ["hex", "kind"] ∧
        canonical v = true ∧ field? v "kind" = some (.string "hex") ∧
        lookupMember members "hex" = some (.string text) ∧ (readHex text).isSome = true
  | .external ref =>
      ∃ members child, v = .object members ∧ members.map Prod.fst = ["kind", "ref"] ∧
        canonical v = true ∧ field? v "kind" = some (.string "external") ∧
        lookupMember members "ref" = some child ∧ readRef child = some ref

theorem readStorage_eq_some (v : V) (s : StorageSyntax) :
    readStorage v = some s ↔ StorageRep v s := by
  unfold readStorage
  split <;> cases s <;>
    simp_all [StorageRep, Option.bind_eq_some_iff, closedObject_eq_some,
      keep_eq_some, readString_eq_some, and_assoc, and_comm, and_left_comm]
  intro _
  constructor
  · rintro ⟨members, hv, ⟨child, hc, hr⟩, hk⟩
    exact ⟨members, child, hc, hr, hv, hk⟩
  · rintro ⟨members, child, hc, hr, hv, hk⟩
    exact ⟨members, hv, ⟨child, hc, hr⟩, hk⟩

structure TensorSyntax where
  descriptor : Descriptor
  storage : StorageSyntax
  deriving DecidableEq, Repr

def DescriptorSyntax (d : Descriptor) : Prop :=
  0 < d.shape.length ∧ d.strides.length = d.shape.length ∧ 0 < d.storageOffset
instance (d : Descriptor) : Decidable (DescriptorSyntax d) := by
  unfold DescriptorSyntax
  infer_instance

def tensorKeys : List String :=
  ["dtype", "shape", "storage", "storageElements", "storageOffset", "strides"]

def memberRead {α : Type} (members : List (String × V)) (key : String)
    (reader : V → Option α) : Option α := (lookupMember members key).bind reader

theorem memberRead_eq_some {α : Type} (members : List (String × V)) (key : String)
    (reader : V → Option α) (a : α) :
    memberRead members key reader = some a ↔
      ∃ child, lookupMember members key = some child ∧ reader child = some a :=
  Option.bind_eq_some_iff

theorem memberRead_preserves {α : Type} (members : List (String × V)) (key : String)
    (reader : V → Option α) (a : α) (accepted : memberRead members key reader = some a) :
    ∃ child, (key, child) ∈ members ∧ reader child = some a := by
  obtain ⟨child, hc, hr⟩ := (memberRead_eq_some _ _ _ _).mp accepted
  exact ⟨child, lookupMember_preserves hc, hr⟩

def readTensorFields (v : V) : Option TensorSyntax := do
  let members ← closedObject tensorKeys v
  let dtype ← memberRead members "dtype" readDType
  let shape ← memberRead members "shape" (readArray readN)
  let storage ← memberRead members "storage" readStorage
  let storageElements ← memberRead members "storageElements" readN
  let storageOffset ← memberRead members "storageOffset" readP
  let strides ← memberRead members "strides" (readArray readN)
  some ⟨⟨dtype, shape, strides, storageOffset, storageElements⟩, storage⟩

def TensorFields (v : V) (t : TensorSyntax) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = tensorKeys ∧
    canonical v = true ∧
    memberRead members "dtype" readDType = some t.descriptor.dtype ∧
    memberRead members "shape" (readArray readN) = some t.descriptor.shape ∧
    memberRead members "storage" readStorage = some t.storage ∧
    memberRead members "storageElements" readN = some t.descriptor.storageElements ∧
    memberRead members "storageOffset" readP = some t.descriptor.storageOffset ∧
    memberRead members "strides" (readArray readN) = some t.descriptor.strides

theorem readTensorFields_eq_some (v : V) (t : TensorSyntax) :
    readTensorFields v = some t ↔ TensorFields v t := by
  constructor
  · intro accepted
    obtain ⟨members, hm, dtype, hd, shape, hs, storage, hb,
      elements, he, offset, ho, strides, ht, eq⟩ :
        ∃ members, closedObject tensorKeys v = some members ∧
        ∃ dtype, memberRead members "dtype" readDType = some dtype ∧
        ∃ shape, memberRead members "shape" (readArray readN) = some shape ∧
        ∃ storage, memberRead members "storage" readStorage = some storage ∧
        ∃ elements, memberRead members "storageElements" readN = some elements ∧
        ∃ offset, memberRead members "storageOffset" readP = some offset ∧
        ∃ strides, memberRead members "strides" (readArray readN) = some strides ∧
          (⟨⟨dtype, shape, strides, offset, elements⟩, storage⟩ : TensorSyntax) = t := by
      simpa only [readTensorFields, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq] using accepted
    subst t
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, hd, hs, hb, he, ho, ht⟩
  · rintro ⟨members, hv, hk, hc, hd, hs, hb, he, ho, ht⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    simp [readTensorFields, hm, hd, hs, hb, he, ho, ht]

def readTensorSyntax (v : V) : Option TensorSyntax :=
  keep (fun t => DescriptorSyntax t.descriptor) (readTensorFields v)

theorem readTensorSyntax_eq_some (v : V) (t : TensorSyntax) :
    readTensorSyntax v = some t ↔ TensorFields v t ∧ DescriptorSyntax t.descriptor := by
  rw [readTensorSyntax, keep_eq_some, readTensorFields_eq_some]

theorem readTensorSyntax_keys (v : V) (t : TensorSyntax)
    (accepted : readTensorSyntax v = some t) :
    ∃ members, v = .object members ∧ members.map Prod.fst = tensorKeys ∧
      (members.map Prod.fst).Nodup := by
  obtain ⟨⟨members, hv, hk, hc, _⟩, _⟩ := (readTensorSyntax_eq_some _ _).mp accepted
  subst v
  exact ⟨members, rfl, hk, canonical_object_nodup hc⟩

/-- Inline-only component, not a general external-reference validator. -/
def inlineTensor (s : TensorSyntax) : Option Tensor :=
  match s.storage with
  | .external _ => none
  | .inlineHex text => do
      let bytes ← readHex text
      keep WellFormed (some ⟨s.descriptor, toTensorBytes bytes⟩)

theorem inlineTensor_eq_some (s : TensorSyntax) (t : Tensor) :
    inlineTensor s = some t ↔ ∃ text bytes,
      s.storage = .inlineHex text ∧ readHex text = some bytes ∧
      t = ⟨s.descriptor, toTensorBytes bytes⟩ ∧ WellFormed t := by
  cases hs : s.storage with
  | external ref => simp [inlineTensor, hs]
  | inlineHex text =>
      simp only [inlineTensor, hs, Option.bind_eq_bind, Option.bind_eq_some_iff,
        keep_eq_some, Option.some.injEq, StorageSyntax.inlineHex.injEq]
      constructor
      · rintro ⟨bytes, hb, he, hw⟩
        exact ⟨text, bytes, rfl, hb, he.symm, hw⟩
      · rintro ⟨text', bytes, he, hb, ht, hw⟩
        subst text'
        exact ⟨bytes, hb, ht.symm, hw⟩

theorem inlineTensor_preserves (s : TensorSyntax) (t : Tensor)
    (accepted : inlineTensor s = some t) :
    t.descriptor = s.descriptor ∧ WellFormed t ∧
    ∃ text bytes, s.storage = .inlineHex text ∧ text = writeHex bytes ∧
      t.storage = toTensorBytes bytes ∧
      fromTensorBytes t.storage = bytes ∧
      ∀ i : Nat, (t.storage[i]?).map Fin.val = (bytes[i]?).map UInt8.toNat := by
  obtain ⟨text, bytes, hs, hb, rfl, hw⟩ := (inlineTensor_eq_some _ _).mp accepted
  exact ⟨rfl, hw, text, bytes, hs, (readHex_eq_some _ _).mp hb, rfl,
    from_to_bytes bytes, toTensorBytes_index bytes⟩

theorem inlineTensor_read_original (s : TensorSyntax) (t : Tensor)
    (accepted : inlineTensor s = some t) (index : List Nat)
    (word : Element t.descriptor.dtype) (read : readElement t index = .ok word)
    (byte : Nat) (within : byte < t.descriptor.dtype.width) :
    ∃ text bytes, s.storage = .inlineHex text ∧ readHex text = some bytes ∧
      ((encodeLittleEndian t.descriptor.dtype.width word.toNat)[byte]?).map Fin.val =
        (bytes[t.descriptor.dtype.width * address t.descriptor index + byte]?).map UInt8.toNat := by
  obtain ⟨text, bytes, hs, hb, he, _⟩ := (inlineTensor_eq_some _ _).mp accepted
  refine ⟨text, bytes, hs, hb, ?_⟩
  rw [readElement_original_byte read byte within]
  have ht : t.storage = toTensorBytes bytes := congrArg Tensor.storage he
  rw [ht]
  exact toTensorBytes_index _ _

theorem external_not_inline (d : Descriptor) (r : Ref) :
    inlineTensor ⟨d, .external r⟩ = none := rfl

structure InlineTensor where
  source : TensorSyntax
  raw : Tensor
  deriving DecidableEq, Repr

def readInlineTensor (v : V) : Option InlineTensor := do
  let source ← readTensorSyntax v
  let raw ← inlineTensor source
  some ⟨source, raw⟩

theorem readInlineTensor_eq_some (v : V) (result : InlineTensor) :
    readInlineTensor v = some result ↔
      TensorFields v result.source ∧ DescriptorSyntax result.source.descriptor ∧
      inlineTensor result.source = some result.raw := by
  cases result
  simp [readInlineTensor, Option.bind_eq_some_iff, readTensorSyntax_eq_some, and_assoc]

theorem readInlineTensor_preserves (v : V) (result : InlineTensor)
    (accepted : readInlineTensor v = some result) :
    TensorFields v result.source ∧ result.raw.descriptor = result.source.descriptor ∧
      WellFormed result.raw ∧ ∃ text bytes,
        result.source.storage = .inlineHex text ∧ text = writeHex bytes ∧
        result.raw.storage = toTensorBytes bytes := by
  obtain ⟨fields, _, hi⟩ := (readInlineTensor_eq_some _ _).mp accepted
  obtain ⟨hd, hw, text, bytes, hs, hx, hb, _⟩ := inlineTensor_preserves _ _ hi
  exact ⟨fields, hd, hw, text, bytes, hs, hx, hb⟩

theorem inlineTensor_validates (s : TensorSyntax) (t : Tensor)
    (accepted : inlineTensor s = some t) :
    ∃ checked, validate t = .ok checked ∧ checked.raw = t := by
  have hw := (inlineTensor_preserves _ _ accepted).2.1
  exact ⟨⟨t, hw⟩, validate_complete t hw, rfl⟩

end AdamW.EmpiricalV2.Decode
