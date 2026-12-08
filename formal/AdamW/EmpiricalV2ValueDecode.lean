import AdamW.EmpiricalWire
import AdamW.EmpiricalV2Records
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Induction

/-! Component decoding of the ordered structural AST. No document schema,
reference resolution, hash computation or execution assertion is supplied here. -/

namespace AdamW.EmpiricalV2.Decode

open EmpiricalWire
abbrev V := EmpiricalWire.Value

def keep {α : Type} (P : α → Prop) [DecidablePred P] : Option α → Option α
  | none => none
  | some a => if P a then some a else none

theorem keep_eq_some {α : Type} (P : α → Prop) [DecidablePred P]
    (input : Option α) (a : α) :
    keep P input = some a ↔ input = some a ∧ P a := by
  cases input with
  | none => simp [keep]
  | some b =>
      by_cases h : P b <;> simp_all [keep]
      all_goals rintro rfl <;> assumption

def closedObject (keys : List String) : V → Option (List (String × V))
  | .object members =>
      if members.map Prod.fst = keys ∧ canonical (.object members) = true then
        some members
      else none
  | _ => none

theorem closedObject_eq_some (keys : List String) (v : V) (members : List (String × V)) :
    closedObject keys v = some members ↔
      v = .object members ∧ members.map Prod.fst = keys ∧ canonical v = true := by
  cases v <;> simp only [closedObject]
  · split_ifs <;> simp_all
    all_goals rintro rfl <;> simp_all
  all_goals simp

theorem closedObject_keys (keys : List String) (v : V) (members : List (String × V))
    (h : closedObject keys v = some members) :
    members.map Prod.fst = keys ∧ (members.map Prod.fst).Nodup := by
  obtain ⟨rfl, hk, hc⟩ := (closedObject_eq_some _ _ _).mp h
  exact ⟨hk, canonical_object_nodup hc⟩

/-- All positions must decode; none is removed or reordered. -/
def readList {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do
      let y ← f x
      let ys ← readList f xs
      some (y :: ys)

theorem readList_eq_some {α β : Type} (f : α → Option β) (xs : List α) (ys : List β) :
    readList f xs = some ys ↔ List.Forall₂ (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [readList]
  | cons x xs ih =>
      cases ys with
      | nil => cases hf : f x <;> simp [readList, hf, Option.bind_eq_some_iff]
      | cons y ys =>
          cases hf : f x <;>
            simp [readList, hf, Option.bind_eq_some_iff, ih, and_comm, and_left_comm, and_assoc]

def readArray {α : Type} (f : V → Option α) : V → Option (List α)
  | .array xs => readList f xs
  | _ => none

theorem readArray_eq_some {α : Type} (f : V → Option α) (v : V) (ys : List α) :
    readArray f v = some ys ↔
      ∃ xs, v = .array xs ∧ List.Forall₂ (fun x y => f x = some y) xs ys := by
  cases v <;> simp [readArray, readList_eq_some]

theorem readArray_positions {α : Type} (f : V → Option α) (xs : List V) (ys : List α)
    (h : readArray f (.array xs) = some ys) :
    xs.length = ys.length ∧ ∀ i hx hy, f (xs.get ⟨i, hx⟩) = some (ys.get ⟨i, hy⟩) :=
  List.forall₂_iff_get.mp ((readList_eq_some _ _ _).mp h)

def readString := EmpiricalWire.string?
def readBool := EmpiricalWire.boolean?

@[simp] theorem readString_eq_some (v : V) (s : String) :
    readString v = some s ↔ v = .string s := by
  cases v <;> simp [readString, string?]

@[simp] theorem readBool_eq_some (v : V) (b : Bool) :
    readBool v = some b ↔ v = .boolean b := by
  cases v <;> simp [readBool, boolean?]

def readEnum {α : Type} (values : List α) (name : α → String) : V → Option α
  | .string text => values.find? (fun a => name a == text)
  | _ => none

theorem readEnum_preserves {α : Type} (values : List α) (name : α → String)
    (v : V) (a : α) (accepted : readEnum values name v = some a) :
    v = .string (name a) := by
  cases v with
  | string text =>
      have h := List.find?_some accepted
      have he : name a = text := by simpa only [beq_iff_eq] using h
      rw [he]
  | object _ => cases accepted
  | array _ => cases accepted
  | boolean _ => cases accepted
  | null => cases accepted

def DecimalDigit (c : Char) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57
instance (c : Char) : Decidable (DecimalDigit c) := by unfold DecimalDigit; infer_instance

/-- Exact ASCII grammar 0|[1-9][0-9]*, without a host integer bound. -/
def NatText (s : String) : Prop :=
  match s.toList with
  | [] => False
  | c :: cs => (c = '0' ∧ cs = []) ∨
      (49 ≤ c.toNat ∧ c.toNat ≤ 57 ∧ ∀ d ∈ cs, DecimalDigit d)
instance (s : String) : Decidable (NatText s) := by
  unfold NatText
  cases s.toList <;> infer_instance

def decimalValue (s : String) : Nat :=
  s.toList.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

def readN : V → Option Nat
  | .string s => if NatText s then some (decimalValue s) else none
  | _ => none

theorem readN_eq_some (v : V) (n : Nat) :
    readN v = some n ↔ ∃ s, v = .string s ∧ NatText s ∧ decimalValue s = n := by
  cases v <;> simp only [readN]
  · simp
  · simp
  · split_ifs <;> simp_all
  · simp
  · simp

def readP (v : V) : Option Nat := keep (fun n => 0 < n) (readN v)

theorem readP_eq_some (v : V) (n : Nat) :
    readP v = some n ↔ readN v = some n ∧ 0 < n := keep_eq_some _ _ _

def ASCIILetter (c : Char) : Prop :=
  (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122)
instance (c : Char) : Decidable (ASCIILetter c) := by unfold ASCIILetter; infer_instance

def IDText (s : String) : Prop :=
  match s.toList with
  | [] => False
  | c :: cs => ASCIILetter c ∧ cs.length ≤ 63 ∧
      ∀ d ∈ cs, ASCIILetter d ∨ DecimalDigit d ∨ d = '.' ∨ d = '_' ∨ d = '-'
instance (s : String) : Decidable (IDText s) := by
  unfold IDText
  cases s.toList <;> infer_instance

def readID (v : V) : Option String := keep IDText (readString v)

theorem readID_eq_some (v : V) (s : String) :
    readID v = some s ↔ v = .string s ∧ IDText s := by
  rw [readID, keep_eq_some]
  cases v <;> simp [readString, string?]

def nibbleChar (n : Fin 16) : Char := EmpiricalWire.hexDigit n.val

def readNibble (c : Char) : Option (Fin 16) :=
  (List.finRange 16).find? (fun n => nibbleChar n == c)

theorem readNibble_write (n : Fin 16) : readNibble (nibbleChar n) = some n := by
  revert n
  decide +kernel

theorem readNibble_eq_some (c : Char) (n : Fin 16) :
    readNibble c = some n ↔ c = nibbleChar n := by
  constructor
  · intro h
    have he := List.find?_some h
    have hn : nibbleChar n = c := by simpa only [beq_iff_eq] using he
    exact hn.symm
  · rintro rfl
    exact readNibble_write n

def HexText (width : Nat) (s : String) : Prop :=
  s.toList.length = width ∧ ∀ c ∈ s.toList, (readNibble c).isSome = true
instance (width : Nat) (s : String) : Decidable (HexText width s) := by
  unfold HexText
  infer_instance

def readH (v : V) : Option String := keep (HexText 64) (readString v)

theorem readH_eq_some (v : V) (s : String) :
    readH v = some s ↔ v = .string s ∧ HexText 64 s := by
  rw [readH, keep_eq_some]
  cases v <;> simp [readString, string?]

def toTensorByte (b : UInt8) : EmpiricalTensor.Byte := b.toFin
def fromTensorByte (b : EmpiricalTensor.Byte) : UInt8 := UInt8.ofFin b
def toTensorBytes (bs : List UInt8) : List EmpiricalTensor.Byte := bs.map toTensorByte
def fromTensorBytes (bs : List EmpiricalTensor.Byte) : List UInt8 := bs.map fromTensorByte

@[simp] theorem toTensorByte_val (b : UInt8) : (toTensorByte b).val = b.toNat := rfl
@[simp] theorem fromTensorByte_val (b : EmpiricalTensor.Byte) :
    (fromTensorByte b).toNat = b.val := rfl
@[simp] theorem from_to_byte (b : UInt8) : fromTensorByte (toTensorByte b) = b := rfl
@[simp] theorem to_from_byte (b : EmpiricalTensor.Byte) :
    toTensorByte (fromTensorByte b) = b := rfl

@[simp] theorem from_to_bytes (bs : List UInt8) :
    fromTensorBytes (toTensorBytes bs) = bs := by
  simp [fromTensorBytes, toTensorBytes, List.map_map, Function.comp_def]

@[simp] theorem to_from_bytes (bs : List EmpiricalTensor.Byte) :
    toTensorBytes (fromTensorBytes bs) = bs := by
  simp [fromTensorBytes, toTensorBytes, List.map_map, Function.comp_def]

@[simp] theorem toTensorBytes_length (bs : List UInt8) :
    (toTensorBytes bs).length = bs.length := List.length_map _

theorem toTensorBytes_values (bs : List UInt8) :
    (toTensorBytes bs).map Fin.val = bs.map UInt8.toNat := by
  simp [toTensorBytes, List.map_map, Function.comp_def]

theorem toTensorBytes_index (bs : List UInt8) (i : Nat) :
    ((toTensorBytes bs)[i]?).map Fin.val = (bs[i]?).map UInt8.toNat := by
  simp [toTensorBytes, Option.map_map, Function.comp_def]

def byteHigh (b : UInt8) : Fin 16 := ⟨b.toNat / 16, by have := b.toNat_lt; omega⟩
def byteLow (b : UInt8) : Fin 16 := ⟨b.toNat % 16, Nat.mod_lt _ (by decide)⟩
def joinByte (h l : Fin 16) : UInt8 :=
  UInt8.ofFin ⟨16 * h.val + l.val, by change 16 * h.val + l.val < 256; omega⟩

@[simp] theorem byteHigh_join (h l : Fin 16) : byteHigh (joinByte h l) = h := by
  apply Fin.ext
  change (16 * h.val + l.val) / 16 = h.val
  omega

@[simp] theorem byteLow_join (h l : Fin 16) : byteLow (joinByte h l) = l := by
  apply Fin.ext
  change (16 * h.val + l.val) % 16 = l.val
  omega

@[simp] theorem joinByte_parts (b : UInt8) : joinByte (byteHigh b) (byteLow b) = b := by
  apply UInt8.toNat_inj.mp
  change 16 * (b.toNat / 16) + b.toNat % 16 = b.toNat
  omega

def byteChars (b : UInt8) : List Char := [nibbleChar (byteHigh b), nibbleChar (byteLow b)]
def hexChars (bs : List UInt8) : List Char := bs.flatMap byteChars
def writeHex (bs : List UInt8) : String := String.ofList (hexChars bs)

def readHexChars : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | h :: l :: rest => do
      let hi ← readNibble h
      let lo ← readNibble l
      let bs ← readHexChars rest
      some (joinByte hi lo :: bs)

theorem readHexChars_encoded (bs : List UInt8) : readHexChars (hexChars bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      change readHexChars (nibbleChar (byteHigh b) :: nibbleChar (byteLow b) ::
        hexChars bs) = some (b :: bs)
      simp only [readHexChars, readNibble_write, Option.bind_eq_bind,
        Option.bind_some, ih, joinByte_parts]

theorem readHexChars_preserves (cs : List Char) (bs : List UInt8)
    (accepted : readHexChars cs = some bs) : cs = hexChars bs := by
  induction cs using List.twoStepInduction generalizing bs with
  | nil =>
      have he : ([] : List UInt8) = bs := Option.some.inj accepted
      subst bs
      rfl
  | singleton c => simp [readHexChars] at accepted
  | cons_cons h l rest ih _ =>
      obtain ⟨hi, hh, lo, hl, tail, ht, he⟩ :
          ∃ hi, readNibble h = some hi ∧ ∃ lo, readNibble l = some lo ∧
          ∃ tail, readHexChars rest = some tail ∧ joinByte hi lo :: tail = bs := by
        simpa only [readHexChars, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.some.injEq] using accepted
      subst bs
      rw [(readNibble_eq_some _ _).mp hh, (readNibble_eq_some _ _).mp hl, ih _ ht]
      simp [hexChars, byteChars]

def readHex (text : String) : Option (List UInt8) := readHexChars text.toList

theorem readHex_eq_some (text : String) (bs : List UInt8) :
    readHex text = some bs ↔ text = writeHex bs := by
  constructor
  · intro h
    have he := congrArg String.ofList (readHexChars_preserves _ _ h)
    simpa [writeHex] using he
  · rintro rfl
    simpa [readHex, writeHex] using readHexChars_encoded bs

@[simp] theorem readHex_writeHex (bs : List UInt8) : readHex (writeHex bs) = some bs :=
  (readHex_eq_some _ _).mpr rfl

theorem writeHex_length (bs : List UInt8) : (writeHex bs).toList.length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp_all [writeHex, hexChars, byteChars, Nat.mul_add]

/-- The scalar text is big-endian hexadecimal, unlike tensor element storage. -/
def writeWord64 (w : Scalar) : String :=
  writeHex (fromTensorBytes (EmpiricalTensor.encodeLittleEndian 8 w.toNat).reverse)

theorem writeWord64_length (w : Scalar) : (writeWord64 w).toList.length = 16 := by
  simp [writeWord64, writeHex_length, fromTensorBytes,
    EmpiricalTensor.encodeLittleEndian_length]

def readWord64 (text : String) : Option Scalar := do
  let bs ← readHex text
  EmpiricalTensor.decodeElement .binary64 (toTensorBytes bs).reverse

theorem readWord64_eq_some (text : String) (w : Scalar) :
    readWord64 text = some w ↔ text = writeWord64 w := by
  constructor
  · intro h
    obtain ⟨bs, hb, hw⟩ := Option.bind_eq_some_iff.mp h
    have he := (EmpiricalTensor.decodeElement_sound hw).2.2
    change EmpiricalTensor.encodeLittleEndian 8 w.toNat =
      (toTensorBytes bs).reverse at he
    have hr := congrArg (fun xs => fromTensorBytes xs.reverse) he
    have hs : bs = fromTensorBytes (EmpiricalTensor.encodeLittleEndian 8 w.toNat).reverse := by
      simpa only [List.reverse_reverse, from_to_bytes] using hr.symm
    exact ((readHex_eq_some _ _).mp hb).trans (congrArg writeHex hs)
  · rintro rfl
    have hd : EmpiricalTensor.decodeElement .binary64
        (EmpiricalTensor.encodeLittleEndian 8 w.toNat) = some w := by
      apply (EmpiricalTensor.decodeElement_eq_some_iff _ _ _).mpr
      refine ⟨EmpiricalTensor.encodeLittleEndian_length _ _, ?_⟩
      apply BitVec.eq_of_toNat_eq
      exact EmpiricalTensor.littleEndian_encodeLittleEndian 8 w.toNat w.isLt
    simp only [readWord64, writeWord64, readHex_writeHex, Option.bind_eq_bind,
      Option.bind_some, to_from_bytes, List.reverse_reverse]
    change EmpiricalTensor.decodeElement .binary64
      (EmpiricalTensor.encodeLittleEndian 8 w.toNat) = some w
    exact hd

def writeM (w : Scalar) : V :=
  .object [("bits", .string (writeWord64 w)), ("format", .string "binary64")]

theorem canonical_writeM (w : Scalar) : canonical (writeM w) = true := by
  rw [writeM, canonical_object_iff]
  constructor
  · simp [StrictKeys, scalarLess]
  · simp [canonical]

/-- Re-encoding compares the complete original AST, including all object keys. -/
def exactEncoding {α : Type} (encode : α → V) (v : V) (candidate : Option α) : Option α :=
  keep (fun a => encode a = v) candidate

theorem exactEncoding_eq_some {α : Type} (encode : α → V) (v : V)
    (candidate : Option α) (a : α) :
    exactEncoding encode v candidate = some a ↔ candidate = some a ∧ encode a = v :=
  keep_eq_some _ _ _

def readM (v : V) : Option Scalar :=
  exactEncoding writeM v ((field? v "bits").bind fun b => (readString b).bind readWord64)

theorem readM_eq_some (v : V) (w : Scalar) : readM v = some w ↔ v = writeM w := by
  constructor
  · intro h
    exact ((exactEncoding_eq_some _ _ _ _).mp h).2.symm
  · rintro rfl
    apply (exactEncoding_eq_some _ _ _ _).mpr
    refine ⟨?_, rfl⟩
    simp [writeM, field?, members?, lookupMember, readString, string?, readWord64_eq_some]

theorem readM_original_fields (v : V) (w : Scalar) (accepted : readM v = some w) :
    v = .object [("bits", .string (writeWord64 w)), ("format", .string "binary64")] ∧
      (writeWord64 w).toList.length = 16 :=
  ⟨(readM_eq_some _ _).mp accepted, writeWord64_length w⟩

def RefGrammar (r : Ref) : Prop := IDText r.id ∧ HexText 64 r.sha256
instance (r : Ref) : Decidable (RefGrammar r) := by unfold RefGrammar; infer_instance

/-- The source AST retains the N text while Ref holds its exact interpretation.
No hash is evaluated, and no ID is resolved or rewritten. -/
def readRef (v : V) : Option Ref := do
  let members ← closedObject ["bytes", "id", "sha256"] v
  let bytes ← (lookupMember members "bytes").bind readN
  let id ← (lookupMember members "id").bind readID
  let hash ← (lookupMember members "sha256").bind readH
  some ⟨id, bytes, hash⟩

theorem readRef_eq_some (v : V) (r : Ref) :
    readRef v = some r ↔ ∃ members b i h,
      v = .object members ∧ members.map Prod.fst = ["bytes", "id", "sha256"] ∧
      canonical v = true ∧
      lookupMember members "bytes" = some b ∧ readN b = some r.bytes ∧
      lookupMember members "id" = some i ∧ readID i = some r.id ∧
      lookupMember members "sha256" = some h ∧ readH h = some r.sha256 := by
  constructor
  · intro accepted
    obtain ⟨members, hm, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨bytes, hbytes, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨b, hb, hn⟩ := Option.bind_eq_some_iff.mp hbytes
    obtain ⟨id, hident, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨i, hi, hid⟩ := Option.bind_eq_some_iff.mp hident
    obtain ⟨hash, hhashRead, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨h, hh, hhash⟩ := Option.bind_eq_some_iff.mp hhashRead
    have he : (⟨id, bytes, hash⟩ : Ref) = r := Option.some.inj rest
    subst r
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, b, i, h, hv, hk, hc, hb, hn, hi, hid, hh, hhash⟩
  · rintro ⟨members, b, i, h, hv, hk, hc, hb, hn, hi, hid, hh, hhash⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    simp [readRef, hm, hb, hn, hi, hid, hh, hhash]

theorem readRef_grammar (v : V) (r : Ref) (accepted : readRef v = some r) : RefGrammar r := by
  obtain ⟨members, b, i, h, _, _, _, _, _, _, hi, _, hh⟩ :=
    (readRef_eq_some _ _).mp accepted
  exact ⟨((readID_eq_some _ _).mp hi).2, ((readH_eq_some _ _).mp hh).2⟩

theorem readRef_original_fields (v : V) (r : Ref) (accepted : readRef v = some r) :
    field? v "id" = some (.string r.id) ∧
    field? v "sha256" = some (.string r.sha256) ∧
    ∃ s, field? v "bytes" = some (.string s) ∧ NatText s ∧ decimalValue s = r.bytes := by
  obtain ⟨members, b, i, h, hv, _, _, hb, hn, hi, hid, hh, hhash⟩ :=
    (readRef_eq_some _ _).mp accepted
  obtain ⟨si, hnshape, hntext, hnvalue⟩ := (readN_eq_some _ _).mp hn
  obtain ⟨hishape, _⟩ := (readID_eq_some _ _).mp hid
  obtain ⟨hhshape, _⟩ := (readH_eq_some _ _).mp hhash
  subst v
  subst b
  subst i
  subst h
  exact ⟨hi, hh, si, hb, hntext, hnvalue⟩

theorem natural_examples : readN (.string "0") = some 0 ∧
    readN (.string "123") = some 123 ∧ readN (.string "00") = none ∧
    readP (.string "0") = none := by decide +kernel

theorem hex_examples : readHex "00ff" = some [0, 255] ∧
    readHex "0" = none ∧ readHex "FF" = none := by decide +kernel

end AdamW.EmpiricalV2.Decode
