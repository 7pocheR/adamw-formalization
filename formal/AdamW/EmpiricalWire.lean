import Mathlib.Data.List.Pairwise
import Mathlib.Data.String.Basic
import Mathlib.Tactic

/-! Ordered structural values and the section-1 serialization of empirical v2.
There is no interpretation of schema fields, tensor hex, or numeric strings. -/

namespace AdamW.EmpiricalWire

inductive Value where
  | object (members : List (String × Value))
  | array (elements : List Value)
  | string (text : String)
  | boolean (value : Bool)
  | null
  deriving Repr

/- The equality decision traverses the nested lists directly. In particular,
object equality compares every key/value pair in its original position. -/
mutual
  private def valueDecEq : (a b : Value) → Decidable (a = b)
    | .object xs, .object ys =>
        letI : Decidable (xs = ys) := membersDecEq xs ys
        decidable_of_iff (xs = ys) ⟨congrArg Value.object, Value.object.inj⟩
    | .array xs, .array ys =>
        letI : Decidable (xs = ys) := elementsDecEq xs ys
        decidable_of_iff (xs = ys) ⟨congrArg Value.array, Value.array.inj⟩
    | .string a, .string b =>
        decidable_of_iff (a = b) ⟨congrArg Value.string, Value.string.inj⟩
    | .boolean a, .boolean b =>
        decidable_of_iff (a = b) ⟨congrArg Value.boolean, Value.boolean.inj⟩
    | .null, .null => isTrue rfl
    | .object _, .array _
    | .object _, .string _
    | .object _, .boolean _
    | .object _, .null
    | .array _, .object _
    | .array _, .string _
    | .array _, .boolean _
    | .array _, .null
    | .string _, .object _
    | .string _, .array _
    | .string _, .boolean _
    | .string _, .null
    | .boolean _, .object _
    | .boolean _, .array _
    | .boolean _, .string _
    | .boolean _, .null
    | .null, .object _
    | .null, .array _
    | .null, .string _
    | .null, .boolean _ => isFalse (by intro h; cases h)
  termination_by a _ => sizeOf a
  decreasing_by all_goals simp_wf <;> omega

  private def elementsDecEq : (xs ys : List Value) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
        letI : Decidable (x = y) := valueDecEq x y
        letI : Decidable (xs = ys) := elementsDecEq xs ys
        decidable_of_iff (x = y ∧ xs = ys)
          ⟨(by rintro ⟨rfl, rfl⟩; rfl), List.cons.inj⟩
  termination_by xs _ => sizeOf xs
  decreasing_by all_goals simp_wf <;> omega

  private def membersDecEq : (xs ys : List (String × Value)) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | (kx, vx) :: xs, (ky, vy) :: ys =>
        letI : Decidable (vx = vy) := valueDecEq vx vy
        letI : Decidable (xs = ys) := membersDecEq xs ys
        decidable_of_iff (kx = ky ∧ vx = vy ∧ xs = ys)
          ⟨(by rintro ⟨rfl, rfl, rfl⟩; rfl), (by
            intro h
            obtain ⟨hp, ht⟩ := List.cons.inj h
            exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp, ht⟩)⟩
  termination_by xs _ => sizeOf xs
  decreasing_by all_goals simp_wf <;> omega
end

instance : DecidableEq Value := valueDecEq

/-- Unicode scalar lexicographic order, with a proper prefix first. -/
def scalarLess : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a.toNat = b.toNat then scalarLess as bs else decide (a.toNat < b.toNat)

theorem scalarLess_irrefl (s : List Char) : scalarLess s s = false := by
  induction s with
  | nil => rfl
  | cons c s ih => simp [scalarLess, ih]

def StrictKeys (members : List (String × Value)) : Prop :=
  members.Pairwise (fun a b => scalarLess a.1.toList b.1.toList = true)

instance (members : List (String × Value)) : Decidable (StrictKeys members) := by
  unfold StrictKeys
  infer_instance

theorem strictKeys_nodup {members : List (String × Value)} (h : StrictKeys members) :
    (members.map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact h.imp (by
    intro a b hab he
    rw [he, scalarLess_irrefl] at hab
    cases hab)

mutual
  def canonical : Value → Bool
    | .object members => decide (StrictKeys members) && canonicalMembers members
    | .array elements => canonicalElements elements
    | .string _ | .boolean _ | .null => true
  termination_by v => sizeOf v

  def canonicalElements : List Value → Bool
    | [] => true
    | v :: vs => canonical v && canonicalElements vs
  termination_by vs => sizeOf vs

  def canonicalMembers : List (String × Value) → Bool
    | [] => true
    | (_, v) :: vs => canonical v && canonicalMembers vs
  termination_by vs => sizeOf vs
end

theorem canonicalMembers_iff (members : List (String × Value)) :
    canonicalMembers members = true ↔ ∀ p ∈ members, canonical p.2 = true := by
  induction members with
  | nil => simp [canonicalMembers]
  | cons p ps ih => cases p; simp [canonicalMembers, ih]

theorem canonicalElements_iff (elements : List Value) :
    canonicalElements elements = true ↔ ∀ v ∈ elements, canonical v = true := by
  induction elements with
  | nil => simp [canonicalElements]
  | cons v vs ih => simp [canonicalElements, ih]

theorem canonical_object_iff (members : List (String × Value)) :
    canonical (.object members) = true ↔
      StrictKeys members ∧ ∀ p ∈ members, canonical p.2 = true := by
  simp [canonical, canonicalMembers_iff]

theorem canonical_object_nodup {members : List (String × Value)}
    (h : canonical (.object members) = true) : (members.map Prod.fst).Nodup :=
  strictKeys_nodup ((canonical_object_iff members).mp h).1

def documentShape : Value → Bool
  | .object _ => true
  | _ => false

def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

/-- Only quote, backslash and U+0000 through U+001F are escaped. -/
def escapeChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c.toNat < 32 then
    ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

def encodeString (s : String) : List Char :=
  '"' :: s.toList.flatMap escapeChar ++ ['"']

mutual
  def encodeValue : Value → List Char
    | .object members => '{' :: encodeMembers members
    | .array elements => '[' :: encodeElements elements
    | .string text => encodeString text
    | .boolean true => ['t', 'r', 'u', 'e']
    | .boolean false => ['f', 'a', 'l', 's', 'e']
    | .null => ['n', 'u', 'l', 'l']
  termination_by v => sizeOf v
  decreasing_by all_goals simp_wf <;> omega

  /-- Includes the closing bracket; members are serialized in their given order. -/
  def encodeElements : List Value → List Char
    | [] => [']']
    | v :: vs => encodeValue v ++
        (match vs with
          | [] => [']']
          | next :: rest => ',' :: encodeElements (next :: rest))
  termination_by vs => sizeOf vs
  decreasing_by all_goals simp_wf <;> omega

  /-- Includes the closing brace; no map construction or key sorting occurs. -/
  def encodeMembers : List (String × Value) → List Char
    | [] => ['}']
    | (key, v) :: vs => encodeString key ++ [':'] ++ encodeValue v ++
        (match vs with
          | [] => ['}']
          | next :: rest => ',' :: encodeMembers (next :: rest))
  termination_by vs => sizeOf vs
  decreasing_by all_goals simp_wf <;> omega
end

def utf8Bytes (chars : List Char) : List UInt8 :=
  chars.flatMap String.utf8EncodeChar

def decodeUTF8 (bytes : List UInt8) : Option (List Char) :=
  bytes.toByteArray.utf8Decode?.map Array.toList

theorem decodeUTF8_encode (chars : List Char) :
    decodeUTF8 (utf8Bytes chars) = some chars := by
  change (chars.utf8Encode.utf8Decode?).map Array.toList = some chars
  simp

theorem decodeUTF8_preserves {bytes : List UInt8} {chars : List Char}
    (h : decodeUTF8 bytes = some chars) : utf8Bytes chars = bytes := by
  unfold decodeUTF8 at h
  cases hd : bytes.toByteArray.utf8Decode? with
  | none => simp [hd] at h
  | some a =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst chars
      have hs : bytes.toByteArray.utf8Decode?.isSome := by simp [hd]
      have he := ByteArray.utf8Encode_get_utf8Decode? (b := bytes.toByteArray) (h := hs)
      have he' : a.toList.utf8Encode = bytes.toByteArray := by simpa [hd] using he
      have hl := congrArg (fun b : ByteArray => b.data.toList) he'
      simpa [List.utf8Encode, utf8Bytes] using hl

/-- Total serializer; the document contract additionally requires object shape
and recursive canonical key order. A noncanonical tree is never repaired. -/
def encodeDocument (v : Value) : List UInt8 :=
  utf8Bytes (encodeValue v ++ ['\n'])

theorem encodeDocument_utf8 (v : Value) :
    decodeUTF8 (encodeDocument v) = some (encodeValue v ++ ['\n']) :=
  decodeUTF8_encode _

def members? : Value → Option (List (String × Value))
  | .object members => some members
  | _ => none

def elements? : Value → Option (List Value)
  | .array elements => some elements
  | _ => none

def string? : Value → Option String
  | .string text => some text
  | _ => none

def boolean? : Value → Option Bool
  | .boolean value => some value
  | _ => none

def lookupMember : List (String × Value) → String → Option Value
  | [], _ => none
  | (key, value) :: rest, wanted =>
      if wanted = key then some value else lookupMember rest wanted

theorem lookupMember_preserves {members : List (String × Value)} {key : String}
    {value : Value} (h : lookupMember members key = some value) :
    (key, value) ∈ members := by
  revert h
  induction members with
  | nil => simp [lookupMember]
  | cons p ps ih =>
      intro h
      rcases p with ⟨k, v⟩
      by_cases hk : key = k
      · simp only [lookupMember, if_pos hk, Option.some.injEq] at h
        subst key
        subst value
        exact List.mem_cons_self
      · simp only [lookupMember, if_neg hk] at h
        exact List.mem_cons_of_mem _ (ih h)

theorem lookupMember_eq_some_iff {members : List (String × Value)}
    (h : (members.map Prod.fst).Nodup) (key : String) (value : Value) :
    lookupMember members key = some value ↔ (key, value) ∈ members := by
  revert h
  induction members with
  | nil => simp [lookupMember]
  | cons p ps ih =>
      intro h
      rcases p with ⟨k, v⟩
      have hn : k ∉ ps.map Prod.fst := (List.nodup_cons.mp h).1
      have ht : (ps.map Prod.fst).Nodup := (List.nodup_cons.mp h).2
      by_cases hk : key = k
      · subst key
        have ha : (k, value) ∉ ps := by
          intro hm
          exact hn (List.mem_map.mpr ⟨(k, value), hm, rfl⟩)
        simp [lookupMember, ha, eq_comm]
      · simp [lookupMember, hk, ih ht]

def field? (v : Value) (key : String) : Option Value :=
  (members? v).bind (fun members => lookupMember members key)

def index? (v : Value) (index : Nat) : Option Value :=
  (elements? v).bind (fun elements => elements[index]?)

theorem field?_object (members : List (String × Value)) (key : String) :
    field? (.object members) key = lookupMember members key := rfl

theorem field?_eq_some_iff {members : List (String × Value)}
    (h : canonical (.object members) = true) (key : String) (value : Value) :
    field? (.object members) key = some value ↔ (key, value) ∈ members :=
  lookupMember_eq_some_iff (canonical_object_nodup h) key value

theorem canonical_member_unique {members : List (String × Value)}
    (h : canonical (.object members) = true) {key : String} {a b : Value}
    (ha : (key, a) ∈ members) (hb : (key, b) ∈ members) : a = b := by
  have ha' := (field?_eq_some_iff h key a).mpr ha
  have hb' := (field?_eq_some_iff h key b).mpr hb
  exact Option.some.inj (ha'.symm.trans hb')

theorem canonical_field {members : List (String × Value)}
    (h : canonical (.object members) = true) {key : String} {value : Value}
    (hf : field? (.object members) key = some value) : canonical value = true :=
  ((canonical_object_iff members).mp h).2 (key, value)
    ((field?_eq_some_iff h key value).mp hf)

theorem index?_array (elements : List Value) (index : Nat) :
    index? (.array elements) index = elements[index]? := rfl

inductive PathStep where
  | key (name : String)
  | index (position : Nat)
  deriving DecidableEq, Repr

def atPath (v : Value) : List PathStep → Option Value
  | [] => some v
  | .key k :: rest => (field? v k).bind (fun child => atPath child rest)
  | .index i :: rest => (index? v i).bind (fun child => atPath child rest)

end AdamW.EmpiricalWire
