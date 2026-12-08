import AdamW.EmpiricalWire

/-! Total parsing of the canonical, number-free object grammar.
Fuel is derived from the supplied input length, with no fixed size/depth limit.
This optional result is not the section-7.2 diagnostic report interface. -/

namespace AdamW.EmpiricalWire

/-- Lowercase hexadecimal only. This is used for control escapes, not tensors. -/
def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

/-- The accumulator is reversed decoded text. The result retains the unconsumed
characters; only the closing quote terminates a string. -/
def parseStringBody : Nat → List Char → List Char → Option (String × List Char)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | _ + 1, '"' :: rest, acc => some (String.ofList acc.reverse, rest)
  | fuel + 1, '\\' :: '"' :: rest, acc =>
      parseStringBody fuel rest ('"' :: acc)
  | fuel + 1, '\\' :: '\\' :: rest, acc =>
      parseStringBody fuel rest ('\\' :: acc)
  | fuel + 1, '\\' :: 'u' :: '0' :: '0' :: hi :: lo :: rest, acc => do
      let h ← hexValue hi
      let l ← hexValue lo
      if h < 2 then parseStringBody fuel rest (Char.ofNat (16 * h + l) :: acc)
      else none
  | _ + 1, '\\' :: _, _ => none
  | fuel + 1, c :: rest, acc =>
      if c.toNat < 32 then none else parseStringBody fuel rest (c :: acc)

def parseString (fuel : Nat) : List Char → Option (String × List Char)
  | '"' :: rest => parseStringBody fuel rest []
  | _ => none

mutual
  def parseValue : Nat → List Char → Option (Value × List Char)
    | 0, _ => none
    | fuel + 1, input =>
        match input with
        | '{' :: '}' :: rest => some (.object [], rest)
        | '{' :: rest => do
            let (members, rest) ← parseMembers fuel rest
            some (.object members, rest)
        | '[' :: ']' :: rest => some (.array [], rest)
        | '[' :: rest => do
            let (elements, rest) ← parseElements fuel rest
            some (.array elements, rest)
        | '"' :: _ => do
            let (text, rest) ← parseString fuel input
            some (.string text, rest)
        | 't' :: 'r' :: 'u' :: 'e' :: rest => some (.boolean true, rest)
        | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.boolean false, rest)
        | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.null, rest)
        | _ => none

  /-- Called only for a nonempty array body, including after a comma. -/
  def parseElements : Nat → List Char → Option (List Value × List Char)
    | 0, _ => none
    | fuel + 1, input => do
        let (value, rest) ← parseValue fuel input
        match rest with
        | ']' :: rest => some ([value], rest)
        | ',' :: rest => do
            let (values, rest) ← parseElements fuel rest
            some (value :: values, rest)
        | _ => none

  /-- Members are consed in consumed order, including duplicate keys. -/
  def parseMembers : Nat → List Char → Option (List (String × Value) × List Char)
    | 0, _ => none
    | fuel + 1, input => do
        let (key, rest) ← parseString fuel input
        let rest ← match rest with
          | ':' :: rest => some rest
          | _ => none
        let (value, rest) ← parseValue fuel rest
        match rest with
        | '}' :: rest => some ([(key, value)], rest)
        | ',' :: rest => do
            let (members, rest) ← parseMembers fuel rest
            some ((key, value) :: members, rest)
        | _ => none
end

/-- Full input parsing, with an object root and exactly the required final LF. -/
def parseDocument (bytes : List UInt8) : Option Value := do
  let chars ← decodeUTF8 bytes
  let (value, rest) ← parseValue (2 * chars.length + 1) chars
  if rest = ['\n'] ∧ documentShape value = true then some value else none

/-- Validate the actual parsed tree and its entire byte serialization. -/
def decode (bytes : List UInt8) : Option Value :=
  match parseDocument bytes with
  | none => none
  | some value =>
      if documentShape value = true ∧ canonical value = true ∧
          encodeDocument value = bytes then some value else none

theorem decode_eq_some_iff (bytes : List UInt8) (value : Value) :
    decode bytes = some value ↔
      parseDocument bytes = some value ∧ documentShape value = true ∧
      canonical value = true ∧ encodeDocument value = bytes := by
  constructor
  · intro h
    cases hp : parseDocument bytes with
    | none => simp [decode, hp] at h
    | some parsed =>
        by_cases hc : documentShape parsed = true ∧ canonical parsed = true ∧
            encodeDocument parsed = bytes
        · have he : parsed = value := by simpa [decode, hp, hc] using h
          subst value
          exact ⟨rfl, hc⟩
        · simp [decode, hp, hc] at h
  · rintro ⟨hp, hs, hc, he⟩
    simp [decode, hp, hs, hc, he]

theorem decode_preserves {bytes : List UInt8} {value : Value}
    (h : decode bytes = some value) : encodeDocument value = bytes :=
  ((decode_eq_some_iff bytes value).mp h).2.2.2

theorem decode_canonical {bytes : List UInt8} {value : Value}
    (h : decode bytes = some value) : canonical value = true :=
  ((decode_eq_some_iff bytes value).mp h).2.2.1

/-- Successful validation exposes the actual serialization grammar and ordered
members, rather than an uninterpreted acceptance predicate. -/
theorem decode_grammar {bytes : List UInt8} {value : Value}
    (h : decode bytes = some value) :
    ∃ members, value = .object members ∧ StrictKeys members ∧
      (∀ p ∈ members, canonical p.2 = true) ∧
      bytes = utf8Bytes ('{' :: encodeMembers members ++ ['\n']) := by
  have hs := ((decode_eq_some_iff bytes value).mp h).2.1
  cases value with
  | object members =>
      have hc := (canonical_object_iff members).mp (decode_canonical h)
      refine ⟨members, rfl, hc.1, hc.2, ?_⟩
      simpa only [encodeDocument, encodeValue] using (decode_preserves h).symm
  | array _ => simp [documentShape] at hs
  | string _ => simp [documentShape] at hs
  | boolean _ => simp [documentShape] at hs
  | null => simp [documentShape] at hs

theorem decode_original_byte {bytes : List UInt8} {value : Value}
    (h : decode bytes = some value) (i : Nat) :
    (encodeDocument value)[i]? = bytes[i]? := by rw [decode_preserves h]

theorem decode_valid_utf8 {bytes : List UInt8} {value : Value}
    (h : decode bytes = some value) :
    decodeUTF8 bytes = some (encodeValue value ++ ['\n']) := by
  rw [← decode_preserves h]
  exact encodeDocument_utf8 value

/-- Re-encoding an accepted result recovers the same accepted tree and bytes. -/
theorem decode_reencode {bytes : List UInt8} {value : Value}
    (h : decode bytes = some value) : decode (encodeDocument value) = some value := by
  rw [decode_preserves h]
  exact h

theorem accepted_encoding_injective {left right : List UInt8} {a b : Value}
    (ha : decode left = some a) (hb : decode right = some b)
    (he : encodeDocument a = encodeDocument b) : a = b := by
  have hbytes : left = right := (decode_preserves ha).symm.trans
    (he.trans (decode_preserves hb))
  rw [hbytes, hb] at ha
  exact (Option.some.inj ha).symm

theorem decode_object_fields {bytes : List UInt8} {members : List (String × Value)}
    (h : decode bytes = some (.object members)) (key : String) (value : Value) :
    (members.map Prod.fst).Nodup ∧
      (field? (.object members) key = some value ↔ (key, value) ∈ members) :=
  ⟨canonical_object_nodup (decode_canonical h),
    field?_eq_some_iff (decode_canonical h) key value⟩

theorem decode_duplicate_rejected (bytes : List UInt8)
    (members : List (String × Value)) (h : ¬ (members.map Prod.fst).Nodup) :
    decode bytes ≠ some (.object members) := by
  intro hd
  exact h (canonical_object_nodup (decode_canonical hd))

theorem decode_unsorted_rejected (bytes : List UInt8)
    (members : List (String × Value)) (h : ¬ StrictKeys members) :
    decode bytes ≠ some (.object members) := by
  intro hd
  exact h ((canonical_object_iff members).mp (decode_canonical hd)).1

theorem decode_changed_serialization_rejected (bytes : List UInt8) (value : Value)
    (h : encodeDocument value ≠ bytes) : decode bytes ≠ some value := by
  intro hd
  exact h (decode_preserves hd)

end AdamW.EmpiricalWire
