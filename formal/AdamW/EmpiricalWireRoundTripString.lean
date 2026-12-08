import AdamW.EmpiricalWireParser

/-! Completeness of the canonical string subgrammar, with exact fuel accounting.
All statements quantify over Unicode scalar strings and arbitrary suffixes.
Document-level completeness and recursive structural parsing are separate. -/

namespace AdamW.EmpiricalWire

/-- Every lowercase hexadecimal digit is decoded to the number it encodes. -/
theorem hexValue_hexDigit (n : Nat) (hn : n < 16) :
    hexValue (hexDigit n) = some n := by
  interval_cases n <;> decide

/-- The escape of one scalar consumes exactly one body-parser step. This covers
quote, backslash, all control scalars and all remaining Unicode scalars. -/
theorem parseStringBody_escapeChar (c : Char) (rest acc : List Char) (fuel : Nat) :
    parseStringBody (fuel + 1) (escapeChar c ++ rest) acc =
      parseStringBody fuel rest (c :: acc) := by
  by_cases hq : c = '"'
  · subst c
    simp [escapeChar, parseStringBody]
  · by_cases hb : c = '\\'
    · subst c
      simp [escapeChar, parseStringBody]
    · by_cases hc : c.toNat < 32
      · have hhi : hexValue (hexDigit (c.toNat / 16)) = some (c.toNat / 16) :=
          hexValue_hexDigit _ (by omega)
        have hlo : hexValue (hexDigit (c.toNat % 16)) = some (c.toNat % 16) :=
          hexValue_hexDigit _ (by omega)
        have hsmall : c.toNat / 16 < 2 := by omega
        have hnotLarge : ¬ 1 < c.toNat / 16 := by omega
        have hnumber : 16 * (c.toNat / 16) + c.toNat % 16 = c.toNat := by omega
        have hchar : Char.ofNat (16 * (c.toNat / 16) + c.toNat % 16) = c := by
          rw [hnumber, Char.ofNat_toNat]
        simp [escapeChar, hq, hb, hc, parseStringBody, hhi, hlo, hnotLarge, hchar]
      · simp [escapeChar, hq, hb, hc, parseStringBody]

/-- Exact equation, including insufficient fuel. The closing quote is part of
the encoded body; the arbitrary suffix is returned without being consumed. -/
theorem parseStringBody_encoded (chars suffix acc : List Char) (fuel : Nat) :
    parseStringBody fuel (chars.flatMap escapeChar ++ '"' :: suffix) acc =
      if chars.length < fuel then
        some (String.ofList (acc.reverse ++ chars), suffix)
      else none := by
  induction chars generalizing acc fuel with
  | nil =>
      cases fuel <;> simp [parseStringBody]
  | cons c chars ih =>
      cases fuel with
      | zero => simp [parseStringBody]
      | succ fuel =>
          rw [List.flatMap_cons, List.append_assoc, parseStringBody_escapeChar]
          simpa [List.reverse_cons, List.append_assoc] using
            (ih (acc := c :: acc) (fuel := fuel))

/-- Sufficient fuel for a body, without any parser-success assumption. -/
theorem parseStringBody_encoded_sufficient (chars suffix acc : List Char) (fuel : Nat)
    (hf : chars.length < fuel) :
    parseStringBody fuel (chars.flatMap escapeChar ++ '"' :: suffix) acc =
      some (String.ofList (acc.reverse ++ chars), suffix) := by
  rw [parseStringBody_encoded, if_pos hf]

/-- Scalar count, rather than escaped character count, determines body fuel. -/
theorem parseStringBody_encoded_insufficient (chars suffix acc : List Char) (fuel : Nat)
    (hf : fuel ≤ chars.length) :
    parseStringBody fuel (chars.flatMap escapeChar ++ '"' :: suffix) acc = none := by
  rw [parseStringBody_encoded, if_neg (Nat.not_lt.mpr hf)]

theorem parseString_encodeString_exact (s : String) (suffix : List Char) (fuel : Nat) :
    parseString fuel (encodeString s ++ suffix) =
      if s.toList.length < fuel then some (s, suffix) else none := by
  simpa [encodeString, parseString, List.append_assoc] using
    (parseStringBody_encoded s.toList suffix [] fuel)

theorem parseString_encodeString (s : String) (suffix : List Char) (fuel : Nat)
    (hf : s.toList.length < fuel) :
    parseString fuel (encodeString s ++ suffix) = some (s, suffix) := by
  rw [parseString_encodeString_exact, if_pos hf]

theorem parseString_encodeString_insufficient (s : String) (suffix : List Char) (fuel : Nat)
    (hf : fuel ≤ s.toList.length) :
    parseString fuel (encodeString s ++ suffix) = none := by
  rw [parseString_encodeString_exact, if_neg (Nat.not_lt.mpr hf)]

theorem escapeChar_length_pos (c : Char) : 0 < (escapeChar c).length := by
  unfold escapeChar
  split_ifs <;> simp

theorem escaped_length_ge (chars : List Char) :
    chars.length ≤ (chars.flatMap escapeChar).length := by
  induction chars with
  | nil => simp
  | cons c chars ih =>
      have hc := escapeChar_length_pos c
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega

/-- Opening and closing quotes are additional to the encoded scalar sequence. -/
theorem encodeString_length_ge (s : String) :
    s.toList.length + 2 ≤ (encodeString s).length := by
  have hs := escaped_length_ge s.toList
  simp only [encodeString, List.length_append, List.length_cons, List.length_nil]
  omega

/-- The actual encoded input length is sufficient, independently of its suffix. -/
theorem parseString_encodeString_inputFuel (s : String) (suffix : List Char) :
    parseString (encodeString s ++ suffix).length (encodeString s ++ suffix) =
      some (s, suffix) := by
  apply parseString_encodeString
  have hs := encodeString_length_ge s
  simp only [List.length_append]
  omega

/-- The byte decoder and string parser recover the scalar string and unchanged
suffix. The bytes are computed by the defined UTF-8 encoder. -/
theorem parseString_utf8_roundtrip (s : String) (suffix : List Char) (fuel : Nat)
    (hf : s.toList.length < fuel) :
    (decodeUTF8 (utf8Bytes (encodeString s ++ suffix))).bind (parseString fuel) =
      some (s, suffix) := by
  rw [decodeUTF8_encode]
  exact parseString_encodeString s suffix fuel hf

/-- Injectivity on every Unicode scalar string, without prior acceptance. -/
theorem encodeString_injective {a b : String} (h : encodeString a = encodeString b) :
    a = b := by
  let fuel := a.toList.length + b.toList.length + 1
  have ha := parseString_encodeString a [] fuel (by dsimp [fuel]; omega)
  have hb := parseString_encodeString b [] fuel (by dsimp [fuel]; omega)
  rw [h] at ha
  exact congrArg Prod.fst (Option.some.inj (ha.symm.trans hb))

/-- The same injectivity holds for the original encoded UTF-8 bytes. -/
theorem encodeString_utf8_injective {a b : String}
    (h : utf8Bytes (encodeString a) = utf8Bytes (encodeString b)) : a = b := by
  apply encodeString_injective
  have hd := congrArg decodeUTF8 h
  simpa only [decodeUTF8_encode, Option.some.injEq] using hd

end AdamW.EmpiricalWire
