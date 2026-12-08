import AdamW.EmpiricalWireRoundTripString

/-! Structural parser round trips with a sufficient serialization-length bound.
Object members retain their order, including duplicate or unsorted keys. These
are raw-parser theorems, not canonical document acceptance or fixture proofs. -/

namespace AdamW.EmpiricalWire

private theorem encodeElements_one (value : Value) :
    encodeElements [value] = encodeValue value ++ [']'] := by
  rw [encodeElements]

private theorem encodeElements_more (value next : Value) (rest : List Value) :
    encodeElements (value :: next :: rest) =
      encodeValue value ++ ',' :: encodeElements (next :: rest) := by
  rw [encodeElements]

private theorem encodeMembers_one (key : String) (value : Value) :
    encodeMembers [(key, value)] =
      encodeString key ++ [':'] ++ encodeValue value ++ ['}'] := by
  rw [encodeMembers]

private theorem encodeMembers_more (key : String) (value : Value)
    (next : String × Value) (rest : List (String × Value)) :
    encodeMembers ((key, value) :: next :: rest) =
      encodeString key ++ [':'] ++ encodeValue value ++
        ',' :: encodeMembers (next :: rest) := by
  rw [encodeMembers]

/- The nonempty dispatch equations exclude the parser's empty-container branch
by exposing the first encoded character. No parsing-success premise is used. -/
private theorem parseValue_object_step (key : String) (value : Value)
    (members : List (String × Value)) (suffix : List Char) (fuel : Nat) :
    parseValue (fuel + 1) (encodeValue (.object ((key, value) :: members)) ++ suffix) =
      (do
        let (parsed, remaining) ←
          parseMembers fuel (encodeMembers ((key, value) :: members) ++ suffix)
        some (.object parsed, remaining)) := by
  cases members <;>
    simp [encodeValue, encodeMembers_one, encodeMembers_more, encodeString,
      List.append_assoc, List.cons_append, List.nil_append, parseValue]

private theorem parseValue_array_step (value : Value) (elements : List Value)
    (suffix : List Char) (fuel : Nat) :
    parseValue (fuel + 1) (encodeValue (.array (value :: elements)) ++ suffix) =
      (do
        let (parsed, remaining) ←
          parseElements fuel (encodeElements (value :: elements) ++ suffix)
        some (.array parsed, remaining)) := by
  cases value with
  | object members =>
      cases elements <;>
        simp [encodeValue, encodeElements_one, encodeElements_more, encodeString,
          List.append_assoc, List.cons_append, List.nil_append, parseValue]
  | array children =>
      cases elements <;>
        simp [encodeValue, encodeElements_one, encodeElements_more, encodeString,
          List.append_assoc, List.cons_append, List.nil_append, parseValue]
  | string text =>
      cases elements <;>
        simp [encodeValue, encodeElements_one, encodeElements_more, encodeString,
          List.append_assoc, List.cons_append, List.nil_append, parseValue]
  | boolean b =>
      cases b <;> cases elements <;>
        simp [encodeValue, encodeElements_one, encodeElements_more, encodeString,
          List.append_assoc, List.cons_append, List.nil_append, parseValue]
  | null =>
      cases elements <;>
        simp [encodeValue, encodeElements_one, encodeElements_more, encodeString,
          List.append_assoc, List.cons_append, List.nil_append, parseValue]

private theorem parseValue_string_step (text : String) (suffix : List Char) (fuel : Nat) :
    parseValue (fuel + 1) (encodeValue (.string text) ++ suffix) =
      (do
        let (parsed, remaining) ← parseString fuel (encodeString text ++ suffix)
        some (.string parsed, remaining)) := by
  simp only [encodeValue, encodeString, List.append_assoc, List.cons_append, parseValue]

/- Simultaneous induction follows the existing recursive fuel argument. The
three conjuncts range over all structures and all unconsumed suffixes. -/
private theorem parseEncoded (fuel : Nat) :
    (∀ (value : Value) (suffix : List Char),
      2 * (encodeValue value).length < fuel →
      parseValue fuel (encodeValue value ++ suffix) = some (value, suffix)) ∧
    (∀ (elements : List Value), elements ≠ [] → ∀ (suffix : List Char),
      2 * (encodeElements elements).length < fuel →
      parseElements fuel (encodeElements elements ++ suffix) = some (elements, suffix)) ∧
    (∀ (members : List (String × Value)), members ≠ [] → ∀ (suffix : List Char),
      2 * (encodeMembers members).length < fuel →
      parseMembers fuel (encodeMembers members ++ suffix) = some (members, suffix)) := by
  induction fuel with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro value suffix hf
        omega
      · intro elements hne suffix hf
        omega
      · intro members hne suffix hf
        omega
  | succ fuel ih =>
      rcases ih with ⟨hvalue, helements, hmembers⟩
      refine ⟨?_, ?_, ?_⟩
      · intro value suffix hf
        cases value with
        | object members =>
            cases members with
            | nil => simp [encodeValue, encodeMembers, parseValue]
            | cons member members =>
                rcases member with ⟨key, value⟩
                have hbody : 2 * (encodeMembers ((key, value) :: members)).length < fuel := by
                  simp only [encodeValue, List.length_cons] at hf
                  omega
                simp only [parseValue_object_step,
                  hmembers ((key, value) :: members) (by simp) suffix hbody,
                  Option.bind_eq_bind, Option.bind_some]
        | array elements =>
            cases elements with
            | nil => simp [encodeValue, encodeElements, parseValue]
            | cons value elements =>
                have hbody : 2 * (encodeElements (value :: elements)).length < fuel := by
                  simp only [encodeValue, List.length_cons] at hf
                  omega
                simp only [parseValue_array_step,
                  helements (value :: elements) (by simp) suffix hbody,
                  Option.bind_eq_bind, Option.bind_some]
        | string text =>
            have hsize := encodeString_length_ge text
            have hbody : text.toList.length < fuel := by
              simp only [encodeValue] at hf
              omega
            simp only [parseValue_string_step,
              parseString_encodeString text suffix fuel hbody,
              Option.bind_eq_bind, Option.bind_some]
        | boolean b => cases b <;> simp [encodeValue, parseValue]
        | null => simp [encodeValue, parseValue]
      · intro elements hne suffix hf
        cases elements with
        | nil => exact (hne rfl).elim
        | cons value elements =>
            cases elements with
            | nil =>
                have hhead : 2 * (encodeValue value).length < fuel := by
                  simp only [encodeElements_one, List.length_append,
                    List.length_cons, List.length_nil] at hf
                  omega
                rw [encodeElements_one]
                simp [List.append_assoc, List.cons_append, List.nil_append,
                  parseElements, hvalue value (']' :: suffix) hhead,
                  Option.bind_eq_bind, Option.bind_some]
            | cons next rest =>
                have hbounds : 2 * (encodeValue value).length < fuel ∧
                    2 * (encodeElements (next :: rest)).length < fuel := by
                  simp only [encodeElements_more, List.length_append, List.length_cons] at hf
                  omega
                rw [encodeElements_more]
                simp [List.append_assoc, List.cons_append, parseElements,
                  hvalue value (',' :: (encodeElements (next :: rest) ++ suffix)) hbounds.1,
                  helements (next :: rest) (by simp) suffix hbounds.2,
                  Option.bind_eq_bind, Option.bind_some]
      · intro members hne suffix hf
        cases members with
        | nil => exact (hne rfl).elim
        | cons member members =>
            rcases member with ⟨key, value⟩
            have hsize := encodeString_length_ge key
            cases members with
            | nil =>
                have hbounds : key.toList.length < fuel ∧
                    2 * (encodeValue value).length < fuel := by
                  simp only [encodeMembers_one, List.length_append,
                    List.length_cons, List.length_nil] at hf
                  omega
                rw [encodeMembers_one]
                simp [List.append_assoc, List.cons_append, List.nil_append, parseMembers,
                  parseString_encodeString key (':' :: (encodeValue value ++ '}' :: suffix))
                    fuel hbounds.1,
                  hvalue value ('}' :: suffix) hbounds.2,
                  Option.bind_eq_bind, Option.bind_some]
            | cons next rest =>
                have hbounds : key.toList.length < fuel ∧
                    2 * (encodeValue value).length < fuel ∧
                    2 * (encodeMembers (next :: rest)).length < fuel := by
                  simp only [encodeMembers_more, List.length_append,
                    List.length_cons, List.length_nil] at hf
                  omega
                rw [encodeMembers_more]
                simp [List.append_assoc, List.cons_append, List.nil_append, parseMembers,
                  parseString_encodeString key
                    (':' :: (encodeValue value ++ ',' :: (encodeMembers (next :: rest) ++ suffix)))
                    fuel hbounds.1,
                  hvalue value (',' :: (encodeMembers (next :: rest) ++ suffix)) hbounds.2.1,
                  hmembers (next :: rest) (by simp) suffix hbounds.2.2,
                  Option.bind_eq_bind, Option.bind_some]

/-- Every structural value is recovered from its serialization with sufficient
fuel, leaving an arbitrary suffix unchanged. No key-order restriction is used. -/
theorem parseValue_encodeValue (value : Value) (suffix : List Char) (fuel : Nat)
    (hf : 2 * (encodeValue value).length < fuel) :
    parseValue fuel (encodeValue value ++ suffix) = some (value, suffix) :=
  (parseEncoded fuel).1 value suffix hf

/-- The nonempty array-body parser preserves every element and its position. -/
theorem parseElements_encodeElements (elements : List Value)
    (hne : elements ≠ []) (suffix : List Char) (fuel : Nat)
    (hf : 2 * (encodeElements elements).length < fuel) :
    parseElements fuel (encodeElements elements ++ suffix) =
      some (elements, suffix) :=
  (parseEncoded fuel).2.1 elements hne suffix hf

/-- The nonempty object-body parser preserves the complete ordered member list,
including duplicates, and returns the original unconsumed suffix. -/
theorem parseMembers_encodeMembers (members : List (String × Value))
    (hne : members ≠ []) (suffix : List Char) (fuel : Nat)
    (hf : 2 * (encodeMembers members).length < fuel) :
    parseMembers fuel (encodeMembers members ++ suffix) = some (members, suffix) :=
  (parseEncoded fuel).2.2 members hne suffix hf

end AdamW.EmpiricalWire
