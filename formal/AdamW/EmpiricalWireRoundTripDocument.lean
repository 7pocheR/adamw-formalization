import AdamW.EmpiricalWireRoundTripValue

/-! Document round trips from the structural parser invariant and UTF-8 laws.
Raw parsing requires only object shape; decoding separately requires canonical
keys. Encoder injectivity ranges over all structural values, not only values
previously accepted by the decoder. -/

namespace AdamW.EmpiricalWire

/-- The parser's actual input-derived fuel suffices for every serialized value
and every suffix, with no restriction on nesting or string contents. -/
theorem parseValue_encodeValue_inputFuel (value : Value) (suffix : List Char) :
    parseValue (2 * (encodeValue value ++ suffix).length + 1)
      (encodeValue value ++ suffix) = some (value, suffix) := by
  apply parseValue_encodeValue
  simp only [List.length_append]
  omega

/-- The raw document parser recovers every object, retaining the full member
order even when keys are duplicated or unsorted. The final LF is consumed by
the document check, not by the structural value parser. -/
theorem parseDocument_encodeDocument (value : Value)
    (hs : documentShape value = true) :
    parseDocument (encodeDocument value) = some value := by
  simp only [parseDocument, encodeDocument_utf8, Option.bind_eq_bind,
    Option.bind_some, parseValue_encodeValue_inputFuel]
  simp [hs]

/-- Every canonical object is accepted from its own encoding, without any
premise that parsing or decoding has previously succeeded. -/
theorem decode_encodeDocument (value : Value)
    (hs : documentShape value = true) (hc : canonical value = true) :
    decode (encodeDocument value) = some value := by
  apply (decode_eq_some_iff (encodeDocument value) value).2
  exact ⟨parseDocument_encodeDocument value hs, hs, hc, rfl⟩

/-- Serialization distinguishes all structural values, including ordered
noncanonical objects, by the unique result of parsing with a common fuel. -/
theorem encodeValue_injective {a b : Value}
    (h : encodeValue a = encodeValue b) : a = b := by
  let fuel := 2 * ((encodeValue a).length + (encodeValue b).length) + 1
  have ha := parseValue_encodeValue a [] fuel (by dsimp [fuel]; omega)
  have hb := parseValue_encodeValue b [] fuel (by dsimp [fuel]; omega)
  rw [h] at ha
  exact congrArg Prod.fst (Option.some.inj (ha.symm.trans hb))

/-- UTF-8 serialization with the final LF is injective on every value. This
does not assert document acceptance for nonobjects or noncanonical objects. -/
theorem encodeDocument_injective {a b : Value}
    (h : encodeDocument a = encodeDocument b) : a = b := by
  apply encodeValue_injective
  have hd := congrArg decodeUTF8 h
  have he : encodeValue a ++ ['\n'] = encodeValue b ++ ['\n'] := by
    simpa only [encodeDocument_utf8, Option.some.injEq] using hd
  exact List.append_cancel_right he

end AdamW.EmpiricalWire
