import AdamW.BinaryFloat

/-! Exact little-endian interpretation of supplied bytes. -/

namespace AdamW.EmpiricalTensor

abbrev Byte := Fin 256

inductive DType where
  | int32 | int64 | binary32 | binary64
  deriving DecidableEq, Repr

def DType.width : DType → Nat
  | .int32 | .binary32 => 4
  | .int64 | .binary64 => 8

def DType.bits (dtype : DType) : Nat := 8 * dtype.width

theorem DType.width_pos (dtype : DType) : 0 < dtype.width := by
  cases dtype <;> decide

theorem DType.bits_pos (dtype : DType) : 0 < dtype.bits := by
  cases dtype <;> decide

/-- The head is the least significant byte. -/
def littleEndian : List Byte → Nat
  | [] => 0
  | b :: rest => b.val + 256 * littleEndian rest

theorem littleEndian_bound (bytes : List Byte) :
    littleEndian bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => simp [littleEndian]
  | cons b rest ih =>
      have hb := b.isLt
      simp only [littleEndian, List.length_cons, pow_succ]
      nlinarith

theorem littleEndian_bit_bound (bytes : List Byte) :
    littleEndian bytes < 2 ^ (8 * bytes.length) := by
  simpa only [pow_mul, show (2 : Nat) ^ 8 = 256 from by decide] using
    littleEndian_bound bytes

/-- Fixed-length base-256 expansion. It is not a host floating-point conversion. -/
def encodeLittleEndian : Nat → Nat → List Byte
  | 0, _ => []
  | k + 1, word =>
      ⟨word % 256, Nat.mod_lt _ (by decide)⟩ ::
        encodeLittleEndian k (word / 256)

theorem encodeLittleEndian_length (k word : Nat) :
    (encodeLittleEndian k word).length = k := by
  induction k generalizing word with
  | zero => rfl
  | succ k ih => simp [encodeLittleEndian, ih]

theorem encodeLittleEndian_littleEndian (bytes : List Byte) :
    encodeLittleEndian bytes.length (littleEndian bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons b rest ih =>
      have hb := b.isLt
      have hm : (b.val + 256 * littleEndian rest) % 256 = b.val := by omega
      have hd : (b.val + 256 * littleEndian rest) / 256 = littleEndian rest := by omega
      simpa only [List.length_cons, littleEndian, encodeLittleEndian, hm, hd] using
        congrArg (List.cons b) ih

theorem littleEndian_encodeLittleEndian (k word : Nat)
    (h : word < 256 ^ k) :
    littleEndian (encodeLittleEndian k word) = word := by
  induction k generalizing word with
  | zero =>
      have hw : word = 0 := by simpa using h
      subst word
      rfl
  | succ k ih =>
      have hp : 0 < (256 : Nat) := by decide
      have hd : word / 256 < 256 ^ k := by
        apply (Nat.div_lt_iff_lt_mul hp).mpr
        simpa only [pow_succ] using h
      simp only [encodeLittleEndian, littleEndian, ih _ hd]
      omega

theorem littleEndian_injective_of_length {left right : List Byte}
    (hlen : left.length = right.length)
    (hword : littleEndian left = littleEndian right) : left = right := by
  calc
    left = encodeLittleEndian left.length (littleEndian left) :=
      (encodeLittleEndian_littleEndian left).symm
    _ = encodeLittleEndian right.length (littleEndian right) := by rw [hlen, hword]
    _ = right := encodeLittleEndian_littleEndian right

abbrev Element (dtype : DType) := BitVec dtype.bits

/-- The full-width bound is derived from the bytes, not supplied as a value claim. -/
def wordOfBytes (dtype : DType) (bytes : List Byte)
    (hlen : bytes.length = dtype.width) : Element dtype :=
  BitVec.ofNatLT (littleEndian bytes) (by
    simpa only [hlen, DType.bits] using littleEndian_bit_bound bytes)

@[simp] theorem wordOfBytes_toNat (dtype : DType) (bytes : List Byte)
    (hlen : bytes.length = dtype.width) :
    (wordOfBytes dtype bytes hlen).toNat = littleEndian bytes := rfl

theorem wordOfBytes_bound (dtype : DType) (bytes : List Byte)
    (hlen : bytes.length = dtype.width) :
    (wordOfBytes dtype bytes hlen).toNat < 2 ^ dtype.bits :=
  (wordOfBytes dtype bytes hlen).isLt

theorem wordOfBytes_preserves_bytes (dtype : DType) (bytes : List Byte)
    (hlen : bytes.length = dtype.width) :
    encodeLittleEndian dtype.width (wordOfBytes dtype bytes hlen).toNat = bytes := by
  rw [wordOfBytes_toNat, ← hlen]
  exact encodeLittleEndian_littleEndian bytes

def decodeElement (dtype : DType) (bytes : List Byte) : Option (Element dtype) :=
  if hlen : bytes.length = dtype.width then some (wordOfBytes dtype bytes hlen) else none

theorem decodeElement_eq_some_iff (dtype : DType) (bytes : List Byte)
    (word : Element dtype) :
    decodeElement dtype bytes = some word ↔
      ∃ hlen : bytes.length = dtype.width, wordOfBytes dtype bytes hlen = word := by
  constructor
  · intro h
    unfold decodeElement at h
    split_ifs at h with hlen
    exact ⟨hlen, Option.some.inj h⟩
  · rintro ⟨hlen, rfl⟩
    simp [decodeElement, hlen]

theorem decodeElement_none_iff (dtype : DType) (bytes : List Byte) :
    decodeElement dtype bytes = none ↔ bytes.length ≠ dtype.width := by
  unfold decodeElement
  split_ifs <;> simp_all

theorem decodeElement_sound {dtype : DType} {bytes : List Byte}
    {word : Element dtype} (h : decodeElement dtype bytes = some word) :
    bytes.length = dtype.width ∧ word.toNat = littleEndian bytes ∧
      encodeLittleEndian dtype.width word.toNat = bytes := by
  rcases (decodeElement_eq_some_iff dtype bytes word).mp h with ⟨hlen, rfl⟩
  exact ⟨hlen, rfl, wordOfBytes_preserves_bytes dtype bytes hlen⟩

theorem decodeElement_injective {dtype : DType} {left right : List Byte}
    {word : Element dtype}
    (hl : decodeElement dtype left = some word)
    (hr : decodeElement dtype right = some word) : left = right := by
  exact (decodeElement_sound hl).2.2.symm.trans (decodeElement_sound hr).2.2

/-- Two's-complement interpretation. The original word remains the representation. -/
def signedInteger {bits : Nat} (word : BitVec bits) : Int :=
  if word.toNat < 2 ^ (bits - 1) then (word.toNat : Int)
  else (word.toNat : Int) - ((2 ^ bits : Nat) : Int)

theorem signedInteger_low {bits : Nat} (word : BitVec bits)
    (h : word.toNat < 2 ^ (bits - 1)) :
    signedInteger word = (word.toNat : Int) := by simp [signedInteger, h]

theorem signedInteger_high {bits : Nat} (word : BitVec bits)
    (h : 2 ^ (bits - 1) ≤ word.toNat) :
    signedInteger word = (word.toNat : Int) - ((2 ^ bits : Nat) : Int) := by
  simp [signedInteger, Nat.not_lt.mpr h]

theorem signedInteger_range {bits : Nat} (word : BitVec bits) (hbits : 0 < bits) :
    -(((2 ^ (bits - 1) : Nat) : Int)) ≤ signedInteger word ∧
      signedInteger word < ((2 ^ (bits - 1) : Nat) : Int) := by
  have hw := word.isLt
  have hp : (2 ^ bits : Nat) = 2 * 2 ^ (bits - 1) := by
    calc
      2 ^ bits = 2 ^ ((bits - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (bits - 1) := by rw [pow_succ]; omega
  unfold signedInteger
  split_ifs <;> omega

theorem signedInteger_wordOfBytes (dtype : DType) (bytes : List Byte)
    (hlen : bytes.length = dtype.width) :
    signedInteger (wordOfBytes dtype bytes hlen) =
      if littleEndian bytes < 2 ^ (dtype.bits - 1) then (littleEndian bytes : Int)
      else (littleEndian bytes : Int) - ((2 ^ dtype.bits : Nat) : Int) := rfl

/-- Only this projection identifies signed zeros or rejects exceptional words. -/
def elementRat : (dtype : DType) → Element dtype → Option Rat
  | .int32, word => some (signedInteger word : Rat)
  | .int64, word => some (signedInteger word : Rat)
  | .binary32, word => BinaryFloat.toRat (fmt := BinaryFloat.binary32) word
  | .binary64, word => BinaryFloat.toRat (fmt := BinaryFloat.binary64) word

theorem binary32_fields (bytes : List Byte) (hlen : bytes.length = 4) :
    BinaryFloat.fractionField (fmt := BinaryFloat.binary32) (wordOfBytes .binary32 bytes hlen) =
        littleEndian bytes % 2 ^ 23 ∧
    BinaryFloat.exponentField (fmt := BinaryFloat.binary32) (wordOfBytes .binary32 bytes hlen) =
        littleEndian bytes / 2 ^ 23 % 2 ^ 8 ∧
    BinaryFloat.signField (fmt := BinaryFloat.binary32) (wordOfBytes .binary32 bytes hlen) =
        littleEndian bytes / 2 ^ 31 :=
  ⟨BinaryFloat.fractionField_eq (fmt := BinaryFloat.binary32) _, BinaryFloat.exponentField_eq (fmt := BinaryFloat.binary32) _,
    BinaryFloat.signField_eq (fmt := BinaryFloat.binary32) _⟩

theorem binary64_fields (bytes : List Byte) (hlen : bytes.length = 8) :
    BinaryFloat.fractionField (fmt := BinaryFloat.binary64) (wordOfBytes .binary64 bytes hlen) =
        littleEndian bytes % 2 ^ 52 ∧
    BinaryFloat.exponentField (fmt := BinaryFloat.binary64) (wordOfBytes .binary64 bytes hlen) =
        littleEndian bytes / 2 ^ 52 % 2 ^ 11 ∧
    BinaryFloat.signField (fmt := BinaryFloat.binary64) (wordOfBytes .binary64 bytes hlen) =
        littleEndian bytes / 2 ^ 63 :=
  ⟨BinaryFloat.fractionField_eq (fmt := BinaryFloat.binary64) _, BinaryFloat.exponentField_eq (fmt := BinaryFloat.binary64) _,
    BinaryFloat.signField_eq (fmt := BinaryFloat.binary64) _⟩

private theorem exponentMax_binary32 :
    BinaryFloat.exponentMax BinaryFloat.binary32 = 255 := by
  norm_num only [BinaryFloat.exponentMax, BinaryFloat.binary32_parameters.2.1]

private theorem exponentMax_binary64 :
    BinaryFloat.exponentMax BinaryFloat.binary64 = 2047 := by
  norm_num only [BinaryFloat.exponentMax, BinaryFloat.binary64_parameters.2.1]

private theorem subnormalExponent_binary32 :
    (1 - (BinaryFloat.binary32.exponentBias : Int) -
      (BinaryFloat.binary32.mantissaBitsWithoutImplicit : Int)) = (-149 : Int) := by
  norm_num only [BinaryFloat.binary32_parameters.2.2.2,
    BinaryFloat.binary32_parameters.2.2.1]

private theorem subnormalExponent_binary64 :
    (1 - (BinaryFloat.binary64.exponentBias : Int) -
      (BinaryFloat.binary64.mantissaBitsWithoutImplicit : Int)) = (-1074 : Int) := by
  norm_num only [BinaryFloat.binary64_parameters.2.2.2,
    BinaryFloat.binary64_parameters.2.2.1]

theorem binary32_nonfinite_iff (bytes : List Byte) (hlen : bytes.length = 4) :
    elementRat .binary32 (wordOfBytes .binary32 bytes hlen) = none ↔
      littleEndian bytes / 2 ^ 23 % 2 ^ 8 = 255 := by
  exact (BinaryFloat.toRat_none_iff (fmt := BinaryFloat.binary32)
    (wordOfBytes .binary32 bytes hlen)).trans
    ⟨fun h => ((binary32_fields bytes hlen).2.1.symm.trans h).trans
        exponentMax_binary32,
      fun h => ((binary32_fields bytes hlen).2.1.trans h).trans
        exponentMax_binary32.symm⟩

theorem binary64_nonfinite_iff (bytes : List Byte) (hlen : bytes.length = 8) :
    elementRat .binary64 (wordOfBytes .binary64 bytes hlen) = none ↔
      littleEndian bytes / 2 ^ 52 % 2 ^ 11 = 2047 := by
  exact (BinaryFloat.toRat_none_iff (fmt := BinaryFloat.binary64)
    (wordOfBytes .binary64 bytes hlen)).trans
    ⟨fun h => ((binary64_fields bytes hlen).2.1.symm.trans h).trans
        exponentMax_binary64,
      fun h => ((binary64_fields bytes hlen).2.1.trans h).trans
        exponentMax_binary64.symm⟩

/-- Reuse the existing exact finite interpretation after deriving the word. -/
theorem binary32_normal_value (bytes : List Byte) (hlen : bytes.length = 4)
    (h0 : 0 < littleEndian bytes / 2 ^ 23 % 2 ^ 8)
    (hm : littleEndian bytes / 2 ^ 23 % 2 ^ 8 < 255) :
    elementRat .binary32 (wordOfBytes .binary32 bytes hlen) =
      some (BinaryFloat.signed (BinaryFloat.unpack (fmt := BinaryFloat.binary32) (wordOfBytes .binary32 bytes hlen)).sign
        (((2 ^ 23 + littleEndian bytes % 2 ^ 23 : Nat) : Rat) *
          (2 : Rat) ^ (((littleEndian bytes / 2 ^ 23 % 2 ^ 8 : Nat) : Int) -
            (127 : Int) - (23 : Int)))) := by
  simpa only [elementRat, (binary32_fields bytes hlen).1,
    (binary32_fields bytes hlen).2.1, BinaryFloat.binary32_parameters.2.2.1,
    BinaryFloat.binary32_parameters.2.2.2, Nat.cast_ofNat] using
    BinaryFloat.toRat_normal (fmt := BinaryFloat.binary32) (wordOfBytes .binary32 bytes hlen)
      (by simpa only [(binary32_fields bytes hlen).2.1] using h0)
      (by simpa only [(binary32_fields bytes hlen).2.1, exponentMax_binary32] using hm)

theorem binary64_normal_value (bytes : List Byte) (hlen : bytes.length = 8)
    (h0 : 0 < littleEndian bytes / 2 ^ 52 % 2 ^ 11)
    (hm : littleEndian bytes / 2 ^ 52 % 2 ^ 11 < 2047) :
    elementRat .binary64 (wordOfBytes .binary64 bytes hlen) =
      some (BinaryFloat.signed (BinaryFloat.unpack (fmt := BinaryFloat.binary64) (wordOfBytes .binary64 bytes hlen)).sign
        (((2 ^ 52 + littleEndian bytes % 2 ^ 52 : Nat) : Rat) *
          (2 : Rat) ^ (((littleEndian bytes / 2 ^ 52 % 2 ^ 11 : Nat) : Int) -
            (1023 : Int) - (52 : Int)))) := by
  simpa only [elementRat, (binary64_fields bytes hlen).1,
    (binary64_fields bytes hlen).2.1, BinaryFloat.binary64_parameters.2.2.1,
    BinaryFloat.binary64_parameters.2.2.2, Nat.cast_ofNat] using
    BinaryFloat.toRat_normal (fmt := BinaryFloat.binary64) (wordOfBytes .binary64 bytes hlen)
      (by simpa only [(binary64_fields bytes hlen).2.1] using h0)
      (by simpa only [(binary64_fields bytes hlen).2.1, exponentMax_binary64] using hm)

theorem binary32_subnormal_or_zero_value (bytes : List Byte) (hlen : bytes.length = 4)
    (he : littleEndian bytes / 2 ^ 23 % 2 ^ 8 = 0) :
    elementRat .binary32 (wordOfBytes .binary32 bytes hlen) =
      some (BinaryFloat.signed
        (BinaryFloat.unpack (fmt := BinaryFloat.binary32)
          (wordOfBytes .binary32 bytes hlen)).sign
        (((littleEndian bytes % 2 ^ 23 : Nat) : Rat) * (2 : Rat) ^ (-149 : Int))) := by
  have hvalue := _root_.congr (α := Int) (β := Option Rat)
    (_root_.congrArg (fun (fraction : Nat) (exponent : Int) =>
      some (BinaryFloat.signed
        (BinaryFloat.unpack (fmt := BinaryFloat.binary32)
          (wordOfBytes .binary32 bytes hlen)).sign
        ((fraction : Rat) * (2 : Rat) ^ exponent)))
      (binary32_fields bytes hlen).1)
    subnormalExponent_binary32
  exact (BinaryFloat.toRat_exponent_zero (fmt := BinaryFloat.binary32)
    (wordOfBytes .binary32 bytes hlen) ((binary32_fields bytes hlen).2.1.trans he)).trans
    hvalue

theorem binary64_subnormal_or_zero_value (bytes : List Byte) (hlen : bytes.length = 8)
    (he : littleEndian bytes / 2 ^ 52 % 2 ^ 11 = 0) :
    elementRat .binary64 (wordOfBytes .binary64 bytes hlen) =
      some (BinaryFloat.signed
        (BinaryFloat.unpack (fmt := BinaryFloat.binary64)
          (wordOfBytes .binary64 bytes hlen)).sign
        (((littleEndian bytes % 2 ^ 52 : Nat) : Rat) * (2 : Rat) ^ (-1074 : Int))) := by
  have hvalue := _root_.congr (α := Int) (β := Option Rat)
    (_root_.congrArg (fun (fraction : Nat) (exponent : Int) =>
      some (BinaryFloat.signed
        (BinaryFloat.unpack (fmt := BinaryFloat.binary64)
          (wordOfBytes .binary64 bytes hlen)).sign
        ((fraction : Rat) * (2 : Rat) ^ exponent)))
      (binary64_fields bytes hlen).1)
    subnormalExponent_binary64
  exact (BinaryFloat.toRat_exponent_zero (fmt := BinaryFloat.binary64)
    (wordOfBytes .binary64 bytes hlen) ((binary64_fields bytes hlen).2.1.trans he)).trans
    hvalue

end AdamW.EmpiricalTensor
