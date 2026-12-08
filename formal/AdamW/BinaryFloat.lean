import Init.Data.Float.Model.Unpacked.Pack.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic

/-!
# Mathematical interpretation of binary words

Every bit pattern is retained, including both zero signs and every NaN fraction.
The format parameters, field extraction and component packing come from Lean's
logical floating-point library. Its NaN-canonicalizing value type is not used.
The partial rational interpretation below specifies values of supplied words;
it does not specify floating-point operations or an external execution.
-/

namespace AdamW.BinaryFloat

abbrev Format := Float.Model.Format
abbrev Sign := Float.Model.UnpackedFloat.Sign
abbrev binary32 : Format := Float.Model.Format.binary32
abbrev binary64 : Format := Float.Model.Format.binary64

open Float.Model.UnpackedFloat
  (packComponents unpackSign unpackExponent unpackMantissa)

/-- All words of the stated width, without a NaN canonicalization restriction. -/
abbrev Word (fmt : Format) := BitVec fmt.numBits

/-- Construction from a natural number requires its full-width bound. -/
def ofNat (fmt : Format) (n : ℕ) (h : n < 2 ^ fmt.numBits) : Word fmt :=
  BitVec.ofNatLT n h

@[simp] theorem toNat_ofNat (fmt : Format) (n : ℕ) (h : n < 2 ^ fmt.numBits) :
    (ofNat fmt n h).toNat = n := rfl

theorem word_bound {fmt : Format} (w : Word fmt) : w.toNat < 2 ^ fmt.numBits :=
  w.isLt

theorem binary32_parameters :
    binary32.numBits = 32 ∧ binary32.exponentBits = 8 ∧
      binary32.mantissaBitsWithoutImplicit = 23 ∧ binary32.exponentBias = 127 := by
  decide

theorem binary64_parameters :
    binary64.numBits = 64 ∧ binary64.exponentBits = 11 ∧
      binary64.mantissaBitsWithoutImplicit = 52 ∧ binary64.exponentBias = 1023 := by
  decide

/-- The all-ones exponent field, reserved here for infinity and NaN. -/
def exponentMax (fmt : Format) : ℕ := 2 ^ fmt.exponentBits - 1

theorem exponentMax_pos (fmt : Format) : 0 < exponentMax fmt := by
  have he : fmt.exponentBits ≠ 0 := by have := fmt.he; omega
  have hp := Nat.one_lt_two_pow he
  unfold exponentMax
  omega

/-- The fraction excludes the implicit leading bit of a normal finite value. -/
structure Fields (fmt : Format) where
  sign : Sign
  exponent : BitVec fmt.exponentBits
  fraction : BitVec fmt.mantissaBitsWithoutImplicit
  deriving DecidableEq, Repr

def unpack {fmt : Format} (w : Word fmt) : Fields fmt where
  sign := Float.Model.UnpackedFloat.Sign.ofBitVec (unpackSign w)
  exponent := unpackExponent w
  fraction := unpackMantissa w

def pack {fmt : Format} (f : Fields fmt) : Word fmt :=
  packComponents fmt f.sign f.exponent f.fraction

@[simp] theorem sign_of_toBitVec (s : Sign) : Float.Model.UnpackedFloat.Sign.ofBitVec s.toBitVec = s := by
  cases s <;> rfl

@[simp] theorem sign_toBitVec_of (b : BitVec 1) : (Float.Model.UnpackedFloat.Sign.ofBitVec b).toBitVec = b := by
  by_cases h : b = 0#1
  · subst b
    rfl
  · have hn : b.toNat ≠ 0 := by
      intro hn
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa using hn
    have hb : b.toNat < 2 := b.isLt
    have hone : b.toNat = 1 := by omega
    simp only [Float.Model.UnpackedFloat.Sign.ofBitVec, if_neg h, Float.Model.UnpackedFloat.Sign.toBitVec]
    apply BitVec.eq_of_toNat_eq
    simpa using hone.symm

theorem unpackSign_packComponents {fmt : Format} (s : Sign)
    (e : BitVec fmt.exponentBits) (f : BitVec fmt.mantissaBitsWithoutImplicit) :
    unpackSign (packComponents fmt s e f) = s.toBitVec := by
  unfold unpackSign packComponents
  rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
  simpa using (BitVec.extractLsb'_append_eq_left (a := s.toBitVec) (b := e))

@[simp] theorem unpack_pack {fmt : Format} (f : Fields fmt) : unpack (pack f) = f := by
  cases f
  simp [unpack, pack, unpackSign_packComponents]

@[simp] theorem pack_unpack {fmt : Format} (w : Word fmt) : pack (unpack w) = w := by
  unfold pack unpack packComponents
  rw [sign_toBitVec_of]
  unfold unpackSign unpackExponent unpackMantissa
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (x := w)
    (start₂ := fmt.mantissaBitsWithoutImplicit + fmt.exponentBits)
    (start₁ := fmt.mantissaBitsWithoutImplicit) (len₂ := 1)
    (len₁ := fmt.exponentBits) rfl]
  exact BitVec.extractLsb'_append_extractLsb'

theorem pack_injective {fmt : Format} : Function.Injective (@pack fmt) := by
  intro a b h
  simpa using congrArg unpack h

theorem unpack_injective {fmt : Format} : Function.Injective (@unpack fmt) := by
  intro a b h
  simpa using congrArg pack h

/-- A bijection with the three bounded fields, including exceptional payloads. -/
def fieldsEquiv (fmt : Format) : Word fmt ≃ Fields fmt where
  toFun := unpack
  invFun := pack
  left_inv := pack_unpack
  right_inv := unpack_pack

def signField {fmt : Format} (w : Word fmt) : ℕ := (unpack w).sign.toBitVec.toNat
def exponentField {fmt : Format} (w : Word fmt) : ℕ := (unpack w).exponent.toNat
def fractionField {fmt : Format} (w : Word fmt) : ℕ := (unpack w).fraction.toNat

theorem field_bounds {fmt : Format} (w : Word fmt) :
    signField w < 2 ∧ exponentField w < 2 ^ fmt.exponentBits ∧
      fractionField w < 2 ^ fmt.mantissaBitsWithoutImplicit := by
  exact ⟨(unpack w).sign.toBitVec.isLt, (unpack w).exponent.isLt,
    (unpack w).fraction.isLt⟩

theorem fractionField_eq {fmt : Format} (w : Word fmt) :
    fractionField w = w.toNat % 2 ^ fmt.mantissaBitsWithoutImplicit := by
  simp [fractionField, unpack, unpackMantissa, BitVec.extractLsb']

theorem exponentField_eq {fmt : Format} (w : Word fmt) :
    exponentField w = w.toNat / 2 ^ fmt.mantissaBitsWithoutImplicit %
      2 ^ fmt.exponentBits := by
  simp [exponentField, unpack, unpackExponent, BitVec.extractLsb',
    Nat.shiftRight_eq_div_pow]

theorem signField_eq {fmt : Format} (w : Word fmt) :
    signField w = w.toNat / 2 ^ (fmt.exponentBits + fmt.mantissaBitsWithoutImplicit) := by
  have hb : w.toNat < 2 * 2 ^ (fmt.mantissaBitsWithoutImplicit + fmt.exponentBits) := by
    simpa [Float.Model.Format.numBits, pow_add, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc] using w.isLt
  have hd : w.toNat / 2 ^ (fmt.mantissaBitsWithoutImplicit + fmt.exponentBits) < 2 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hb
  simp only [signField, unpack, sign_toBitVec_of, unpackSign, BitVec.extractLsb',
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  simpa [Nat.add_comm] using Nat.mod_eq_of_lt hd

private theorem append_toNat {m n : ℕ} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2 ^ n + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

theorem pack_toNat {fmt : Format} (f : Fields fmt) :
    (pack f).toNat =
      (f.sign.toBitVec.toNat * 2 ^ fmt.exponentBits + f.exponent.toNat) *
        2 ^ fmt.mantissaBitsWithoutImplicit + f.fraction.toNat := by
  unfold pack packComponents
  rw [append_toNat, append_toNat]

theorem recompose {fmt : Format} (w : Word fmt) :
    w.toNat = signField w * 2 ^ (fmt.exponentBits + fmt.mantissaBitsWithoutImplicit) +
      exponentField w * 2 ^ fmt.mantissaBitsWithoutImplicit + fractionField w := by
  calc
    w.toNat = (pack (unpack w)).toNat := congrArg BitVec.toNat (pack_unpack w).symm
    _ = _ := by
      rw [pack_toNat]
      unfold signField exponentField fractionField
      rw [pow_add]
      ring

/-- Construction from fields checks their bounds before forming a word. -/
def ofFields (fmt : Format) (s : Sign) (e f : ℕ)
    (he : e < 2 ^ fmt.exponentBits) (hf : f < 2 ^ fmt.mantissaBitsWithoutImplicit) :
    Word fmt :=
  pack ⟨s, BitVec.ofNatLT e he, BitVec.ofNatLT f hf⟩

@[simp] theorem unpack_ofFields (fmt : Format) (s : Sign) (e f : ℕ)
    (he : e < 2 ^ fmt.exponentBits) (hf : f < 2 ^ fmt.mantissaBitsWithoutImplicit) :
    unpack (ofFields fmt s e f he hf) = ⟨s, BitVec.ofNatLT e he, BitVec.ofNatLT f hf⟩ :=
  unpack_pack _

/-- Classification retains signs; the NaN payload is the entire fraction field. -/
inductive Class where
  | zero (sign : Sign)
  | subnormal (sign : Sign)
  | normal (sign : Sign)
  | infinity (sign : Sign)
  | nan (sign : Sign) (payload : ℕ)
  deriving DecidableEq, Repr

def Fields.classify {fmt : Format} (f : Fields fmt) : Class :=
  if f.exponent.toNat = exponentMax fmt then
    if f.fraction.toNat = 0 then .infinity f.sign else .nan f.sign f.fraction.toNat
  else if f.exponent.toNat = 0 then
    if f.fraction.toNat = 0 then .zero f.sign else .subnormal f.sign
  else .normal f.sign

/-- Field conditions independent of the classifier's result. -/
def Fields.HasClass {fmt : Format} (f : Fields fmt) : Class → Prop
  | .zero s => f.sign = s ∧ f.exponent.toNat = 0 ∧ f.fraction.toNat = 0
  | .subnormal s => f.sign = s ∧ f.exponent.toNat = 0 ∧ f.fraction.toNat ≠ 0
  | .normal s => f.sign = s ∧ f.exponent.toNat ≠ 0 ∧ f.exponent.toNat ≠ exponentMax fmt
  | .infinity s => f.sign = s ∧ f.exponent.toNat = exponentMax fmt ∧ f.fraction.toNat = 0
  | .nan s p => f.sign = s ∧ f.exponent.toNat = exponentMax fmt ∧
      f.fraction.toNat ≠ 0 ∧ f.fraction.toNat = p

theorem Fields.classify_eq_iff {fmt : Format} (f : Fields fmt) (c : Class) :
    f.classify = c ↔ f.HasClass c := by
  have hm : exponentMax fmt ≠ 0 := (exponentMax_pos fmt).ne'
  cases c <;>
    by_cases he : f.exponent.toNat = exponentMax fmt <;>
    by_cases hz : f.exponent.toNat = 0 <;>
    by_cases hf : f.fraction.toNat = 0 <;>
    simp_all [Fields.classify, Fields.HasClass]

theorem Fields.classification_exhaustive {fmt : Format} (f : Fields fmt) :
    ∃ c, f.HasClass c :=
  ⟨f.classify, (f.classify_eq_iff _).mp rfl⟩

theorem Fields.classification_unique {fmt : Format} (f : Fields fmt) {c d : Class}
    (hc : f.HasClass c) (hd : f.HasClass d) : c = d :=
  ((f.classify_eq_iff c).mpr hc).symm.trans ((f.classify_eq_iff d).mpr hd)

theorem Fields.classification_disjoint {fmt : Format} (f : Fields fmt) {c d : Class}
    (h : c ≠ d) : ¬ (f.HasClass c ∧ f.HasClass d) := by
  rintro ⟨hc, hd⟩
  exact h (f.classification_unique hc hd)

theorem Fields.normal_iff {fmt : Format} (f : Fields fmt) (s : Sign) :
    f.classify = .normal s ↔
      f.sign = s ∧ 0 < f.exponent.toNat ∧ f.exponent.toNat < exponentMax fmt := by
  rw [f.classify_eq_iff]
  unfold Fields.HasClass
  have he := f.exponent.isLt
  have hle : f.exponent.toNat ≤ exponentMax fmt := by unfold exponentMax; omega
  constructor
  · rintro ⟨hs, h0, hm⟩
    exact ⟨hs, by omega, by omega⟩
  · rintro ⟨hs, h0, hm⟩
    exact ⟨hs, by omega, by omega⟩

def Class.isFinite : Class → Bool
  | .zero _ | .subnormal _ | .normal _ => true
  | .infinity _ | .nan _ _ => false

def Fields.IsFinite {fmt : Format} (f : Fields fmt) : Prop := f.classify.isFinite = true

theorem Fields.finite_iff {fmt : Format} (f : Fields fmt) :
    f.IsFinite ↔ f.exponent.toNat < exponentMax fmt := by
  have he := f.exponent.isLt
  have hle : f.exponent.toNat ≤ exponentMax fmt := by unfold exponentMax; omega
  unfold Fields.IsFinite Fields.classify
  split_ifs <;> simp_all [Class.isFinite] <;> omega

def signed (s : Sign) (q : ℚ) : ℚ :=
  match s with
  | .positive => q
  | .negative => -q

@[simp] theorem signed_eq_zero (s : Sign) (q : ℚ) : signed s q = 0 ↔ q = 0 := by
  cases s <;> simp [signed]

theorem signed_neg (s : Sign) (q : ℚ) : signed (-s) q = -(signed s q) := by
  cases s with
  | positive => rfl
  | negative => exact (neg_neg q).symm

/-- A nonnegative dyadic expression; only finite words use it as a value. -/
def Fields.magnitude {fmt : Format} (f : Fields fmt) : ℚ :=
  if f.exponent.toNat = 0 then
    (f.fraction.toNat : ℚ) *
      (2 : ℚ) ^ (1 - (fmt.exponentBias : ℤ) - (fmt.mantissaBitsWithoutImplicit : ℤ))
  else
    ((2 ^ fmt.mantissaBitsWithoutImplicit + f.fraction.toNat : ℕ) : ℚ) *
      (2 : ℚ) ^ ((f.exponent.toNat : ℤ) - (fmt.exponentBias : ℤ) -
        (fmt.mantissaBitsWithoutImplicit : ℤ))

theorem Fields.magnitude_nonneg {fmt : Format} (f : Fields fmt) : 0 ≤ f.magnitude := by
  unfold Fields.magnitude
  split_ifs <;>
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (zpow_pos (by norm_num) _))

theorem Fields.magnitude_zero_iff {fmt : Format} (f : Fields fmt) :
    f.magnitude = 0 ↔ f.exponent.toNat = 0 ∧ f.fraction.toNat = 0 := by
  have hp (k : ℤ) : (2 : ℚ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
  by_cases he : f.exponent.toNat = 0
  · simp [Fields.magnitude, he, mul_eq_zero, hp]
  · have hc : (0 : ℚ) < ((2 ^ fmt.mantissaBitsWithoutImplicit + f.fraction.toNat : ℕ) : ℚ) := by
      positivity
    have hn : ((2 ^ fmt.mantissaBitsWithoutImplicit + f.fraction.toNat : ℕ) : ℚ) ≠ 0 := hc.ne'
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hn
    simp [Fields.magnitude, he, mul_eq_zero, hn, hp]

/-- Infinity and NaN have no rational value, including no default value of zero. -/
def Fields.toRat {fmt : Format} (f : Fields fmt) : Option ℚ :=
  if f.exponent.toNat = exponentMax fmt then none
  else some (signed f.sign f.magnitude)

theorem Fields.toRat_none_iff {fmt : Format} (f : Fields fmt) :
    f.toRat = none ↔ f.exponent.toNat = exponentMax fmt := by
  unfold Fields.toRat
  split_ifs <;> simp_all

theorem Fields.toRat_some_iff {fmt : Format} (f : Fields fmt) :
    (∃ q, f.toRat = some q) ↔ f.IsFinite := by
  rw [f.finite_iff]
  have he := f.exponent.isLt
  have hle : f.exponent.toNat ≤ exponentMax fmt := by unfold exponentMax; omega
  by_cases h : f.exponent.toNat = exponentMax fmt
  · simp [Fields.toRat, h]
  · have hlt : f.exponent.toNat < exponentMax fmt := by omega
    simp [Fields.toRat, h, hlt]

theorem Fields.toRat_zero_iff {fmt : Format} (f : Fields fmt) :
    f.toRat = some 0 ↔ f.exponent.toNat = 0 ∧ f.fraction.toNat = 0 := by
  by_cases h : f.exponent.toNat = exponentMax fmt
  · have hz : f.exponent.toNat ≠ 0 := by rw [h]; exact (exponentMax_pos fmt).ne'
    simp [Fields.toRat, h, hz, (exponentMax_pos fmt).ne']
  · simp [Fields.toRat, h, signed_eq_zero, Fields.magnitude_zero_iff]

/-- The exponent-zero formula includes both zero signs as well as subnormals. -/
theorem Fields.toRat_exponent_zero {fmt : Format} (f : Fields fmt)
    (he : f.exponent.toNat = 0) :
    f.toRat = some (signed f.sign ((f.fraction.toNat : ℚ) *
      (2 : ℚ) ^ (1 - (fmt.exponentBias : ℤ) - (fmt.mantissaBitsWithoutImplicit : ℤ)))) := by
  have hm : (0 : ℕ) ≠ exponentMax fmt := (exponentMax_pos fmt).ne
  simp [Fields.toRat, Fields.magnitude, he, hm]

theorem Fields.toRat_normal {fmt : Format} (f : Fields fmt)
    (h0 : 0 < f.exponent.toNat) (hm : f.exponent.toNat < exponentMax fmt) :
    f.toRat = some (signed f.sign
      (((2 ^ fmt.mantissaBitsWithoutImplicit + f.fraction.toNat : ℕ) : ℚ) *
        (2 : ℚ) ^ ((f.exponent.toNat : ℤ) - (fmt.exponentBias : ℤ) -
          (fmt.mantissaBitsWithoutImplicit : ℤ)))) := by
  simp [Fields.toRat, Fields.magnitude, h0.ne', hm.ne]

def Fields.flipSign {fmt : Format} (f : Fields fmt) : Fields fmt :=
  { f with sign := -f.sign }

@[simp] theorem Fields.flipSign_flipSign {fmt : Format} (f : Fields fmt) :
    f.flipSign.flipSign = f := by
  rcases f with ⟨s, e, m⟩
  cases s <;> rfl

theorem Fields.toRat_flipSign {fmt : Format} (f : Fields fmt) :
    f.flipSign.toRat = f.toRat.map (fun q => -q) := by
  by_cases h : f.exponent.toNat = exponentMax fmt
  · simp [Fields.toRat, Fields.flipSign, h]
  · simp [Fields.toRat, Fields.flipSign, Fields.magnitude, h, signed_neg]

def classify {fmt : Format} (w : Word fmt) : Class := (unpack w).classify
def IsFinite {fmt : Format} (w : Word fmt) : Prop := (classify w).isFinite = true
def toRat {fmt : Format} (w : Word fmt) : Option ℚ := (unpack w).toRat
def flipSign {fmt : Format} (w : Word fmt) : Word fmt := pack (unpack w).flipSign

theorem classify_eq_iff {fmt : Format} (w : Word fmt) (c : Class) :
    classify w = c ↔ (unpack w).HasClass c := (unpack w).classify_eq_iff c

theorem finite_iff {fmt : Format} (w : Word fmt) :
    IsFinite w ↔ exponentField w < exponentMax fmt := (unpack w).finite_iff

theorem toRat_some_iff {fmt : Format} (w : Word fmt) :
    (∃ q, toRat w = some q) ↔ IsFinite w := (unpack w).toRat_some_iff

theorem toRat_none_iff {fmt : Format} (w : Word fmt) :
    toRat w = none ↔ exponentField w = exponentMax fmt := (unpack w).toRat_none_iff

theorem toRat_zero_iff {fmt : Format} (w : Word fmt) :
    toRat w = some 0 ↔ exponentField w = 0 ∧ fractionField w = 0 :=
  (unpack w).toRat_zero_iff

theorem toRat_zero_iff_classify {fmt : Format} (w : Word fmt) :
    toRat w = some 0 ↔ ∃ s, classify w = .zero s := by
  rw [toRat_zero_iff]
  constructor
  · rintro ⟨he, hf⟩
    refine ⟨(unpack w).sign, (classify_eq_iff w _).mpr ?_⟩
    exact ⟨rfl, he, hf⟩
  · rintro ⟨s, hs⟩
    have hc := (classify_eq_iff w (.zero s)).mp hs
    exact ⟨hc.2.1, hc.2.2⟩

theorem toRat_exponent_zero {fmt : Format} (w : Word fmt) (he : exponentField w = 0) :
    toRat w = some (signed (unpack w).sign ((fractionField w : ℚ) *
      (2 : ℚ) ^ (1 - (fmt.exponentBias : ℤ) - (fmt.mantissaBitsWithoutImplicit : ℤ)))) :=
  (unpack w).toRat_exponent_zero he

theorem toRat_normal {fmt : Format} (w : Word fmt)
    (h0 : 0 < exponentField w) (hm : exponentField w < exponentMax fmt) :
    toRat w = some (signed (unpack w).sign
      (((2 ^ fmt.mantissaBitsWithoutImplicit + fractionField w : ℕ) : ℚ) *
        (2 : ℚ) ^ ((exponentField w : ℤ) - (fmt.exponentBias : ℤ) -
          (fmt.mantissaBitsWithoutImplicit : ℤ)))) :=
  (unpack w).toRat_normal h0 hm

@[simp] theorem unpack_flipSign {fmt : Format} (w : Word fmt) :
    unpack (flipSign w) = (unpack w).flipSign := unpack_pack _

theorem flipSign_preserves_fields {fmt : Format} (w : Word fmt) :
    exponentField (flipSign w) = exponentField w ∧
      fractionField (flipSign w) = fractionField w := by
  simp [exponentField, fractionField, Fields.flipSign]

@[simp] theorem flipSign_flipSign {fmt : Format} (w : Word fmt) :
    flipSign (flipSign w) = w := by
  simp [flipSign]

theorem toRat_flipSign {fmt : Format} (w : Word fmt) :
    toRat (flipSign w) = (toRat w).map (fun q => -q) := by
  simpa [toRat] using (unpack w).toRat_flipSign

namespace Examples

def zero32 (s : Sign) : Word binary32 :=
  ofFields binary32 s 0 0 (by decide) (by decide)

def one32 : Word binary32 :=
  ofFields binary32 .positive 127 0 (by decide) (by decide)

def leastSubnormal32 : Word binary32 :=
  ofFields binary32 .positive 0 1 (by decide) (by decide)

def largestFinite32 : Word binary32 :=
  ofFields binary32 .positive 254 0x7fffff (by decide) (by decide)

def infinity32 (s : Sign) : Word binary32 :=
  ofFields binary32 s 255 0 (by decide) (by decide)

def nan32a : Word binary32 :=
  ofFields binary32 .positive 255 0x400001 (by decide) (by decide)

def nan32b : Word binary32 :=
  ofFields binary32 .positive 255 0x400002 (by decide) (by decide)

theorem zero32_classify (s : Sign) : classify (zero32 s) = .zero s := by
  norm_num [zero32, ofFields, classify, Fields.classify, exponentMax, binary32]

theorem zero32_value (s : Sign) : toRat (zero32 s) = some 0 := by
  rw [toRat_zero_iff]
  simp [zero32, ofFields, exponentField, fractionField]

theorem zero32_words :
    (zero32 .positive).toNat = 0x00000000 ∧ (zero32 .negative).toNat = 0x80000000 := by
  norm_num [zero32, ofFields, pack_toNat, Float.Model.UnpackedFloat.Sign.toBitVec, binary32]

theorem zero32_distinct : zero32 .positive ≠ zero32 .negative := by
  intro h
  have hs := congrArg (fun w : Word binary32 => (unpack w).sign) h
  simpa [zero32, ofFields] using hs

theorem one32_spec :
    one32.toNat = 0x3f800000 ∧ classify one32 = .normal .positive ∧ toRat one32 = some 1 := by
  norm_num [one32, ofFields, pack_toNat, Float.Model.UnpackedFloat.Sign.toBitVec, classify, toRat,
    Fields.classify, Fields.toRat, Fields.magnitude, exponentMax, signed,
    binary32, Float.Model.Format.exponentBias]

theorem negativeOne32_value : toRat (flipSign one32) = some (-1) := by
  rw [toRat_flipSign, one32_spec.2.2]
  rfl

theorem leastSubnormal32_spec :
    leastSubnormal32.toNat = 0x00000001 ∧
      classify leastSubnormal32 = .subnormal .positive ∧
      toRat leastSubnormal32 = some ((2 : ℚ) ^ (-149 : ℤ)) := by
  norm_num [leastSubnormal32, ofFields, pack_toNat, Float.Model.UnpackedFloat.Sign.toBitVec, classify, toRat,
    Fields.classify, Fields.toRat, Fields.magnitude, exponentMax, signed,
    binary32, Float.Model.Format.exponentBias]

theorem largestFinite32_spec :
    largestFinite32.toNat = 0x7f7fffff ∧ classify largestFinite32 = .normal .positive ∧
      toRat largestFinite32 = some (((2 : ℚ) ^ 24 - 1) * (2 : ℚ) ^ 104) := by
  norm_num [largestFinite32, ofFields, pack_toNat, Float.Model.UnpackedFloat.Sign.toBitVec, classify, toRat,
    Fields.classify, Fields.toRat, Fields.magnitude, exponentMax, signed,
    binary32, Float.Model.Format.exponentBias]

theorem infinity32_spec (s : Sign) :
    classify (infinity32 s) = .infinity s ∧ toRat (infinity32 s) = none := by
  norm_num [infinity32, ofFields, classify, toRat, Fields.classify, Fields.toRat,
    exponentMax, binary32]

theorem infinity32_words :
    (infinity32 .positive).toNat = 0x7f800000 ∧
      (infinity32 .negative).toNat = 0xff800000 := by
  norm_num [infinity32, ofFields, pack_toNat, Float.Model.UnpackedFloat.Sign.toBitVec, binary32]

theorem nan32_spec :
    nan32a.toNat = 0x7fc00001 ∧ nan32b.toNat = 0x7fc00002 ∧
      classify nan32a = .nan .positive 0x400001 ∧
      classify nan32b = .nan .positive 0x400002 ∧
      toRat nan32a = none ∧ toRat nan32b = none := by
  norm_num [nan32a, nan32b, ofFields, pack_toNat, Float.Model.UnpackedFloat.Sign.toBitVec, classify, toRat,
    Fields.classify, Fields.toRat, exponentMax, binary32]

theorem nan32_payloads_distinct : nan32a ≠ nan32b := by
  intro h
  have hf := congrArg (fun w : Word binary32 => fractionField w) h
  norm_num [fractionField, nan32a, nan32b, ofFields] at hf

def zero64 (s : Sign) : Word binary64 :=
  ofFields binary64 s 0 0 (by decide) (by decide)

def one64 : Word binary64 :=
  ofFields binary64 .positive 1023 0 (by decide) (by decide)

def leastSubnormal64 : Word binary64 :=
  ofFields binary64 .positive 0 1 (by decide) (by decide)

def largestFinite64 : Word binary64 :=
  ofFields binary64 .positive 2046 0xfffffffffffff (by decide) (by decide)

def infinity64 (s : Sign) : Word binary64 :=
  ofFields binary64 s 2047 0 (by decide) (by decide)

def nan64a : Word binary64 :=
  ofFields binary64 .positive 2047 0x8000000000001 (by decide) (by decide)

def nan64b : Word binary64 :=
  ofFields binary64 .positive 2047 0x8000000000002 (by decide) (by decide)

theorem zero64_classify (s : Sign) : classify (zero64 s) = .zero s := by
  norm_num [zero64, ofFields, classify, Fields.classify, exponentMax, binary64]

theorem zero64_value (s : Sign) : toRat (zero64 s) = some 0 := by
  rw [toRat_zero_iff]
  simp [zero64, ofFields, exponentField, fractionField]

theorem zero64_words :
    (zero64 .positive).toNat = 0x0000000000000000 ∧
      (zero64 .negative).toNat = 0x8000000000000000 := by
  norm_num [zero64, ofFields, pack_toNat, Float.Model.UnpackedFloat.Sign.toBitVec, binary64]

theorem zero64_distinct : zero64 .positive ≠ zero64 .negative := by
  intro h
  have hs := congrArg (fun w : Word binary64 => (unpack w).sign) h
  simpa [zero64, ofFields] using hs

theorem one64_spec :
    one64.toNat = 0x3ff0000000000000 ∧
      classify one64 = .normal .positive ∧ toRat one64 = some 1 := by
  norm_num [one64, ofFields, pack_toNat, Float.Model.UnpackedFloat.Sign.toBitVec, classify, toRat,
    Fields.classify, Fields.toRat, Fields.magnitude, exponentMax, signed,
    binary64, Float.Model.Format.exponentBias]

theorem negativeOne64_value : toRat (flipSign one64) = some (-1) := by
  rw [toRat_flipSign, one64_spec.2.2]
  rfl

theorem leastSubnormal64_spec :
    leastSubnormal64.toNat = 0x0000000000000001 ∧
      classify leastSubnormal64 = .subnormal .positive ∧
      toRat leastSubnormal64 = some ((2 : ℚ) ^ (-1074 : ℤ)) := by
  norm_num [leastSubnormal64, ofFields, pack_toNat, Float.Model.UnpackedFloat.Sign.toBitVec, classify, toRat,
    Fields.classify, Fields.toRat, Fields.magnitude, exponentMax, signed,
    binary64, Float.Model.Format.exponentBias]

theorem largestFinite64_spec :
    largestFinite64.toNat = 0x7fefffffffffffff ∧ classify largestFinite64 = .normal .positive ∧
      toRat largestFinite64 = some (((2 : ℚ) ^ 53 - 1) * (2 : ℚ) ^ 971) := by
  norm_num [largestFinite64, ofFields, pack_toNat, Float.Model.UnpackedFloat.Sign.toBitVec, classify, toRat,
    Fields.classify, Fields.toRat, Fields.magnitude, exponentMax, signed,
    binary64, Float.Model.Format.exponentBias]

theorem infinity64_spec (s : Sign) :
    classify (infinity64 s) = .infinity s ∧ toRat (infinity64 s) = none := by
  norm_num [infinity64, ofFields, classify, toRat, Fields.classify, Fields.toRat,
    exponentMax, binary64]

theorem infinity64_words :
    (infinity64 .positive).toNat = 0x7ff0000000000000 ∧
      (infinity64 .negative).toNat = 0xfff0000000000000 := by
  norm_num [infinity64, ofFields, pack_toNat, Float.Model.UnpackedFloat.Sign.toBitVec, binary64]

theorem nan64_spec :
    nan64a.toNat = 0x7ff8000000000001 ∧ nan64b.toNat = 0x7ff8000000000002 ∧
      classify nan64a = .nan .positive 0x8000000000001 ∧
      classify nan64b = .nan .positive 0x8000000000002 ∧
      toRat nan64a = none ∧ toRat nan64b = none := by
  norm_num [nan64a, nan64b, ofFields, pack_toNat, Float.Model.UnpackedFloat.Sign.toBitVec, classify, toRat,
    Fields.classify, Fields.toRat, exponentMax, binary64]

theorem nan64_payloads_distinct : nan64a ≠ nan64b := by
  intro h
  have hf := congrArg (fun w : Word binary64 => fractionField w) h
  norm_num [fractionField, nan64a, nan64b, ofFields] at hf

end Examples

end AdamW.BinaryFloat
