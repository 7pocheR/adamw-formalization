import AdamW.BinaryFloat
import Init.Data.Float.Model.Unpacked.Operations.Compare

/-!
# Strict comparison of finite binary64 words

The comparator uses the pinned pure unpacked-float model on the original raw
words. No word is repacked or replaced by a default rational value. Native
floating-point primitive correspondence is a separate question.
-/

namespace AdamW.BinaryFloat

/-- The pure binary64 comparison, including the model's exceptional cases.
The input type retains every raw word and both signs of zero. -/
def lt64 (a b : Word binary64) : Bool :=
  Float.Model.UnpackedFloat.lt
    (Float.Model.UnpackedFloat.unpack binary64 a)
    (Float.Model.UnpackedFloat.unpack binary64 b)

private def dyadic (mantissa : ℕ) (exponent : ℤ) : ℚ :=
  (mantissa : ℚ) * (2 : ℚ) ^ exponent

/-- The magnitude bounds derived from a binary64 unpack. At the minimum
exponent, both subnormal and normal significands are allowed. -/
private structure CanonicalMagnitude (mantissa : ℕ) (exponent : ℤ) : Prop where
  upper : mantissa < 2 ^ 53
  exponentLower : -1074 ≤ exponent
  normalLower : -1074 < exponent → 2 ^ 52 ≤ mantissa

private theorem dyadic_pos (m : ℕ) (e : ℤ) (hm : 0 < m) : 0 < dyadic m e := by
  exact mul_pos (by exact_mod_cast hm) (zpow_pos (by norm_num) _)

private theorem dyadic_lt_of_exponent_lt {ma mb : ℕ} {ea eb : ℤ}
    (ha : CanonicalMagnitude ma ea) (hb : CanonicalMagnitude mb eb)
    (he : ea < eb) : dyadic ma ea < dyadic mb eb := by
  have hu : (ma : ℚ) < (2 : ℚ) ^ 53 := by exact_mod_cast ha.upper
  have hl : (2 : ℚ) ^ 52 ≤ (mb : ℚ) := by
    exact_mod_cast hb.normalLower (lt_of_le_of_lt ha.exponentLower he)
  have hp : 0 < (2 : ℚ) ^ ea := zpow_pos (by norm_num) _
  have he' : ea + 1 ≤ eb := by omega
  calc
    dyadic ma ea < (2 : ℚ) ^ 53 * (2 : ℚ) ^ ea :=
      mul_lt_mul_of_pos_right hu hp
    _ = (2 : ℚ) ^ 52 * (2 : ℚ) ^ (ea + 1) := by
      rw [zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
      norm_num
      ring
    _ ≤ (2 : ℚ) ^ 52 * (2 : ℚ) ^ eb :=
      mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) he') (by positivity)
    _ ≤ dyadic mb eb :=
      mul_le_mul_of_nonneg_right hl (le_of_lt (zpow_pos (by norm_num) _))

private theorem dyadic_lt_iff {ma mb : ℕ} {ea eb : ℤ}
    (ha : CanonicalMagnitude ma ea) (hb : CanonicalMagnitude mb eb) :
    dyadic ma ea < dyadic mb eb ↔ ea < eb ∨ ea = eb ∧ ma < mb := by
  rcases lt_trichotomy ea eb with he | he | he
  · have hv := dyadic_lt_of_exponent_lt ha hb he
    simp [he, hv]
  · subst eb
    simp [dyadic, mul_lt_mul_iff_left₀ (zpow_pos (by norm_num : (0 : ℚ) < 2) ea)]
  · have hv := dyadic_lt_of_exponent_lt hb ha he
    simp [not_lt_of_gt he, ne_of_gt he, not_lt_of_gt hv]

private theorem lexicographic_lt_iff {ma mb : ℕ} {ea eb : ℤ}
    (ha : CanonicalMagnitude ma ea) (hb : CanonicalMagnitude mb eb) :
    (compare ea eb).then (compare ma mb) = .lt ↔ dyadic ma ea < dyadic mb eb := by
  rw [Ordering.then_eq_lt, compare_lt_iff_lt, compare_eq_iff_eq, compare_lt_iff_lt]
  exact (dyadic_lt_iff ha hb).symm

private theorem finite_positive_lt {ma mb : ℕ} {ea eb : ℤ}
    (hma : 0 < ma) (hmb : 0 < mb)
    (ha : CanonicalMagnitude ma ea) (hb : CanonicalMagnitude mb eb) :
    Float.Model.UnpackedFloat.lt (.finite .positive ma ea hma)
      (.finite .positive mb eb hmb) = decide (dyadic ma ea < dyadic mb eb) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare,
    beq_iff_eq, Option.some.injEq, decide_eq_true_eq] using lexicographic_lt_iff ha hb

private theorem finite_lt {ma mb : ℕ} {ea eb : ℤ} (sa sb : Sign)
    (hma : 0 < ma) (hmb : 0 < mb)
    (ha : CanonicalMagnitude ma ea) (hb : CanonicalMagnitude mb eb) :
    Float.Model.UnpackedFloat.lt (.finite sa ma ea hma) (.finite sb mb eb hmb) =
      decide (signed sa (dyadic ma ea) < signed sb (dyadic mb eb)) := by
  have hpa := dyadic_pos ma ea hma
  have hpb := dyadic_pos mb eb hmb
  cases sa with
  | positive =>
      cases sb with
      | positive => exact finite_positive_lt hma hmb ha hb
      | negative =>
          have hn : ¬ dyadic ma ea < -(dyadic mb eb) := by linarith
          simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare, signed, hn]
  | negative =>
      cases sb with
      | positive =>
          have hl : -(dyadic ma ea) < dyadic mb eb := by linarith
          simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare, signed, hl]
      | negative =>
          apply Bool.eq_iff_iff.mpr
          simpa only [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare,
            signed, beq_iff_eq, Option.some.injEq, Ordering.swap_then,
            Int.compare_swap, Nat.compare_swap, decide_eq_true_eq, neg_lt_neg_iff]
            using lexicographic_lt_iff hb ha

private def fieldMantissa (f : Fields binary64) : ℕ :=
  if f.exponent.toNat = 0 then f.fraction.toNat else 2 ^ 52 + f.fraction.toNat

private def fieldExponent (f : Fields binary64) : ℤ :=
  if f.exponent.toNat = 0 then -1074 else (f.exponent.toNat : ℤ) - 1075

private theorem field_canonical (f : Fields binary64) :
    CanonicalMagnitude (fieldMantissa f) (fieldExponent f) := by
  have hf : f.fraction.toNat < 2 ^ 52 := f.fraction.isLt
  by_cases he : f.exponent.toNat = 0
  · simp only [fieldMantissa, fieldExponent, if_pos he]
    refine ⟨lt_trans hf (by norm_num), le_rfl, ?_⟩
    intro h
    omega
  · simp only [fieldMantissa, fieldExponent, if_neg he]
    constructor
    · norm_num at hf ⊢
      omega
    · omega
    · intro _
      omega

private theorem field_magnitude (f : Fields binary64) :
    f.magnitude = dyadic (fieldMantissa f) (fieldExponent f) := by
  by_cases he : f.exponent.toNat = 0
  · simp only [Fields.magnitude, fieldMantissa, fieldExponent, if_pos he, dyadic]
    rfl
  · have hx : (f.exponent.toNat : ℤ) - (binary64.exponentBias : ℤ) -
        (binary64.mantissaBitsWithoutImplicit : ℤ) = (f.exponent.toNat : ℤ) - 1075 := by
      norm_num [binary64, Float.Model.Format.exponentBias]
      omega
    simp only [Fields.magnitude, fieldMantissa, fieldExponent, if_neg he, dyadic, hx]

private theorem field_mantissa_zero (f : Fields binary64) :
    fieldMantissa f = 0 ↔ f.exponent.toNat = 0 ∧ f.fraction.toNat = 0 := by
  by_cases he : f.exponent.toNat = 0
  · simp [fieldMantissa, he]
  · have hp : 0 < 2 ^ 52 + f.fraction.toNat := by positivity
    simp [fieldMantissa, he, hp.ne']

private theorem implicit_mantissa (f : BitVec 52) :
    (1#1 ++ f).toNat = 2 ^ 52 + f.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt f.isLt, Nat.shiftLeft_eq]
  simp

private theorem core_unpack_zero (w : Word binary64)
    (he : exponentField w = 0) (hm : fractionField w = 0) :
    Float.Model.UnpackedFloat.unpack binary64 w = .zero (unpack w).sign := by
  have hev : Float.Model.UnpackedFloat.unpackExponent w = 0#11 := by
    apply BitVec.eq_of_toNat_eq
    exact he
  have hmv : Float.Model.UnpackedFloat.unpackMantissa w = 0#52 := by
    apply BitVec.eq_of_toNat_eq
    exact hm
  simp [Float.Model.UnpackedFloat.unpack, hev, hmv, unpack]

private theorem core_unpack_finite (w : Word binary64)
    (hf : exponentField w < exponentMax binary64)
    (hm : 0 < fieldMantissa (unpack w)) :
    Float.Model.UnpackedFloat.unpack binary64 w =
      .finite (unpack w).sign (fieldMantissa (unpack w))
        (fieldExponent (unpack w)) hm := by
  have hmax : Float.Model.UnpackedFloat.unpackExponent w ≠ -1#11 := by
    intro h
    apply (ne_of_lt hf)
    exact congrArg BitVec.toNat h
  by_cases he : (unpack w).exponent.toNat = 0
  · have hev : Float.Model.UnpackedFloat.unpackExponent w = 0#11 := by
      apply BitVec.eq_of_toNat_eq
      exact he
    have hmv : Float.Model.UnpackedFloat.unpackMantissa w ≠ 0#52 := by
      intro h
      have hz : (unpack w).fraction.toNat = 0 := congrArg BitVec.toNat h
      have hmz : fieldMantissa (unpack w) = 0 := by simp [fieldMantissa, he, hz]
      omega
    simp only [Float.Model.UnpackedFloat.unpack, hmax, if_false, hev, if_true,
      hmv, dite_false, fieldMantissa, fieldExponent, if_pos he]
    rfl
  · have hev : Float.Model.UnpackedFloat.unpackExponent w ≠ 0#11 := by
      intro h
      exact he (congrArg BitVec.toNat h)
    simp only [Float.Model.UnpackedFloat.unpack, hmax, if_false, hev,
      fieldMantissa, fieldExponent, if_neg he, implicit_mantissa]
    rfl

/-- Concrete rational meanings of the two finite core constructors, with
canonical magnitude bounds attached to the nonzero case. -/
private inductive UnpackedRep : Float.Model.UnpackedFloat → ℚ → Prop where
  | zero (s : Sign) : UnpackedRep (.zero s) 0
  | finite (s : Sign) (m : ℕ) (e : ℤ) (hm : 0 < m)
      (hc : CanonicalMagnitude m e) :
      UnpackedRep (.finite s m e hm) (signed s (dyadic m e))

private theorem decoded_unpack (w : Word binary64) (q : ℚ)
    (hq : toRat w = some q) :
    UnpackedRep (Float.Model.UnpackedFloat.unpack binary64 w) q := by
  have hf := (finite_iff w).mp ((toRat_some_iff w).mp ⟨q, hq⟩)
  have hmax : (unpack w).exponent.toNat ≠ exponentMax binary64 := ne_of_lt hf
  have hv : signed (unpack w).sign (unpack w).magnitude = q := by
    simpa only [toRat, Fields.toRat, if_neg hmax, Option.some.injEq] using hq
  have hvalue : q = signed (unpack w).sign
      (dyadic (fieldMantissa (unpack w)) (fieldExponent (unpack w))) := by
    rw [← hv, field_magnitude]
  by_cases hm : fieldMantissa (unpack w) = 0
  · have hz := (field_mantissa_zero (unpack w)).mp hm
    have hqz : q = 0 := by
      rw [hvalue, hm]
      simp [dyadic]
    rw [core_unpack_zero w hz.1 hz.2, hqz]
    exact UnpackedRep.zero _
  · have hp := Nat.pos_of_ne_zero hm
    rw [core_unpack_finite w hf hp, hvalue]
    exact UnpackedRep.finite _ _ _ hp (field_canonical _)

private theorem unpacked_lt {a b : Float.Model.UnpackedFloat} {x y : ℚ}
    (ha : UnpackedRep a x) (hb : UnpackedRep b y) :
    Float.Model.UnpackedFloat.lt a b = decide (x < y) := by
  cases ha with
  | zero sa =>
      cases hb with
      | zero sb =>
          simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare]
      | finite sb mb eb hmb hcb =>
          have hp := dyadic_pos mb eb hmb
          cases sb <;>
            simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare,
              signed, hp, not_lt_of_gt hp]
  | finite sa ma ea hma hca =>
      cases hb with
      | zero sb =>
          have hp := dyadic_pos ma ea hma
          cases sa <;>
            simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare,
              signed, hp, not_lt_of_gt hp]
      | finite sb mb eb hmb hcb => exact finite_lt sa sb hma hmb hca hcb

/-- On every pair of finitely decoded raw binary64 words, pure model comparison
agrees with strict rational order. The decoding premises exclude infinity and
NaN without assigning either a default value; both zero signs are included. -/
theorem lt64_eq_decide (a b : Word binary64) (x y : ℚ)
    (ha : toRat a = some x) (hb : toRat b = some y) :
    lt64 a b = decide (x < y) :=
  unpacked_lt (decoded_unpack a x ha) (decoded_unpack b y hb)

end AdamW.BinaryFloat
