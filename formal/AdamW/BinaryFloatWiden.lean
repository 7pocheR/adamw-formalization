import AdamW.BinaryFloat

/-! Exact finite binary32-to-binary64 widening from the original packed
fields. The checker retains the supplied input and output words. Native
casts and the production of either supplied word remain separate. -/

namespace AdamW.BinaryFloat

private theorem widen_subnormal_bounds (m : Nat) (positive : 0 < m)
    (bounded : m < 2 ^ 23) :
    m.log2 < 23 ∧ 2 ^ 52 ≤ m * 2 ^ (52 - m.log2) ∧
      m * 2 ^ (52 - m.log2) < 2 ^ 53 := by
  have hk : m.log2 < 23 := (Nat.log2_lt positive.ne').mpr bounded
  have lower := Nat.log2_self_le positive.ne'
  have upper : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
  have cancel : 2 ^ m.log2 * 2 ^ (52 - m.log2) = (2 : Nat) ^ 52 := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have cancel' : 2 ^ (m.log2 + 1) * 2 ^ (52 - m.log2) = (2 : Nat) ^ 53 := by
    rw [← pow_add]
    congr 1
    omega
  refine ⟨hk, ?_, ?_⟩
  · calc
      (2 : Nat) ^ 52 = 2 ^ m.log2 * 2 ^ (52 - m.log2) := cancel.symm
      _ ≤ m * 2 ^ (52 - m.log2) := Nat.mul_le_mul_right _ lower
  · calc
      m * 2 ^ (52 - m.log2) < 2 ^ (m.log2 + 1) * 2 ^ (52 - m.log2) :=
        Nat.mul_lt_mul_of_pos_right upper (by positivity)
      _ = (2 : Nat) ^ 53 := cancel'

private theorem widen_dyadic_shift (m shift : Nat) (exponent : Int) :
    ((m * 2 ^ shift : Nat) : Rat) * (2 : Rat) ^ (exponent - (shift : Int)) =
      (m : Rat) * (2 : Rat) ^ exponent := by
  calc
    ((m * 2 ^ shift : Nat) : Rat) * (2 : Rat) ^ (exponent - (shift : Int)) =
        (m : Rat) * ((2 : Rat) ^ (shift : Int) *
          (2 : Rat) ^ (exponent - (shift : Int))) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_natCast, mul_assoc]
    _ = (m : Rat) * (2 : Rat) ^ ((shift : Int) + (exponent - (shift : Int))) := by
      rw [zpow_add₀ (by norm_num : (2 : Rat) ≠ 0)]
    _ = (m : Rat) * (2 : Rat) ^ exponent := by
      have cancel : (shift : Int) + (exponent - (shift : Int)) = exponent := by omega
      rw [cancel]

private def widenNormalFields (f : Fields binary32) : Fields binary64 where
  sign := f.sign
  exponent := BitVec.ofNatLT (f.exponent.toNat + 896) (by
    have h := f.exponent.isLt
    norm_num [binary32, binary64] at h ⊢
    omega)
  fraction := BitVec.ofNatLT (f.fraction.toNat * 2 ^ 29) (by
    have h := f.fraction.isLt
    norm_num [binary32, binary64] at h ⊢
    omega)

private def widenSubnormalFields (f : Fields binary32)
    (nonzero : f.fraction.toNat ≠ 0) : Fields binary64 where
  sign := f.sign
  exponent := BitVec.ofNatLT (874 + f.fraction.toNat.log2) (by
    have bounds := widen_subnormal_bounds f.fraction.toNat
      (Nat.pos_of_ne_zero nonzero) f.fraction.isLt
    norm_num [binary64]
    omega)
  fraction := BitVec.ofNatLT
    (f.fraction.toNat * 2 ^ (52 - f.fraction.toNat.log2) - 2 ^ 52) (by
      have bounds := widen_subnormal_bounds f.fraction.toNat
        (Nat.pos_of_ne_zero nonzero) f.fraction.isLt
      norm_num [binary64] at bounds ⊢
      omega)

private def widenFields (f : Fields binary32) : Fields binary64 :=
  if f.exponent.toNat = 0 then
    if nonzero : f.fraction.toNat = 0 then ⟨f.sign, 0, 0⟩
    else widenSubnormalFields f nonzero
  else widenNormalFields f

private theorem widenFields_sign (f : Fields binary32) :
    (widenFields f).sign = f.sign := by
  unfold widenFields
  split <;> first | rfl | (split <;> rfl)

private theorem widenFields_finite (f : Fields binary32) :
    (widenFields f).IsFinite := by
  rw [Fields.finite_iff]
  unfold widenFields
  split
  · split
    · change (0 : Nat) < 2047
      decide
    · rename_i nonzero
      have bounds := widen_subnormal_bounds f.fraction.toNat
        (Nat.pos_of_ne_zero nonzero) f.fraction.isLt
      change 874 + f.fraction.toNat.log2 < exponentMax binary64
      norm_num [exponentMax, binary64]
      omega
  · have h := f.exponent.isLt
    change f.exponent.toNat + 896 < exponentMax binary64
    norm_num [binary32, binary64, exponentMax] at h ⊢
    omega

private theorem widenNormalFields_magnitude (f : Fields binary32)
    (nonzero : f.exponent.toNat ≠ 0) :
    (widenNormalFields f).magnitude = f.magnitude := by
  have target_nonzero : (widenNormalFields f).exponent.toNat ≠ 0 := by
    change f.exponent.toNat + 896 ≠ 0
    omega
  simp only [Fields.magnitude, if_neg target_nonzero, if_neg nonzero]
  change (((2 ^ 52 + f.fraction.toNat * 2 ^ 29 : Nat) : Rat) *
      (2 : Rat) ^ (((f.exponent.toNat + 896 : Nat) : Int) - 1023 - 52)) =
    (((2 ^ 23 + f.fraction.toNat : Nat) : Rat) *
      (2 : Rat) ^ ((f.exponent.toNat : Int) - 127 - 23))
  have mantissa : 2 ^ 52 + f.fraction.toNat * 2 ^ 29 =
      (2 ^ 23 + f.fraction.toNat) * 2 ^ 29 := by
    rw [add_mul, ← pow_add]
  have exponent : ((f.exponent.toNat + 896 : Nat) : Int) - 1023 - 52 =
      ((f.exponent.toNat : Int) - 127 - 23) - (29 : Int) := by omega
  rw [mantissa, exponent]
  exact widen_dyadic_shift (2 ^ 23 + f.fraction.toNat) 29
    ((f.exponent.toNat : Int) - 127 - 23)

private theorem widenSubnormalFields_magnitude (f : Fields binary32)
    (zero_exponent : f.exponent.toNat = 0) (nonzero : f.fraction.toNat ≠ 0) :
    (widenSubnormalFields f nonzero).magnitude = f.magnitude := by
  have bounds := widen_subnormal_bounds f.fraction.toNat
    (Nat.pos_of_ne_zero nonzero) f.fraction.isLt
  have target_nonzero : (widenSubnormalFields f nonzero).exponent.toNat ≠ 0 := by
    change 874 + f.fraction.toNat.log2 ≠ 0
    omega
  simp only [Fields.magnitude, if_neg target_nonzero, if_pos zero_exponent]
  change (((2 ^ 52 +
      (f.fraction.toNat * 2 ^ (52 - f.fraction.toNat.log2) - 2 ^ 52) : Nat) : Rat) *
      (2 : Rat) ^ (((874 + f.fraction.toNat.log2 : Nat) : Int) - 1023 - 52)) =
    ((f.fraction.toNat : Rat) * (2 : Rat) ^ (-149 : Int))
  rw [Nat.add_sub_of_le bounds.2.1]
  have exponent : ((874 + f.fraction.toNat.log2 : Nat) : Int) - 1023 - 52 =
      (-149 : Int) - ((52 - f.fraction.toNat.log2 : Nat) : Int) := by omega
  rw [exponent]
  exact widen_dyadic_shift f.fraction.toNat (52 - f.fraction.toNat.log2) (-149)

private theorem widenFields_magnitude (f : Fields binary32) :
    (widenFields f).magnitude = f.magnitude := by
  unfold widenFields
  split
  · rename_i zero_exponent
    split
    · rename_i zero_fraction
      exact ((Fields.magnitude_zero_iff _).mpr ⟨rfl, rfl⟩).trans
        ((Fields.magnitude_zero_iff f).mpr ⟨zero_exponent, zero_fraction⟩).symm
    · rename_i nonzero
      exact widenSubnormalFields_magnitude f zero_exponent nonzero
  · rename_i nonzero
    exact widenNormalFields_magnitude f nonzero

private theorem widenFields_toRat (f : Fields binary32) (finite : f.IsFinite) :
    (widenFields f).toRat = f.toRat := by
  have input_ne := ((Fields.finite_iff f).mp finite).ne
  have output_ne := ((Fields.finite_iff (widenFields f)).mp (widenFields_finite f)).ne
  simp only [Fields.toRat, if_neg input_ne, if_neg output_ne,
    widenFields_sign, widenFields_magnitude]

/-- Executable exact field widening. A nonfinite input has no accepted
output; no NaN payload or infinity is assigned a rational value. -/
def widen32To64 (input : Word binary32) : Option (Word binary64) :=
  if exponentField input = exponentMax binary32 then none
  else some (pack (widenFields (unpack input)))

/-- Check the widening against both supplied raw words. Equal numerical
values with different zero signs do not satisfy this check. -/
def checkWiden (input : Word binary32) (output : Word binary64) : Bool :=
  decide (widen32To64 input = some output)

theorem checkWiden_iff (input : Word binary32) (output : Word binary64) :
    checkWiden input output = true ↔ widen32To64 input = some output := by
  simp [checkWiden]

theorem widen32To64_none_iff (input : Word binary32) :
    widen32To64 input = none ↔ toRat input = none := by
  rw [toRat_none_iff]
  simp [widen32To64]

/-- Every finite binary32 input has an output of the executable conversion. -/
theorem widen32To64_total (input : Word binary32) (finite : IsFinite input) :
    ∃ output, widen32To64 input = some output := by
  have nonexceptional := ((finite_iff input).mp finite).ne
  exact ⟨pack (widenFields (unpack input)), by simp [widen32To64, nonexceptional]⟩

theorem widen32To64_sound (input : Word binary32) (output : Word binary64)
    (converted : widen32To64 input = some output) :
    IsFinite input ∧ IsFinite output ∧ toRat output = toRat input ∧
      (unpack output).sign = (unpack input).sign := by
  unfold widen32To64 at converted
  split at converted
  · cases converted
  · rename_i nonexceptional
    have finite : IsFinite input := by
      rw [finite_iff]
      have bounded := (field_bounds input).2.1
      unfold exponentMax at nonexceptional ⊢
      omega
    have output_eq := Option.some.inj converted
    subst output
    refine ⟨finite, ?_, ?_, ?_⟩
    · change (unpack (pack (widenFields (unpack input)))).IsFinite
      rw [unpack_pack]
      exact widenFields_finite (unpack input)
    · simpa only [toRat, unpack_pack] using widenFields_toRat (unpack input) finite
    · simp only [unpack_pack, widenFields_sign]

/-- Finiteness, exact rational value and sign all follow from checking the
two supplied words against the executable widening. -/
theorem checkWiden_sound (input : Word binary32) (output : Word binary64)
    (checked : checkWiden input output = true) :
    IsFinite input ∧ IsFinite output ∧ toRat output = toRat input ∧
      (unpack output).sign = (unpack input).sign :=
  widen32To64_sound input output ((checkWiden_iff input output).mp checked)

theorem checkWiden_complete (input : Word binary32) (output : Word binary64)
    (converted : widen32To64 input = some output) : checkWiden input output = true :=
  (checkWiden_iff input output).mpr converted

theorem checkWiden_total (input : Word binary32) (finite : IsFinite input) :
    ∃ output, checkWiden input output = true := by
  obtain ⟨output, converted⟩ := widen32To64_total input finite
  exact ⟨output, checkWiden_complete input output converted⟩

/-- The full preservation conclusion holds for every finite input, without
an assumed conversion result or desired value equality. -/
theorem widen32To64_finite_exact (input : Word binary32) (finite : IsFinite input) :
    ∃ output, widen32To64 input = some output ∧ IsFinite output ∧
      toRat output = toRat input ∧ (unpack output).sign = (unpack input).sign := by
  obtain ⟨output, converted⟩ := widen32To64_total input finite
  exact ⟨output, converted, (widen32To64_sound input output converted).2⟩

theorem checkWiden_value (input : Word binary32) (output : Word binary64) (q : Rat)
    (checked : checkWiden input output = true) (decoded : toRat input = some q) :
    toRat output = some q :=
  (checkWiden_sound input output checked).2.2.1.trans decoded

theorem checkWiden_reject_nonfinite (input : Word binary32) (output : Word binary64)
    (exceptional : toRat input = none) : checkWiden input output = false := by
  have rejected := (widen32To64_none_iff input).mpr exceptional
  simp [checkWiden, rejected]

end AdamW.BinaryFloat
