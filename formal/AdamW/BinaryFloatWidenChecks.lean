import AdamW.BinaryFloatWiden

/-! Synthetic boundary checks for exact field widening. Original input and
output words are compared directly; these are not native cast observations. -/

namespace AdamW.BinaryFloat.WidenChecks

open Examples

def smallestSubnormalInput (s : Sign) : Word binary32 :=
  ofFields binary32 s 0 1 (by decide) (by decide)

def smallestSubnormalOutput (s : Sign) : Word binary64 :=
  ofFields binary64 s 874 0 (by decide) (by decide)

def largestSubnormalInput (s : Sign) : Word binary32 :=
  ofFields binary32 s 0 (2 ^ 23 - 1) (by decide) (by decide)

def largestSubnormalOutput (s : Sign) : Word binary64 :=
  ofFields binary64 s 896 (2 ^ 52 - 2 ^ 30) (by decide) (by decide)

def leastNormalInput (s : Sign) : Word binary32 :=
  ofFields binary32 s 1 0 (by decide) (by decide)

def leastNormalOutput (s : Sign) : Word binary64 :=
  ofFields binary64 s 897 0 (by decide) (by decide)

def largestFiniteInput (s : Sign) : Word binary32 :=
  ofFields binary32 s 254 (2 ^ 23 - 1) (by decide) (by decide)

def largestFiniteOutput (s : Sign) : Word binary64 :=
  ofFields binary64 s 1150 (2 ^ 52 - 2 ^ 29) (by decide) (by decide)

theorem preserves_zero_sign (s : Sign) :
    widen32To64 (zero32 s) = some (zero64 s) ∧
      checkWiden (zero32 s) (zero64 s) = true := by
  cases s <;> decide +kernel

theorem widens_smallest_subnormal (s : Sign) :
    widen32To64 (smallestSubnormalInput s) = some (smallestSubnormalOutput s) ∧
      checkWiden (smallestSubnormalInput s) (smallestSubnormalOutput s) = true := by
  cases s <;> decide +kernel

theorem widens_largest_subnormal (s : Sign) :
    widen32To64 (largestSubnormalInput s) = some (largestSubnormalOutput s) ∧
      checkWiden (largestSubnormalInput s) (largestSubnormalOutput s) = true := by
  cases s <;> decide +kernel

theorem widens_least_normal (s : Sign) :
    widen32To64 (leastNormalInput s) = some (leastNormalOutput s) ∧
      checkWiden (leastNormalInput s) (leastNormalOutput s) = true := by
  cases s <;> decide +kernel

theorem widens_largest_finite (s : Sign) :
    widen32To64 (largestFiniteInput s) = some (largestFiniteOutput s) ∧
      checkWiden (largestFiniteInput s) (largestFiniteOutput s) = true := by
  cases s <;> decide +kernel

theorem widens_signed_one :
    checkWiden one32 one64 = true ∧
      checkWiden (flipSign one32) (flipSign one64) = true := by
  decide +kernel

/-- This subnormal has a nonzero fraction after normalization. -/
theorem widens_three_subnormal_units :
    checkWiden
      (ofFields binary32 .positive 0 3 (by decide) (by decide))
      (ofFields binary64 .positive 875 (2 ^ 51) (by decide) (by decide)) = true := by
  decide +kernel

/-- Both decoders report zero, but the original output has the wrong sign. -/
theorem rejects_wrong_zero_sign :
    toRat (zero32 .negative) = some 0 ∧
      toRat (zero64 .positive) = some 0 ∧
      checkWiden (zero32 .negative) (zero64 .positive) = false ∧
      checkWiden (zero32 .positive) (zero64 .negative) = false := by
  exact ⟨zero32_value .negative, zero64_value .positive, by decide +kernel⟩

theorem rejects_wrong_finite_output :
    checkWiden one32
      (ofFields binary64 .positive 1023 1 (by decide) (by decide)) = false := by
  decide +kernel

theorem rejects_nonfinite_inputs :
    widen32To64 nan32a = none ∧ widen32To64 nan32b = none ∧
      widen32To64 (flipSign nan32a) = none ∧
      widen32To64 (infinity32 .positive) = none ∧
      widen32To64 (infinity32 .negative) = none ∧
      checkWiden nan32a nan64a = false ∧
      checkWiden (infinity32 .positive) (infinity64 .positive) = false ∧
      checkWiden (infinity32 .negative) (infinity64 .negative) = false := by
  decide +kernel

theorem rejects_nonfinite_outputs :
    checkWiden one32 nan64a = false ∧
      checkWiden one32 (infinity64 .positive) = false ∧
      checkWiden one32 (infinity64 .negative) = false := by
  decide +kernel

end AdamW.BinaryFloat.WidenChecks
