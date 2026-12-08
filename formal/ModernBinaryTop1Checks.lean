import ModernBinaryTop1

/-!
Concrete binary32 regressions for the exact score decoder and its Top1
connection. Every score is an IEEE binary32 interchange word passed to
FloatLib's `ExecFloat.Binary.ofNatBits`, or a FloatLib zero or infinity
constructor. Each expected result is checked by kernel evaluation of the
actual decoder, scan and Top1 functions; no decoded rational row is supplied
to them as an input.

Words used: `0x3F800000` = 1, `0x40000000` = 2, `0x40400000` = 3,
`0x40A00000` = 5, `0xBF800000` = -1, `0xC0000000` = -2, `0xC0400000` = -3,
`0x00000000` = +0, `0x80000000` = -0, `0x7F800000` = +infinity,
`0xFF800000` = -infinity and `0x7FC00000` = a quiet NaN.
-/

namespace ModernBinaryTop1

open Spec TorchLean TorchLean.Tensor

/-- The binary32 value with the given 32-bit interchange word. -/
private def word (bits : Nat) : Binary32 :=
  FloatLib.Floats.ExecFloat.Binary.ofNatBits bits

/-- The class selected by the existing Top1 interface, if any. -/
private def selected? (row : ModernTop1.ScoreRow) : Option (Fin 10) :=
  match ModernTop1.rowTop1 row with
  | .ok selected => some selected
  | .error _ => none

/-- Whether the existing Top1 interface rejected the row as nonfinite. -/
private def rejectedNonfinite (row : ModernTop1.ScoreRow) : Bool :=
  match ModernTop1.rowTop1 row with
  | .error .nonfinite => true
  | _ => false

/-- Whether the existing Top1 interface rejected the row as empty. -/
private def rejectedEmpty (row : ModernTop1.ScoreRow) : Bool :=
  match ModernTop1.rowTop1 row with
  | .error .empty => true
  | _ => false

/-- The reported class count of a wrong-length row, if that was the failure. -/
private def wrongCount? (row : ModernTop1.ScoreRow) : Option Nat :=
  match ModernTop1.rowTop1 row with
  | .error (.wrongClassCount actual) => some actual
  | _ => none

/-- Scores 1, 3, 2, +0, -1, 1, 2, -2, 1, +0. -/
private def baseRow : Array Binary32 :=
  #[word 0x3F800000, word 0x40400000, word 0x40000000, word 0x00000000,
    word 0xBF800000, word 0x3F800000, word 0x40000000, word 0xC0000000,
    word 0x3F800000, word 0x00000000]

/-- The base row with entry five changed from 1 to 5. -/
private def changedRow : Array Binary32 :=
  #[word 0x3F800000, word 0x40400000, word 0x40000000, word 0x00000000,
    word 0xBF800000, word 0x40A00000, word 0x40000000, word 0xC0000000,
    word 0x3F800000, word 0x00000000]

/-- Scores -1, -0, +0, -2, -3, -1, -2, -1, -3, -2. -/
private def negZeroFirstRow : Array Binary32 :=
  #[word 0xBF800000, word 0x80000000, word 0x00000000, word 0xC0000000,
    word 0xC0400000, word 0xBF800000, word 0xC0000000, word 0xBF800000,
    word 0xC0400000, word 0xC0000000]

/-- Scores -1, +0, -0, -2, -3, -1, -2, -1, -3, -2. -/
private def posZeroFirstRow : Array Binary32 :=
  #[word 0xBF800000, word 0x00000000, word 0x80000000, word 0xC0000000,
    word 0xC0400000, word 0xBF800000, word 0xC0000000, word 0xBF800000,
    word 0xC0400000, word 0xC0000000]

/-- A quiet NaN at index zero, followed by finite scores. -/
private def nanFirstRow : Array Binary32 :=
  #[word 0x7FC00000, word 0x3F800000, word 0x40400000, word 0x40000000,
    word 0x00000000, word 0xBF800000, word 0x3F800000, word 0x40000000,
    word 0xC0000000, word 0x3F800000]

/-- Negative finite scores with a quiet NaN at index four. Reading that NaN
as zero would make index four the maximum. -/
private def nanLaterRow : Array Binary32 :=
  #[word 0xBF800000, word 0xC0000000, word 0xC0400000, word 0xC0000000,
    word 0x7FC00000, word 0xBF800000, word 0xC0000000, word 0xC0400000,
    word 0xBF800000, word 0xC0000000]

/-- Positive infinity at index two. -/
private def posInfRow : Array Binary32 :=
  #[word 0x3F800000, word 0x40400000, word 0x7F800000, word 0x40000000,
    word 0x00000000, word 0xBF800000, word 0x3F800000, word 0x40000000,
    word 0xC0000000, word 0x3F800000]

/-- Negative infinity at index zero. -/
private def negInfRow : Array Binary32 :=
  #[word 0xFF800000, word 0xBF800000, word 0xC0000000, word 0xC0400000,
    word 0xC0000000, word 0xBF800000, word 0xC0000000, word 0xC0400000,
    word 0xBF800000, word 0xC0000000]

/-! ## Exact decoding of actual words -/

theorem decoded_base_check :
    decodeScores baseRow = some #[1, 3, 2, 0, -1, 1, 2, -2, 1, 0] := by
  decide +kernel

theorem decoded_signed_zero_check :
    decodeScores negZeroFirstRow = some #[-1, 0, 0, -2, -3, -1, -2, -1, -3, -2] := by
  decide +kernel

theorem nonfinite_words_check :
    FloatLib.Floats.ExecFloat.Binary.toRat? (word 0x7FC00000) = none ∧
      FloatLib.Floats.ExecFloat.Binary.toRat? (word 0x7F800000) = none ∧
      FloatLib.Floats.ExecFloat.Binary.toRat? (word 0xFF800000) = none ∧
      FloatLib.Floats.ExecFloat.Binary.isNaN (word 0x7FC00000) = true ∧
      FloatLib.Floats.ExecFloat.Binary.isInfinite (word 0x7F800000) = true ∧
      FloatLib.Floats.ExecFloat.Binary.isInfinite (word 0xFF800000) = true := by
  decide +kernel

/-- The words used for infinities are FloatLib's infinity constructors. -/
theorem infinity_constructor_check :
    (FloatLib.Floats.ExecFloat.Binary.infinity? false : Option Binary32) =
        some (word 0x7F800000) ∧
      (FloatLib.Floats.ExecFloat.Binary.infinity? true : Option Binary32) =
        some (word 0xFF800000) := by
  decide +kernel

/-- FloatLib's signed zeros are distinct words with the same exact value, and
neither is strictly below the other. -/
theorem signed_zero_constructor_check :
    (FloatLib.Floats.ExecFloat.Binary.zero true : Binary32) = word 0x80000000 ∧
      (FloatLib.Floats.ExecFloat.Binary.zero false : Binary32) = word 0x00000000 ∧
      word 0x80000000 ≠ word 0x00000000 ∧
      FloatLib.Floats.ExecFloat.Binary.toRat? (word 0x80000000) = some 0 ∧
      FloatLib.Floats.ExecFloat.Binary.toRat? (word 0x00000000) = some 0 ∧
      ¬ (word 0x80000000 < word 0x00000000) ∧
      ¬ (word 0x00000000 < word 0x80000000) := by
  decide +kernel

/-! ## Top1 decisions -/

/-- Changing one stored score changes the selected class. -/
theorem changed_maximum_check :
    selected? (scoreRow baseRow) = some 1 ∧
      selected? (scoreRow changedRow) = some 5 := by
  decide +kernel

/-- A tie between -0 and +0 keeps the first maximum, in either order, both in
the binary scan and in the Top1 decision. -/
theorem signed_zero_tie_check :
    Metrics.Internal.maxIndex? negZeroFirstRow = some 1 ∧
      Metrics.Internal.maxIndex? posZeroFirstRow = some 1 ∧
      selected? (scoreRow negZeroFirstRow) = some 1 ∧
      selected? (scoreRow posZeroFirstRow) = some 1 := by
  decide +kernel

/-- The general scan theorem, instantiated at the decoded tie row. -/
theorem signed_zero_scan_check :
    Metrics.Internal.maxIndex? negZeroFirstRow =
      Metrics.Internal.maxIndex? (#[-1, 0, 0, -2, -3, -1, -2, -1, -3, -2] : Array ℚ) :=
  maxIndex_decodeScores decoded_signed_zero_check

/-- NaN and infinities reject the row with the nonfinite status. -/
theorem nonfinite_rejection_check :
    rejectedNonfinite (scoreRow nanFirstRow) = true ∧
      rejectedNonfinite (scoreRow nanLaterRow) = true ∧
      rejectedNonfinite (scoreRow posInfRow) = true ∧
      rejectedNonfinite (scoreRow negInfRow) = true ∧
      decodeScores nanLaterRow = none ∧
      decodeScores posInfRow = none := by
  decide +kernel

/-- Without the decoder, the binary scan alone would still return an index:
the first entry when it is a NaN, the position of +infinity, and the first
finite entry after -infinity. -/
theorem raw_binary_scan_check :
    Metrics.Internal.maxIndex? nanFirstRow = some 0 ∧
      Metrics.Internal.maxIndex? nanLaterRow = some 0 ∧
      Metrics.Internal.maxIndex? posInfRow = some 2 ∧
      Metrics.Internal.maxIndex? negInfRow = some 1 := by
  decide +kernel

/-- Empty and wrong-length finite rows keep the existing failure statuses with
their original class count; a nonfinite entry is reported first. -/
theorem class_count_check :
    rejectedEmpty (scoreRow (#[] : Array Binary32)) = true ∧
      wrongCount? (scoreRow #[word 0x3F800000, word 0x40000000]) = some 2 ∧
      rejectedNonfinite (scoreRow #[word 0x7FC00000, word 0x3F800000]) = true := by
  decide +kernel

/-- The typed ten-class tensor path agrees with the TorchLean argmax on the
binary tensor and rejects a stored NaN. -/
theorem typed_tensor_check :
    selected? (tensorRow (Tensor.from negZeroFirstRow)) = some 1 ∧
      (Metrics.argmax? (Tensor.from negZeroFirstRow : Tensor Binary32 [10])).map
        Fin.val = some 1 ∧
      rejectedNonfinite (tensorRow (Tensor.from nanLaterRow)) = true := by
  decide +kernel

end ModernBinaryTop1
