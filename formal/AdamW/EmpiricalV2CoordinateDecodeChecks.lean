import AdamW.EmpiricalV2CoordinateDecode

/-! Synthetic coordinate records. These do not represent measured results. -/

namespace AdamW.EmpiricalV2.CoordinateDecodeChecks

open EmpiricalWire Decode

def fraction (num den : String) : V :=
  .object [("den", .string den), ("num", .string num)]

def coordinateSyntax (nominal : V) (token relation : String) (word : Scalar) : V :=
  .object [("expected", writeM word), ("nominal", nominal),
    ("relation", .string relation), ("token", .string token)]

def tenth : CoordinateRecord := ⟨1 / 10, "0.1", .exact, 0x3fb999999999999a⟩

theorem tenth_read : readCoordinateRecord
    (coordinateSyntax (fraction "1" "10") "0.1" "exact" tenth.expected) = some tenth := by
  decide +kernel

theorem tenth_checked : (checkCoordinate tenth).isSome = true := by decide +kernel

theorem tenth_word_not_nominal : BinaryFloat.toRat tenth.expected ≠ some tenth.nominal := by
  decide +kernel

theorem negative_tenth :
    (checkCoordinate ⟨-1 / 10, "-0.1", .exact, 0xbfb999999999999a⟩).isSome = true := by
  decide +kernel

theorem plus_tenth :
    (checkCoordinate {tenth with token := "+0.1"}).isSome = true := by decide +kernel

theorem approximate_token : (checkCoordinate
    {tenth with token := "0.10000000000000001", relation := .approximate}).isSome = true := by
  decide +kernel

theorem exact_mismatch : checkCoordinate
    {tenth with token := "0.10000000000000001"} = none := by decide +kernel

theorem approximate_equal_rejected : checkCoordinate
    {tenth with relation := .approximate} = none := by decide +kernel

theorem wrong_word : checkCoordinate
    {tenth with expected := 0x3fb9999999999999} = none := by decide +kernel

theorem negative_zero :
    (checkCoordinate ⟨0, "-0", .exact, 0x8000000000000000⟩).isSome = true := by
  decide +kernel

theorem zero_sign_mismatch : checkCoordinate ⟨0, "-0", .exact, 0⟩ = none ∧
    checkCoordinate ⟨0, "+0", .exact, 0x8000000000000000⟩ = none := by decide +kernel

theorem underflow_positive :
    (checkCoordinate ⟨0, "1e-324", .approximate, 0⟩).isSome = true := by decide +kernel

theorem underflow_negative :
    (checkCoordinate ⟨0, "-1e-324", .approximate, 0x8000000000000000⟩).isSome = true := by
  decide +kernel

def midpoint : String := "1.00000000000000011102230246251565404236316680908203125"

theorem midpoint_even :
    (checkCoordinate ⟨1, midpoint, .approximate, 0x3ff0000000000000⟩).isSome = true := by
  decide +kernel

theorem midpoint_odd_rejected :
    checkCoordinate ⟨1, midpoint, .approximate, 0x3ff0000000000001⟩ = none := by
  decide +kernel

theorem malformed_tokens :
    (["", "+", "-", "00", "01.2", "1e01", "1e-00", ".1", "1.",
      " 1", "1 ", "nan", "inf", "0x1", "--1"].map readCoordinateToken) =
      List.replicate 15 none := by decide +kernel

theorem valid_spelling :
    (["-0", "+0", "0.00", "1e0", "1E+0", "1e-0", "-1.00E-2"].map
      (fun s => (readCoordinateToken s).isSome)) = List.replicate 7 true := by decide +kernel

theorem exceptional_rejected :
    checkCoordinate {tenth with expected := 0x7ff0000000000000} = none ∧
    checkCoordinate {tenth with expected := 0x7ff8000000000001} = none := by decide +kernel

theorem over_maximum : checkCoordinate ⟨0, "1e309", .approximate, 0x7fefffffffffffff⟩ =
    none := by decide +kernel

theorem unreduced_nominal : readCoordinateRecord
    (coordinateSyntax (fraction "2" "20") "0.1" "exact" tenth.expected) = none := by decide +kernel

theorem unknown_relation : readCoordinateRecord
    (coordinateSyntax (fraction "1" "10") "0.1" "close" tenth.expected) = none := by decide +kernel

theorem missing_field : readCoordinateRecord (.object [
    ("expected", writeM tenth.expected), ("nominal", fraction "1" "10"),
    ("token", .string "0.1")]) = none := by decide +kernel

theorem duplicate_field : readCoordinateRecord (.object [
    ("expected", writeM tenth.expected), ("nominal", fraction "1" "10"),
    ("relation", .string "exact"), ("token", .string "0.1"),
    ("token", .string "0.1")]) = none := by decide +kernel

theorem extra_field : readCoordinateRecord (.object [
    ("expected", writeM tenth.expected), ("nominal", fraction "1" "10"),
    ("other", .null), ("relation", .string "exact"), ("token", .string "0.1")]) = none := by
  decide +kernel

theorem checked_original_and_rounding (c : CoordinateRecord) (t : SignedDecimal)
    (h : checkCoordinate c = some t) :
    t.render = c.token ∧ relationHolds c t ∧ SignedNearest t c.expected :=
  ⟨(checkCoordinate_original _ _ h).1, (checkCoordinate_original _ _ h).2,
    checkCoordinate_rounding _ _ h⟩

theorem complete_coordinate_read :
    (readCheckedCoordinate
      (coordinateSyntax (fraction "1" "10") "0.1" "exact" tenth.expected)).map Prod.fst =
        some tenth := by decide +kernel

theorem numerical_failure_retains_structural_record :
    readCoordinateRecord (coordinateSyntax (fraction "1" "10") "0.1" "exact"
      0x7ff8000000000001) = some {tenth with expected := 0x7ff8000000000001} ∧
    readCheckedCoordinate (coordinateSyntax (fraction "1" "10") "0.1" "exact"
      0x7ff8000000000001) = none := by decide +kernel

end AdamW.EmpiricalV2.CoordinateDecodeChecks
