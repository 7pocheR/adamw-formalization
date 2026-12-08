import AdamW.EmpiricalV2ExpectedOptions
import AdamW.EmpiricalV2CoordinateGridChecks

/-! Synthetic option captures. No statement of actual execution. -/

namespace AdamW.EmpiricalV2.ExpectedOptionsChecks

open EmpiricalWire Decode

def options (rate decay : Scalar) : List Field :=
  [⟨"LR", .observed .options_after_parse (.number rate)⟩,
    ⟨"weightDecay", .observed .options_after_parse (.number decay)⟩]

def named (name : String) (e : Expectation) : V :=
  .object [("name", .string name), ("value", writeExpectation e)]

theorem expectation_tags :
    readExpectation (writeExpectation .nil) = some .nil ∧
    readExpectation (writeExpectation .unspecified) = some .unspecified ∧
    readExpectation (writeExpectation (.value (.boolean false))) =
      some (.value (.boolean false)) := by decide +kernel

theorem expectation_extra_rejected : readExpectation
    (.object [("extra", .null), ("tag", .string "nil")]) = none := by decide +kernel

theorem expectation_missing_value : readExpectation
    (.object [("tag", .string "value")]) = none := by decide +kernel

theorem ordered_expectations : readExpectedOptions (.array [named "LR" .unspecified,
    named "weightDecay" (.value (.number 0))]) =
      some [⟨"LR", .unspecified⟩, ⟨"weightDecay", .value (.number 0)⟩] := by decide +kernel

theorem duplicate_expectations_rejected : readExpectedOptions
    (.array [named "LR" .nil, named "LR" .nil]) = none := by decide +kernel

theorem reversed_expectations_rejected : readExpectedOptions
    (.array [named "weightDecay" .nil, named "LR" .nil]) = none := by decide +kernel

theorem exact_words_pass : gridOptionsMatch (options 0x3fb999999999999a 0)
    0x3fb999999999999a 0 [] = true := by decide +kernel

theorem one_bit_difference_rejected : gridOptionsMatch (options 0x3fb9999999999999 0)
    0x3fb999999999999a 0 [] = false := by decide +kernel

theorem signed_zero_difference_rejected : gridOptionsMatch (options 0 0)
    0x8000000000000000 0 [] = false := by decide +kernel

theorem identical_nan_words_match : matchingOption (options 0x7ff8000000000001 0)
    "LR" (.value (.number 0x7ff8000000000001)) = true := by decide +kernel

theorem nan_payload_difference_rejected : matchingOption (options 0x7ff8000000000001 0)
    "LR" (.value (.number 0x7ff8000000000002)) = false := by decide +kernel

theorem missing_no_default : gridOptionsMatch [] 0 0 [] = false := by decide +kernel

theorem unknown_no_default : gridOptionsMatch
    [⟨"LR", .unknown .legacyUnavailable⟩,
      ⟨"weightDecay", .observed .options_after_parse (.number 0)⟩] 0 0 [] = false := by decide +kernel

theorem nil_is_not_zero : matchingOption [⟨"LR", .observedNil .options_after_parse⟩]
    "LR" (.value (.number 0)) = false := by decide +kernel

theorem nil_is_not_absence : matchingOption [] "LR" .nil = false ∧
    matchingOption [⟨"LR", .observedNil .options_after_parse⟩] "LR" .nil = true := by decide +kernel

theorem false_is_not_nil : matchingOption
    [⟨"LR", .observed .options_after_parse (.boolean false)⟩] "LR" .nil = false := by decide +kernel

theorem wrong_site_rejected : matchingOption
    [⟨"LR", .observed .optimizer_before (.number 0)⟩] "LR" (.value (.number 0)) = false := by
  decide +kernel

theorem duplicates_not_selected : matchingOption
    [⟨"LR", .observed .options_after_parse (.number 0)⟩,
      ⟨"LR", .observed .options_after_parse (.number 0)⟩]
    "LR" (.value (.number 0)) = false := by decide +kernel

theorem unspecified_does_not_override_required :
    gridOptionsMatch [] 0 0 [⟨"LR", .unspecified⟩] = false := by decide +kernel

theorem additional_conflict_rejected : gridOptionsMatch (options 0 0)
    0 0 [⟨"LR", .value (.number 0x8000000000000000)⟩] = false := by decide +kernel

theorem unconstrained_absent_allowed : gridOptionsMatch (options 0 0)
    0 0 [⟨"unknownOption", .unspecified⟩] = true := by decide +kernel

def declaredCellMatch (rate decay : Scalar) : Option Bool := do
  let g ← readLoadedGrid (.array [CoordinateGridChecks.tenthSyntax])
    (.array [CoordinateGridChecks.positiveZeroSyntax])
  if h : 0 < g.rates.length ∧ 0 < g.decays.length then
    some (gridCellOptionsMatch (options rate decay) g ⟨0, h.1⟩ ⟨0, h.2⟩ [])
  else none

theorem declared_cell_acceptance : declaredCellMatch 0x3fb999999999999a 0 = some true := by
  decide +kernel

theorem declared_cell_mismatch :
    declaredCellMatch 0x3fb9999999999999 0 = some false ∧
    declaredCellMatch 0x3fb999999999999a 0x8000000000000000 = some false := by decide +kernel

end AdamW.EmpiricalV2.ExpectedOptionsChecks
