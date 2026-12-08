import AdamW.EmpiricalV2CoordinateGrid
import AdamW.EmpiricalV2CoordinateDecodeChecks

/-! Synthetic expected axes, not experimental observations. -/

namespace AdamW.EmpiricalV2.CoordinateGridChecks

open EmpiricalWire Decode CoordinateDecodeChecks

def tenthSyntax : V := coordinateSyntax (fraction "1" "10") "0.1" "exact" tenth.expected
def roundedTenthSyntax : V := coordinateSyntax (fraction "1" "10")
  "0.10000000000000001" "approximate" tenth.expected
def positiveZeroSyntax : V := coordinateSyntax (fraction "0" "1") "0" "exact" 0
def negativeZeroSyntax : V := coordinateSyntax (fraction "0" "1") "-0" "exact" 0x8000000000000000

theorem exact_loaded_tenth : (readLoadedCoordinate tenthSyntax).map LoadedCoordinate.loaded =
    some (3602879701896397 / 36028797018963968) := by decide +kernel

theorem retained_nominal_tenth :
    (readLoadedCoordinate tenthSyntax).map (fun c => c.declared.nominal) = some (1 / 10) := by
  decide +kernel

theorem loaded_not_nominal : (readLoadedCoordinate tenthSyntax).map
    (fun c => decide (c.loaded = c.declared.nominal)) = some false := by decide +kernel

theorem axis_order : (readLoadedAxis (.array [tenthSyntax, positiveZeroSyntax])).map
    (fun cs => cs.map (fun c => c.declared.token)) = some ["0.1", "0"] := by decide +kernel

theorem signed_zero_collision :
    (readLoadedAxis (.array [positiveZeroSyntax, negativeZeroSyntax])).map collisionPositions =
      some {0, 1} := by decide +kernel

theorem equal_word_distinct_tokens_collision :
    (readLoadedAxis (.array [tenthSyntax, roundedTenthSyntax])).map collisionPositions =
      some {0, 1} := by decide +kernel

theorem all_colliding_positions : (readLoadedAxis
    (.array [positiveZeroSyntax, tenthSyntax, negativeZeroSyntax, roundedTenthSyntax,
      positiveZeroSyntax])).map collisionPositions = some {0, 1, 2, 3, 4} := by decide +kernel

theorem collision_preserves_multiplicity : (readLoadedAxis
    (.array [tenthSyntax, tenthSyntax])).map List.length = some 2 := by decide +kernel

theorem no_collisions :
    (readLoadedAxis (.array [tenthSyntax, positiveZeroSyntax])).map collisionPositions =
      some ∅ := by decide +kernel

theorem colliding_grid_rejected :
    (readLoadedGrid (.array [positiveZeroSyntax, negativeZeroSyntax])
      (.array [tenthSyntax])).isNone = true := by decide +kernel

theorem distinct_grid_accepted :
    (readLoadedGrid (.array [tenthSyntax, positiveZeroSyntax])
      (.array [negativeZeroSyntax])).isSome = true := by decide +kernel

theorem empty_axis_retained :
    (readLoadedGrid (.array []) (.array [positiveZeroSyntax])).map
      (fun g => (g.rates.length, g.decays.length)) = some (0, 1) := by decide +kernel

theorem invalid_entry_not_dropped : readLoadedAxis
    (.array [tenthSyntax, .null, positiveZeroSyntax]) = none := by decide +kernel

theorem word_mismatch_rejected : readLoadedAxis (.array [tenthSyntax,
    coordinateSyntax (fraction "1" "10") "0.1" "exact" 0x3fb9999999999999]) = none := by
  decide +kernel

end AdamW.EmpiricalV2.CoordinateGridChecks
