import AdamW.EmpiricalV2ExperimentDecode
import AdamW.EmpiricalV2DesignDecodeChecks
import AdamW.EmpiricalV2ExpectedDataDecodeChecks
import AdamW.EmpiricalV2ExpectedOptionsChecks

/-! Synthetic declaration tests, not empirical measurements. -/

namespace AdamW.EmpiricalV2.ExperimentDecodeChecks

open EmpiricalWire Decode DesignDecodeChecks CoordinateGridChecks

def experimentV : V := .object [
  ("attachments", .array []), ("convention", .string "normalizedDecay"),
  ("decays", .array [positiveZeroSyntax]), ("design", baseDesignV),
  ("evaluation", .string "eval"), ("expectedOptions", .array []),
  ("id", .string "experiment"), ("method", .string "adamw"),
  ("rates", .array [tenthSyntax]), ("seeds", .array [baseSeedV]),
  ("training", ExpectedDataDecodeChecks.baseTrainingV)]

theorem positive_read : (readValidExperimentRecord experimentV).isSome = true := by decide +kernel

theorem declared_fields : (readExperimentRecord experimentV).map (fun e =>
    (e.id, e.evaluation, e.training.size, e.training.batchSize)) =
    some ("experiment", "eval", 3, 2) ∧
    (readExperimentRecord experimentV).map (fun e =>
      (e.method, e.convention, e.seeds.map SeedRecord.id, e.design.checkpoints.map CheckpointRecord.id)) =
      some (.adamw, .normalizedDecay, ["seed"], ["cp"]) := by
  constructor <;> decide +kernel

theorem loaded_nominal_separate : (readExperimentRecord experimentV).map (fun e =>
    e.rates.map (fun c => (c.declared.nominal, c.declared.token, c.declared.expected, c.loaded))) =
    some [(1 / 10, "0.1", 0x3fb999999999999a, 3602879701896397 / 36028797018963968)] := by
  decide +kernel

theorem all_methods (m : ExperimentDesign.Method) :
    (readExperimentRecord (setMember "method" (.string (methodText m)) experimentV)).map
      ExperimentRecord.method = some m := by cases m <;> decide +kernel

theorem all_conventions (c : ExperimentDesign.CoefficientConvention) :
    (readExperimentRecord (setMember "convention" (.string (conventionText c)) experimentV)).map
      ExperimentRecord.convention = some c := by cases c <;> decide +kernel

theorem closed_keys : readExperimentRecord (dropMember "training" experimentV) = none ∧
    readExperimentRecord (appendMember "z" .null experimentV) = none ∧
    readExperimentRecord (duplicateMember "method" experimentV) = none ∧
    readExperimentRecord (swapFirstTwo experimentV) = none := by decide +kernel

theorem bad_tags : readExperimentRecord (setMember "method" (.string "AdamW") experimentV) = none ∧
    readExperimentRecord (setMember "convention" (.string "decay") experimentV) = none ∧
    readExperimentRecord (setMember "attachments" (.array [.string "losses"]) experimentV) = none := by
  decide +kernel

def trainingMismatch : V := setMember "training"
  (setMember "size" (.string "4") ExpectedDataDecodeChecks.baseTrainingV) experimentV

theorem training_mismatch_retained : (readExperimentRecord trainingMismatch).map
    (fun e => (e.training.size, e.design.conditions.trainingExamples)) = some (4, 3) ∧
    readValidExperimentRecord trainingMismatch = none := by decide +kernel

theorem batch_mismatch_rejected : readValidExperimentRecord
    (setMember "training" (setMember "batchSize" (.string "1")
      ExpectedDataDecodeChecks.baseTrainingV) experimentV) = none := by decide +kernel

def attachmentsV (tags : List String) : V :=
  setMember "attachments" (.array (tags.map Value.string)) experimentV

theorem all_attachments : (readValidExperimentRecord (attachmentsV
    ["crops", "loss", "nativeScoring", "nativeSelection", "randomness", "scores", "snapshots", "updates"])).map
      ExperimentRecord.attachments = some [.crops, .loss, .nativeScoring, .nativeSelection,
        .randomness, .scores, .snapshots, .updates] := by decide +kernel

theorem missing_dependencies_not_added :
    (readExperimentRecord (attachmentsV ["crops"])).map ExperimentRecord.attachments = some [.crops] ∧
    readValidExperimentRecord (attachmentsV ["crops"]) = none ∧
    readValidExperimentRecord (attachmentsV ["updates"]) = none ∧
    readValidExperimentRecord (attachmentsV ["nativeSelection"]) = none := by decide +kernel

theorem attachment_order_and_duplicates_rejected :
    readValidExperimentRecord (attachmentsV ["scores", "crops"]) = none ∧
    readValidExperimentRecord (attachmentsV ["scores", "scores"]) = none := by decide +kernel

theorem seed_order_not_sorted : (readValidExperimentRecord (setMember "seeds"
    (.array [seedV [] "z", seedV [] "a"]) experimentV)).map
      (fun e => e.seeds.map SeedRecord.id) = some ["z", "a"] := by decide +kernel

theorem duplicate_seed_retained_but_invalid : (readExperimentRecord (setMember "seeds"
    (.array [baseSeedV, baseSeedV]) experimentV)).map (fun e => e.seeds.length) = some 2 ∧
    readValidExperimentRecord (setMember "seeds" (.array [baseSeedV, baseSeedV]) experimentV) = none := by
  decide +kernel

theorem empty_arrays_retained : (readValidExperimentRecord (setMember "rates" (.array [])
    (setMember "decays" (.array []) (setMember "seeds" (.array []) experimentV)))).map
      (fun e => (e.rates.length, e.decays.length, e.seeds.length)) = some (0, 0, 0) := by decide +kernel

def collidingV : V := setMember "rates" (.array [positiveZeroSyntax, negativeZeroSyntax]) experimentV

theorem colliding_axes_retained : (readValidExperimentRecord collidingV).map
    (fun e => (e.rates.length, collisionPositions e.rates, (experimentGrid e).isNone)) =
      some (2, {0, 1}, true) := by decide +kernel

def cellMatch (v : V) (rate decay : Scalar) : Option Bool := do
  let e ← readValidExperimentRecord v
  if h : 0 < e.rates.length ∧ 0 < e.decays.length then
    some (experimentCellOptionsMatch e ⟨0, h.1⟩ ⟨0, h.2⟩ (ExpectedOptionsChecks.options rate decay))
  else none

theorem original_cell_matches : cellMatch experimentV 0x3fb999999999999a 0 = some true := by
  decide +kernel

theorem wrong_cell_word_rejected : cellMatch experimentV 0x3fb9999999999999 0 = some false ∧
    cellMatch experimentV 0x3fb999999999999a 0x8000000000000000 = some false := by decide +kernel

theorem malformed_coordinate_not_dropped : readExperimentRecord
    (setMember "rates" (.array [tenthSyntax, .null]) experimentV) = none := by decide +kernel

end AdamW.EmpiricalV2.ExperimentDecodeChecks
