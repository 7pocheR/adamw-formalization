import AdamW.EmpiricalV2DesignDecode

/-!
# Checks of the `Seed`, `Checkpoint`, `Rule` and `Design` readers

Kernel-checked evaluations on explicit syntax values, and instances of the general theorems. The
base records are transcribed member by member from `experiments[0].seeds[0]` and
`experiments[0].design` of `spec/empirical/v2/example-expected.json`. They and all other inputs are
synthetic declarations, not measurements or observations of a run.

* Units, metrics and rules: every tag and both rule alternatives decode; unknown tags and missing,
  extra, repeated or misordered members are rejected.
* Seeds: an explicit null seed and an explicit zero seed decode to different values; large seeds
  are kept exactly; malformed seeds, names and members are rejected; an empty generator list is
  retained; generator order is a separate check; seed identifiers must be unique and need not be
  sorted.
* Checkpoints: exact rational budgets, epochs and update counts are kept, including zero and a
  negative budget for the separate check to reject; unreduced or malformed budgets and malformed
  counts are rejected structurally.
* Designs: every unit and rule; structural rejections; for each consistency relation, a decoded
  record that fails exactly that relation; empty checkpoint and eligible arrays retained; no
  relation between budgets, epochs and update counts is imposed.
* Projection: the existing plan and design built from decoded declarations, and endpoints of a
  synthetic curve under the projected design and its declared rule.
-/

namespace AdamW.EmpiricalV2.DesignDecodeChecks

open EmpiricalWire Decode ExperimentComparisons ExperimentDesign

/-! ## Syntax builders -/

/-- A `Q` object, members in canonical key order. -/
def q (num den : String) : V := .object [("den", .string den), ("num", .string num)]

def naturals (texts : List String) : V := .array (texts.map Value.string)

/-- Replaces the value of one member; all other members keep their values and order. -/
def setMember (key : String) (value : V) : V → V
  | .object members => .object (members.map fun p => if p.1 = key then (key, value) else p)
  | v => v

def dropMember (key : String) : V → V
  | .object members => .object (members.filter fun p => p.1 != key)
  | v => v

def appendMember (key : String) (value : V) : V → V
  | .object members => .object (members ++ [(key, value)])
  | v => v

/-- Repeats one member in place: the key then occurs twice with the same value. -/
def duplicateMember (key : String) : V → V
  | .object members => .object (members.flatMap fun p => if p.1 = key then [p, p] else [p])
  | v => v

def swapFirstTwo : V → V
  | .object (a :: b :: rest) => .object (b :: a :: rest)
  | v => v

def finalV : V := .object [("kind", .string "finalEligible")]

def bestV (metric : String) : V :=
  .object [("kind", .string "earliestBest"), ("metric", .string metric)]

def generatorV (name : String) (seed : V) : V :=
  .object [("name", .string name), ("seed", seed)]

def seedV (generators : List V) (ident : String) : V :=
  .object [("generators", .array generators), ("id", .string ident)]

def checkpointV (ident : String) (budget : V) (epoch updates : String) : V :=
  .object [("budget", budget), ("epoch", .string epoch), ("id", .string ident),
    ("updates", .string updates)]

/-- The conditions of the base declaration, with a chosen `evaluationCrops` text. -/
def conditionsV (crops : String) : V := .object [
  ("backwardShake", .boolean false), ("batchSize", .string "2"), ("depth", .string "1"),
  ("evaluationCrops", .string crops), ("firstBlockWidth", .string "1"),
  ("forwardShake", .boolean false), ("residualBranches", .string "1"),
  ("schedule", .object [("kind", .string "fixed")]), ("shakeImage", .boolean false),
  ("trainingExamples", .string "3")]

def designV (checkpoints : List V) (conditions : V) (eligible : List String)
    (horizon rule : V) (unit : String) : V :=
  .object [("checkpoints", .array checkpoints), ("conditions", conditions),
    ("eligible", naturals eligible), ("horizon", horizon), ("rule", rule),
    ("unit", .string unit)]

/-! ## The base records, member by member -/

def baseConditions : DeclaredConditions := ⟨1, 1, 1, 3, 2, 1, false, false, false, .fixed⟩

/-- `experiments[0].design.checkpoints[0]` of the base declaration. -/
def baseCheckpointV : V := checkpointV "cp" (q "1" "1") "1" "2"

def baseCheckpoint : CheckpointRecord := ⟨"cp", ⟨1, 1⟩, 1, 2⟩

/-- `experiments[0].design` of the base declaration. -/
def baseDesignV : V :=
  designV [baseCheckpointV] (conditionsV "1") ["0"] (q "1" "1") finalV "epochs"

def baseDesign : DesignRecord :=
  ⟨.epochs, ⟨1, 1⟩, [baseCheckpoint], [0], .finalEligible, baseConditions⟩

/-- `experiments[0].seeds[0]` of the base declaration. -/
def baseSeedV : V := seedV [generatorV "torch" .null] "seed"

def baseSeed : SeedRecord := ⟨"seed", [⟨"torch", none⟩]⟩

/-! ## Units, metrics and rules -/

theorem units_decoded :
    readBudgetUnit (.string "epochs") = some .epochs ∧
    readBudgetUnit (.string "updates") = some .updates ∧
    readBudgetUnit (.string "seconds") = some .seconds := by decide +kernel

theorem units_rejected :
    readBudgetUnit (.string "epoch") = none ∧ readBudgetUnit (.string "Epochs") = none ∧
    readBudgetUnit (.string "") = none ∧ readBudgetUnit .null = none ∧
    readBudgetUnit (naturals ["epochs"]) = none := by decide +kernel

theorem metrics_decoded :
    readClassificationMetric (.string "top1") = some .top1 ∧
    readClassificationMetric (.string "top5") = some .top5 ∧
    readClassificationMetric (.string "top3") = none ∧
    readClassificationMetric (.boolean true) = none := by decide +kernel

/-- Both alternatives, and both metrics of `earliestBest`. -/
theorem rules_decoded :
    readEndpointRule finalV = some .finalEligible ∧
    readEndpointRule (bestV "top1") = some (.earliestBest .top1) ∧
    readEndpointRule (bestV "top5") = some (.earliestBest .top5) := by decide +kernel

/-- Unknown kind; `finalEligible` with a metric; `earliestBest` without a metric or with an
unknown metric; missing or non-string kind; misordered, repeated and extra members; a non-object
value. -/
theorem rules_rejected :
    readEndpointRule (.object [("kind", .string "bestEligible")]) = none ∧
    readEndpointRule (appendMember "metric" (.string "top1") finalV) = none ∧
    readEndpointRule (.object [("kind", .string "earliestBest")]) = none ∧
    readEndpointRule (bestV "top10") = none ∧
    readEndpointRule (bestV "Top1") = none ∧
    readEndpointRule (.object [("metric", .string "top1")]) = none ∧
    readEndpointRule (.object [("kind", .null)]) = none ∧
    readEndpointRule (swapFirstTwo (bestV "top1")) = none ∧
    readEndpointRule (duplicateMember "kind" finalV) = none ∧
    readEndpointRule (.object [("extra", .null), ("kind", .string "finalEligible")]) = none ∧
    readEndpointRule (.string "finalEligible") = none := by decide +kernel

/-- The general rule theorem, instantiated: acceptance is exactly the canonical encoding. -/
theorem rule_syntax_exact :
    readEndpointRule (bestV "top5") = some (.earliestBest .top5) :=
  (readEndpointRule_eq_some _ _).mpr rfl

/-! ## Seeds -/

theorem base_seed_decodes : readSeedRecord baseSeedV = some baseSeed := by decide +kernel

theorem base_seed_valid : SeedValid baseSeed ∧ SeedsValid [baseSeed] := by decide +kernel

/-- The transcribed syntax is the canonical encoding, and the general roundtrip applies. -/
theorem base_seed_roundtrip :
    writeSeedRecord baseSeed = baseSeedV ∧
      readSeedRecord (writeSeedRecord baseSeed) = some baseSeed :=
  ⟨by decide +kernel, readSeedRecord_write baseSeed (by decide +kernel)⟩

/-- An explicit `null` seed and an explicit `"0"` seed decode to different values. -/
theorem null_seed_is_not_zero :
    readGeneratorSeedRecord (generatorV "torch" .null) = some ⟨"torch", none⟩ ∧
    readGeneratorSeedRecord (generatorV "torch" (.string "0")) = some ⟨"torch", some 0⟩ ∧
    (⟨"torch", none⟩ : GeneratorSeedRecord) ≠ ⟨"torch", some 0⟩ := by decide +kernel

/-- The general member theorem, instantiated: the decoded unspecified seed is the original
`null`. -/
theorem null_seed_syntax : field? (generatorV "torch" .null) "seed" = some .null := by
  obtain ⟨_, _, _, ⟨child, hc, hn⟩⟩ :=
    (readGeneratorSeedRecord_iff_members _ ⟨"torch", none⟩).mp null_seed_is_not_zero.1
  rw [hc]
  exact congrArg some hn

/-- No host integer bound. -/
theorem large_seed_retained :
    readGeneratorSeedRecord (generatorV "cuda" (.string "18446744073709551616")) =
      some ⟨"cuda", some 18446744073709551616⟩ := by decide +kernel

/-- Malformed seeds (negative, leading zero, empty, Boolean, array, the string `"null"`), a
missing seed member (no default is supplied), extra and misordered members, and malformed
names. -/
theorem generator_rejections :
    readGeneratorSeedRecord (generatorV "torch" (.string "-1")) = none ∧
    readGeneratorSeedRecord (generatorV "torch" (.string "01")) = none ∧
    readGeneratorSeedRecord (generatorV "torch" (.string "")) = none ∧
    readGeneratorSeedRecord (generatorV "torch" (.boolean false)) = none ∧
    readGeneratorSeedRecord (generatorV "torch" (naturals ["0"])) = none ∧
    readGeneratorSeedRecord (generatorV "torch" (.string "null")) = none ∧
    readGeneratorSeedRecord (dropMember "seed" (generatorV "torch" .null)) = none ∧
    readGeneratorSeedRecord (appendMember "state" .null (generatorV "torch" .null)) = none ∧
    readGeneratorSeedRecord (swapFirstTwo (generatorV "torch" .null)) = none ∧
    readGeneratorSeedRecord (generatorV "1torch" .null) = none ∧
    readGeneratorSeedRecord (generatorV "" .null) = none := by decide +kernel

theorem seed_rejections :
    readSeedRecord (dropMember "generators" baseSeedV) = none ∧
    readSeedRecord (setMember "generators" .null baseSeedV) = none ∧
    readSeedRecord (seedV [generatorV "torch" .null, generatorV "cuda" (.string "x")] "seed") =
      none ∧
    readSeedRecord (seedV [] "1seed") = none ∧
    readSeedRecord (appendMember "kind" .null baseSeedV) = none ∧
    readSeedRecord (swapFirstTwo baseSeedV) = none := by decide +kernel

/-- An empty generator list remains explicit and is consistent. -/
theorem empty_generators_retained :
    readSeedRecord (seedV [] "seed") = some ⟨"seed", []⟩ ∧ SeedValid ⟨"seed", []⟩ := by
  decide +kernel

/-- Generator order is retained by the reader and checked separately: sorted names are
consistent, unsorted or repeated names are not. -/
theorem generator_order_is_separate :
    (readSeedRecord (seedV [generatorV "cuda" (.string "1"), generatorV "torch" .null]
      "seed")).map (fun s => (s.generators, decide (SeedValid s))) =
      some ([⟨"cuda", some 1⟩, ⟨"torch", none⟩], true) ∧
    (readSeedRecord (seedV [generatorV "torch" .null, generatorV "cuda" (.string "1")]
      "seed")).map (fun s => (s.generators, decide (SeedValid s))) =
      some ([⟨"torch", none⟩, ⟨"cuda", some 1⟩], false) ∧
    (readSeedRecord (seedV [generatorV "torch" .null, generatorV "torch" (.string "0")]
      "seed")).map (fun s => (s.generators, decide (SeedValid s))) =
      some ([⟨"torch", none⟩, ⟨"torch", some 0⟩], false) := by decide +kernel

/-- Seed identifiers are unique but not sorted: an unsorted array keeps its order, a repeated
identifier is decoded and then rejected, an empty array is consistent, and a seed with unsorted
generator names makes the array inconsistent. -/
theorem seed_ids_unique_not_sorted :
    readValidSeedRecords (.array [seedV [] "s2", seedV [] "s1"]) =
      some [⟨"s2", []⟩, ⟨"s1", []⟩] ∧
    readSeedRecords (.array [seedV [] "s1", seedV [] "s1"]) =
      some [⟨"s1", []⟩, ⟨"s1", []⟩] ∧
    readValidSeedRecords (.array [seedV [] "s1", seedV [] "s1"]) = none ∧
    readValidSeedRecords (.array []) = some [] ∧
    readValidSeedRecords (.array [seedV [generatorV "torch" .null,
      generatorV "cuda" .null] "s1"]) = none := by decide +kernel

/-! ## Checkpoints -/

theorem base_checkpoint_decodes : readCheckpointRecord baseCheckpointV = some baseCheckpoint := by
  decide +kernel

/-- Fractional, zero and negative budgets keep both components; epochs and update counts are
kept independently of each other and of the budget. -/
theorem checkpoint_values_retained :
    readCheckpointRecord (checkpointV "half" (q "3" "2") "0" "1000") =
      some ⟨"half", ⟨3, 2⟩, 0, 1000⟩ ∧
    readCheckpointRecord (checkpointV "start" (q "0" "1") "0" "0") =
      some ⟨"start", ⟨0, 1⟩, 0, 0⟩ ∧
    readCheckpointRecord (checkpointV "neg" (q "-1" "2") "5" "0") =
      some ⟨"neg", ⟨-1, 2⟩, 5, 0⟩ := by decide +kernel

/-- Unreduced budgets, zero and negative denominators, a non-object budget, malformed counts and
identifiers, and missing, extra, repeated or misordered members. -/
theorem checkpoint_rejections :
    readCheckpointRecord (setMember "budget" (q "2" "2") baseCheckpointV) = none ∧
    readCheckpointRecord (setMember "budget" (q "0" "2") baseCheckpointV) = none ∧
    readCheckpointRecord (setMember "budget" (q "1" "0") baseCheckpointV) = none ∧
    readCheckpointRecord (setMember "budget" (q "1" "-2") baseCheckpointV) = none ∧
    readCheckpointRecord (setMember "budget" (.string "1") baseCheckpointV) = none ∧
    readCheckpointRecord (setMember "epoch" (.string "01") baseCheckpointV) = none ∧
    readCheckpointRecord (setMember "epoch" (.string "-1") baseCheckpointV) = none ∧
    readCheckpointRecord (setMember "epoch" .null baseCheckpointV) = none ∧
    readCheckpointRecord (setMember "updates" (.string "1.0") baseCheckpointV) = none ∧
    readCheckpointRecord (setMember "id" (.string "1cp") baseCheckpointV) = none ∧
    readCheckpointRecord (dropMember "updates" baseCheckpointV) = none ∧
    readCheckpointRecord (appendMember "wall" .null baseCheckpointV) = none ∧
    readCheckpointRecord (duplicateMember "epoch" baseCheckpointV) = none ∧
    readCheckpointRecord (swapFirstTwo baseCheckpointV) = none := by decide +kernel

/-- The general budget theorem, instantiated: the original denominator and numerator texts. -/
theorem base_budget_syntax :
    ∃ b, field? baseCheckpointV "budget" = some b ∧
      (∃ ds, field? b "den" = some (.string ds) ∧ NatText ds ∧
        decimalValue ds = baseCheckpoint.budget.denominator) ∧
      (∃ ns, field? b "num" = some (.string ns) ∧
        IntegerText ns baseCheckpoint.budget.numerator) ∧
      baseCheckpoint.budget.Valid :=
  readCheckpointRecord_budget_syntax base_checkpoint_decodes

/-! ## Designs -/

theorem base_design_decodes : readDesignRecord baseDesignV = some baseDesign := by decide +kernel

theorem base_design_valid :
    DesignValid baseDesign ∧ readValidDesignRecord baseDesignV = some baseDesign := by
  decide +kernel

/-- The general member theorem, instantiated: the original rule and unit members are the
canonical encodings of the decoded values. -/
theorem base_design_syntax :
    field? baseDesignV "rule" = some (writeEndpointRule .finalEligible) ∧
    field? baseDesignV "unit" = some (.string (budgetUnitText .epochs)) := by
  obtain ⟨_, _, _, _, _, _, hr, hu⟩ := (readDesignRecord_iff_members _ _).mp base_design_decodes
  exact ⟨hr, hu⟩

/-- Every unit and every rule alternative, within a complete design. -/
theorem design_units_and_rules :
    (["epochs", "updates", "seconds"].map fun u =>
      (readDesignRecord (setMember "unit" (.string u) baseDesignV)).map DesignRecord.unit) =
      [some BudgetUnit.epochs, some BudgetUnit.updates, some BudgetUnit.seconds] ∧
    ([finalV, bestV "top1", bestV "top5"].map fun r =>
      (readDesignRecord (setMember "rule" r baseDesignV)).map DesignRecord.rule) =
      [some EndpointRule.finalEligible, some (EndpointRule.earliestBest .top1),
        some (EndpointRule.earliestBest .top5)] := by decide +kernel

/-- Missing, extra, repeated and misordered members; malformed eligible indices; a non-array or
partly malformed checkpoint array; malformed horizon, unit, rule and conditions; a non-object
value. -/
theorem design_rejections :
    readDesignRecord (dropMember "rule" baseDesignV) = none ∧
    readDesignRecord (appendMember "zextra" .null baseDesignV) = none ∧
    readDesignRecord (duplicateMember "unit" baseDesignV) = none ∧
    readDesignRecord (swapFirstTwo baseDesignV) = none ∧
    readDesignRecord (setMember "eligible" (naturals ["00"]) baseDesignV) = none ∧
    readDesignRecord (setMember "eligible" (.array [.null]) baseDesignV) = none ∧
    readDesignRecord (setMember "eligible" (naturals ["-1"]) baseDesignV) = none ∧
    readDesignRecord (setMember "eligible" (.string "0") baseDesignV) = none ∧
    readDesignRecord (setMember "checkpoints" baseCheckpointV baseDesignV) = none ∧
    readDesignRecord (setMember "checkpoints"
      (.array [baseCheckpointV, setMember "epoch" (.string "x") baseCheckpointV])
      baseDesignV) = none ∧
    readDesignRecord (setMember "horizon" (q "2" "4") baseDesignV) = none ∧
    readDesignRecord (setMember "horizon" (.string "1") baseDesignV) = none ∧
    readDesignRecord (setMember "unit" (.string "steps") baseDesignV) = none ∧
    readDesignRecord (setMember "rule" (bestV "top2") baseDesignV) = none ∧
    readDesignRecord (setMember "conditions" (dropMember "schedule" (conditionsV "1"))
      baseDesignV) = none ∧
    readDesignRecord (.array [baseDesignV]) = none := by decide +kernel

/-- Each consistency component of `DesignValid`, in its order. -/
def designChecks (d : DesignRecord) : List Bool :=
  [decide (CheckpointIdsUnique d), decide (HorizonNonneg d), decide (BudgetsNonneg d),
    decide (BudgetsNondecreasing d), decide (BudgetsWithinHorizon d),
    decide (EligibleIncreasing d), decide (EligibleInBounds d),
    decide (ConditionsValid d.conditions)]

/-- The structural reader accepts each of these records; exactly one consistency component
fails, in turn: a repeated eligible index, misordered eligible indices, an out-of-range eligible
index, repeated checkpoint identifiers, a negative budget, decreasing budgets, a budget above the
horizon, a negative horizon (with no checkpoint), zero evaluation crops, and crops above the batch
size. -/
theorem consistency_is_separate :
    (readDesignRecord (setMember "eligible" (naturals ["0", "0"]) baseDesignV)).map
      designChecks = some [true, true, true, true, true, false, true, true] ∧
    (readDesignRecord (designV [checkpointV "a" (q "1" "1") "1" "1",
      checkpointV "b" (q "1" "1") "2" "2"] (conditionsV "1") ["1", "0"] (q "1" "1") finalV
      "epochs")).map designChecks = some [true, true, true, true, true, false, true, true] ∧
    (readDesignRecord (setMember "eligible" (naturals ["1"]) baseDesignV)).map designChecks =
      some [true, true, true, true, true, true, false, true] ∧
    (readDesignRecord (setMember "checkpoints" (.array [baseCheckpointV, baseCheckpointV])
      (setMember "eligible" (naturals ["0", "1"]) baseDesignV))).map designChecks =
      some [false, true, true, true, true, true, true, true] ∧
    (readDesignRecord (setMember "checkpoints"
      (.array [checkpointV "cp" (q "-1" "2") "0" "0"]) baseDesignV)).map designChecks =
      some [true, true, false, true, true, true, true, true] ∧
    (readDesignRecord (designV [checkpointV "a" (q "1" "1") "2" "20",
      checkpointV "b" (q "1" "2") "1" "10"] (conditionsV "1") ["0", "1"] (q "1" "1") finalV
      "epochs")).map designChecks = some [true, true, true, false, true, true, true, true] ∧
    (readDesignRecord (setMember "checkpoints"
      (.array [checkpointV "cp" (q "2" "1") "2" "4"]) baseDesignV)).map designChecks =
      some [true, true, true, true, false, true, true, true] ∧
    (readDesignRecord (designV [] (conditionsV "1") [] (q "-1" "1") finalV "epochs")).map
      designChecks = some [true, false, true, true, true, true, true, true] ∧
    (readDesignRecord (setMember "conditions" (conditionsV "0") baseDesignV)).map designChecks =
      some [true, true, true, true, true, true, true, false] ∧
    (readDesignRecord (setMember "conditions" (conditionsV "3") baseDesignV)).map designChecks =
      some [true, true, true, true, true, true, true, false] := by decide +kernel

/-- The composed reader rejects records that fail a consistency relation; nothing is repaired. -/
theorem consistency_rejections :
    readValidDesignRecord (setMember "eligible" (naturals ["0", "0"]) baseDesignV) = none ∧
    readValidDesignRecord (setMember "eligible" (naturals ["1"]) baseDesignV) = none ∧
    readValidDesignRecord (setMember "checkpoints"
      (.array [checkpointV "cp" (q "2" "1") "2" "4"]) baseDesignV) = none := by decide +kernel

/-- Budgets, epochs and update counts are independent declarations: decreasing epochs and update
counts under nondecreasing budgets are consistent and retained. -/
theorem declarations_are_independent :
    (readValidDesignRecord (designV [checkpointV "a" (q "1" "2") "5" "100",
      checkpointV "b" (q "1" "1") "1" "10"] (conditionsV "1") ["0", "1"] (q "1" "1") finalV
      "seconds")).map (fun d => d.checkpoints.map fun c => (c.epoch, c.updates)) =
      some [(5, 100), (1, 10)] := by decide +kernel

/-! ## Empty arrays -/

def emptyDesignV : V := designV [] (conditionsV "1") [] (q "0" "1") finalV "seconds"

def emptyDesign : DesignRecord := ⟨.seconds, ⟨0, 1⟩, [], [], .finalEligible, baseConditions⟩

/-- No checkpoint, no eligible index and a zero horizon: retained and consistent. -/
theorem empty_design_retained : readValidDesignRecord emptyDesignV = some emptyDesign := by
  decide +kernel

theorem empty_design_valid : DesignValid emptyDesign := by decide +kernel

theorem empty_design_projection :
    (emptyDesign.toDesign empty_design_valid).horizon = 0 ∧
    (emptyDesign.toDesign empty_design_valid).plan.eligible = ∅ :=
  ⟨by decide +kernel, (emptyDesign.toDesign_eligible_empty_iff empty_design_valid).mpr rfl⟩

def noEligibleDesign : DesignRecord :=
  ⟨.epochs, ⟨1, 1⟩, [baseCheckpoint], [], .finalEligible, baseConditions⟩

/-- A checkpoint with no eligible index: retained and consistent, not rejected or filled in. -/
theorem no_eligible_retained :
    readValidDesignRecord (setMember "eligible" (naturals []) baseDesignV) =
      some noEligibleDesign := by decide +kernel

theorem no_eligible_valid : DesignValid noEligibleDesign := by decide +kernel

/-- Under the projected design no checkpoint is eligible, so `selection_none_iff` gives no
selection under either rule. -/
theorem no_eligible_projection :
    (noEligibleDesign.toDesign no_eligible_valid).plan.eligible = ∅ :=
  (noEligibleDesign.toDesign_eligible_empty_iff no_eligible_valid).mpr rfl

/-! ## Projection and selection -/

/-- Three checkpoints: a budget tie in array order, equal epochs and update counts at the tie, a
final budget equal to the horizon, and the eligible subset `0, 2`. -/
def tiedDesignV : V :=
  designV [checkpointV "early" (q "1" "2") "1" "10", checkpointV "tie" (q "1" "2") "1" "10",
    checkpointV "final" (q "2" "1") "4" "80"] (conditionsV "1") ["0", "2"] (q "2" "1")
    (bestV "top5") "updates"

def tiedDesign : DesignRecord :=
  ⟨.updates, ⟨2, 1⟩, [⟨"early", ⟨1, 2⟩, 1, 10⟩, ⟨"tie", ⟨1, 2⟩, 1, 10⟩,
    ⟨"final", ⟨2, 1⟩, 4, 80⟩], [0, 2], .earliestBest .top5, baseConditions⟩

theorem tied_design_decodes : readValidDesignRecord tiedDesignV = some tiedDesign := by
  decide +kernel

theorem tied_design_valid : DesignValid tiedDesign := by decide +kernel

/-- The projected design, at its unit and number of checkpoints. -/
def tiedProjected : ExperimentDesign.Design .updates 3 :=
  tiedDesign.toDesign tied_design_valid

/-- Budgets are the declared exact rationals in array order; the eligible set is the declared
indices; horizon, rule and conditions are the declared ones. -/
theorem tied_projection :
    (List.finRange 3).map tiedProjected.plan.budget = [1 / 2, 1 / 2, 2] ∧
    tiedProjected.plan.eligible = {0, 2} ∧ tiedProjected.horizon = 2 ∧
    tiedProjected.rule = .earliestBest .top5 ∧ tiedProjected.conditions = baseConditions := by
  decide +kernel

/-- The general recovery theorem, instantiated: `[0, 2]` is the only strictly increasing list
with the members of the projected eligible set. -/
theorem tied_eligible_recovered (xs : List ℕ) (hx : xs.Pairwise (· < ·))
    (hm : ∀ n, n ∈ xs ↔ ∃ i ∈ (tiedDesign.toDesign tied_design_valid).plan.eligible,
      i.val = n) : xs = [0, 2] :=
  tiedDesign.eligible_recovered tied_design_valid xs hx hm

/-- A synthetic curve over the projected plan, on the four-example evaluation set of
`ExperimentComparisons.Examples`: top-5 error rates `1/4, 0, 1/4` and top-1 error rates
`1/2, 1/4, 3/4` at the three checkpoints. -/
def tiedCurve : Curve ExperimentComparisons.Examples.evaluation tiedProjected.plan :=
  ⟨fun i => ExperimentComparisons.Examples.predictions
    (if i = 0 then 2 else if i = 1 then 1 else 3) (if i = 1 then 0 else 1)⟩

/-- The declared rule `earliestBest top5` selects among the declared eligible indices only: the
better top-5 rate at the ineligible index `1` is not selected, the tie between `0` and `2` goes
to the earlier index, and the report carries the declared budget `1/2`. The `finalEligible` rule
on the same plan selects index `2` with the declared budget `2`. -/
theorem tied_selection :
    tiedCurve.rate .top5 1 < tiedCurve.rate .top5 0 ∧
    endpoint tiedProjected.rule .top1 tiedCurve = some ⟨0, 1 / 2, .top1, 1 / 2⟩ ∧
    endpoint .finalEligible .top1 tiedCurve = some ⟨2, 2, .top1, 3 / 4⟩ := by
  decide +kernel

/-- The projection exists exactly for consistent declarations. -/
theorem projection_requires_validity :
    baseDesign.toDesign?.isSome = true ∧
    (DesignRecord.toDesign? ⟨.epochs, ⟨1, 1⟩, [⟨"cp", ⟨2, 1⟩, 2, 4⟩], [0], .finalEligible,
      baseConditions⟩).isSome = false := by decide +kernel

end AdamW.EmpiricalV2.DesignDecodeChecks
