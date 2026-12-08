import AdamW.EmpiricalV2ExpectedDataDecode

/-!
# Checks of the `Evaluation` and `Training` readers

Kernel-checked evaluations of `EmpiricalV2.Decode.readEvaluationRecord`,
`EmpiricalV2.Decode.readTrainingRecord` and `EmpiricalV2.EvaluationValid` on explicit syntax
values, together with instances of the general theorems.

The base records are transcribed member by member from `evaluations[0]` and
`experiments[0].training` of `spec/empirical/v2/example-expected.json`. Their references denote
the empty byte sequence (`examples.md`). The base and all other inputs are synthetic
declarations. None is an observation of a run, and no reference is resolved or hashed.

* Positive: both base records decode to independently written typed records and are canonical
  encodings, and the base Evaluation is consistent. Unordered and repeated labels, multi-digit
  values, the five-class boundary, and distinct dataset and preprocessing references are kept
  exactly.
* Structural rejections: a split other than `"val"`; missing, extra, repeated and misordered
  members; zero and malformed counts; malformed targets, identifiers and references; values that
  are not objects.
* Consistency rejections: records that the structural reader accepts and `EvaluationValid`
  rejects. These are target counts below or above `size`, a target zero, a target above
  `classes`, and fewer than five classes.
* Downstream: the Expected subrecord built from the decoded base records equals the base
  declaration's subrecord and satisfies `ExpectedGeometry`. Its targets pass the label reading of
  the existing evaluation projection; an out-of-range target does not, and supplying a subrecord
  is sensitive to target order and to the identifier.
-/

namespace AdamW.EmpiricalV2.ExpectedDataDecodeChecks

open EmpiricalWire Decode

/-! ## Syntax builders -/

/-- SHA-256 of the empty byte sequence. No resolver is consulted by these checks. -/
def emptyDigest : String := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

/-- A grammatical digest text standing for no particular bytes. -/
def otherDigest : String := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"

/-- A reference object, members in canonical key order. -/
def refV (ident bytes digest : String) : V :=
  .object [("bytes", .string bytes), ("id", .string ident), ("sha256", .string digest)]

/-- The reference `A` of `examples.md`. -/
def artifactV : V := refV "artifact" "0" emptyDigest

def naturals (texts : List String) : V := .array (texts.map Value.string)

/-- An `Evaluation` object, members in canonical key order. -/
def evaluationV (classes : String) (dataset : V) (ident : String) (preprocessing : V)
    (size split : String) (targets : List String) : V :=
  .object [("classes", .string classes), ("dataset", dataset), ("id", .string ident),
    ("preprocessing", preprocessing), ("size", .string size), ("split", .string split),
    ("targets", naturals targets)]

/-- A `Training` object, members in canonical key order. -/
def trainingV (batchSize : String) (dataset preprocessing : V) (size : String) : V :=
  .object [("batchSize", .string batchSize), ("dataset", dataset),
    ("preprocessing", preprocessing), ("size", .string size)]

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

/-! ## The base records, member by member -/

/-- `evaluations[0]` of the base declaration. -/
def baseEvaluationV : V := evaluationV "6" artifactV "eval" artifactV "3" "val" ["1", "6", "3"]

/-- `experiments[0].training` of the base declaration. -/
def baseTrainingV : V := trainingV "2" artifactV artifactV "3"

def artifact : Ref := ⟨"artifact", 0, emptyDigest⟩

def baseEvaluation : EmpiricalV2.EvaluationRecord where
  id := "eval"
  dataset := artifact
  preprocessing := artifact
  split := "val"
  size := 3
  classes := 6
  targets := [1, 6, 3]

def baseTraining : TrainingRecord where
  dataset := artifact
  preprocessing := artifact
  size := 3
  batchSize := 2

/-! ## Positive cases -/

theorem base_evaluation_decodes : readEvaluationRecord baseEvaluationV = some baseEvaluation := by
  decide +kernel

theorem base_training_decodes : readTrainingRecord baseTrainingV = some baseTraining := by
  decide +kernel

/-- The transcribed syntax is the canonical encoding of the typed records. -/
theorem base_records_canonical :
    writeEvaluationRecord baseEvaluation = baseEvaluationV ∧
      writeTrainingRecord baseTraining = baseTrainingV := by
  decide +kernel

/-- The general roundtrip theorems, instantiated through the decidable grammars. -/
theorem base_records_roundtrip :
    readEvaluationRecord (writeEvaluationRecord baseEvaluation) = some baseEvaluation ∧
      readTrainingRecord (writeTrainingRecord baseTraining) = some baseTraining :=
  ⟨readEvaluationRecord_write baseEvaluation (by decide +kernel),
    readTrainingRecord_write baseTraining (by decide +kernel)⟩

theorem base_evaluation_valid :
    EvaluationValid baseEvaluation ∧
      readValidEvaluationRecord baseEvaluationV = some baseEvaluation := by
  decide +kernel

/-- Labels keep their order and multiplicity. Repeated labels and multi-digit labels are
consistent. -/
theorem labels_retained :
    (readValidEvaluationRecord (setMember "targets" (naturals ["3", "1", "1"])
      baseEvaluationV)).map (fun ev => ev.targets) = some [3, 1, 1] ∧
    (readValidEvaluationRecord (setMember "targets" (naturals ["6", "6", "6"])
      baseEvaluationV)).map (fun ev => ev.targets) = some [6, 6, 6] ∧
    (readValidEvaluationRecord (evaluationV "10" artifactV "eval" artifactV "4" "val"
      ["10", "1", "10", "2"])).map (fun ev => (ev.classes, ev.size, ev.targets)) =
      some (10, 4, [10, 1, 10, 2]) := by
  decide +kernel

/-- Exactly five classes are accepted, as is a single example. -/
theorem five_classes_accepted :
    (readValidEvaluationRecord (evaluationV "5" artifactV "eval" artifactV "3" "val"
      ["5", "1", "5"])).map (fun ev => ev.targets) = some [5, 1, 5] ∧
    (readValidEvaluationRecord (evaluationV "5" artifactV "eval" artifactV "1" "val"
      ["5"])).map (fun ev => (ev.size, ev.targets)) = some (1, [5]) := by
  decide +kernel

/-- Dataset and preprocessing references are kept apart, with every member. -/
theorem references_retained :
    readTrainingRecord (trainingV "16" (refV "dataRef" "1024" otherDigest)
      (refV "prepRef" "7" emptyDigest) "120") =
      some ⟨⟨"dataRef", 1024, otherDigest⟩, ⟨"prepRef", 7, emptyDigest⟩, 120, 16⟩ ∧
    (readEvaluationRecord (setMember "preprocessing" (refV "prepRef" "7" emptyDigest)
      baseEvaluationV)).map (fun ev => (ev.dataset, ev.preprocessing)) =
      some (artifact, ⟨"prepRef", 7, emptyDigest⟩) := by
  decide +kernel

/-- The general member-by-member theorem, instantiated: the original reference members are the
canonical encodings of the decoded references, and the split is the literal `"val"`. -/
theorem base_evaluation_syntax :
    field? baseEvaluationV "dataset" = some (writeRef artifact) ∧
    field? baseEvaluationV "preprocessing" = some (writeRef artifact) ∧
    field? baseEvaluationV "split" = some (.string "val") := by
  obtain ⟨_, _, _, ⟨hd, _⟩, _, ⟨hp, _⟩, _, ⟨hs, _⟩, _⟩ :=
    (readEvaluationRecord_iff_members baseEvaluationV baseEvaluation).mp base_evaluation_decodes
  exact ⟨hd, hp, hs⟩

/-! ## Structural rejections -/

theorem split_rejections :
    readEvaluationRecord (setMember "split" (.string "train") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "split" (.string "test") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "split" (.string "Val") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "split" (.string "val ") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "split" (.string "") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "split" .null baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "split" (naturals ["val"]) baseEvaluationV) = none := by
  decide +kernel

/-- The general split theorem, instantiated. -/
theorem train_split_rejected_generally :
    readEvaluationRecord (setMember "split" (.string "train") baseEvaluationV) = none :=
  readEvaluationRecord_rejects_split (child := .string "train") (by decide +kernel)
    (by decide +kernel)

theorem member_rejections :
    readEvaluationRecord (dropMember "split" baseEvaluationV) = none ∧
    readEvaluationRecord (dropMember "targets" baseEvaluationV) = none ∧
    readEvaluationRecord (dropMember "id" baseEvaluationV) = none ∧
    readEvaluationRecord (appendMember "zextension" .null baseEvaluationV) = none ∧
    readEvaluationRecord (appendMember "targets" (naturals ["1", "6", "3"]) baseEvaluationV) =
      none ∧
    readEvaluationRecord (duplicateMember "size" baseEvaluationV) = none ∧
    readEvaluationRecord (duplicateMember "targets" baseEvaluationV) = none ∧
    readEvaluationRecord (swapFirstTwo baseEvaluationV) = none ∧
    readEvaluationRecord (.array [baseEvaluationV]) = none ∧
    readEvaluationRecord (.string "eval") = none := by
  decide +kernel

/-- The general closed-key theorem, instantiated on an extra member in sorted position. -/
theorem extra_member_rejected_generally :
    readEvaluationRecord (.object [("classes", .string "6"), ("dataset", artifactV),
      ("id", .string "eval"), ("preprocessing", artifactV), ("size", .string "3"),
      ("split", .string "val"), ("targets", naturals ["1", "6", "3"]),
      ("zextension", .null)]) = none :=
  readEvaluationRecord_rejects_keys (by decide +kernel)

/-- The general closed-key theorem, instantiated on a repeated member. -/
theorem duplicate_member_rejected_generally :
    readTrainingRecord (.object [("batchSize", .string "2"), ("dataset", artifactV),
      ("dataset", artifactV), ("preprocessing", artifactV), ("size", .string "3")]) = none :=
  readTrainingRecord_rejects_keys (by decide +kernel)

/-- Zero counts violate the `P` grammar; other malformed counts violate the `N` grammar. -/
theorem count_rejections :
    readEvaluationRecord (setMember "size" (.string "0") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "classes" (.string "0") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "size" (.string "03") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "size" (.string "-3") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "size" (.string "3.0") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "size" (.string "") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "classes" (.string "+6") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "classes" (.boolean true) baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "size" (naturals ["3"]) baseEvaluationV) = none ∧
    readTrainingRecord (setMember "size" (.string "0") baseTrainingV) = none ∧
    readTrainingRecord (setMember "batchSize" (.string "0") baseTrainingV) = none ∧
    readTrainingRecord (setMember "batchSize" (.string "02") baseTrainingV) = none ∧
    readTrainingRecord (setMember "size" .null baseTrainingV) = none := by
  decide +kernel

theorem training_member_rejections :
    readTrainingRecord (dropMember "batchSize" baseTrainingV) = none ∧
    readTrainingRecord (appendMember "zextension" .null baseTrainingV) = none ∧
    readTrainingRecord (appendMember "split" (.string "val") baseTrainingV) = none ∧
    readTrainingRecord (duplicateMember "preprocessing" baseTrainingV) = none ∧
    readTrainingRecord (swapFirstTwo baseTrainingV) = none ∧
    readTrainingRecord baseEvaluationV = none ∧
    readEvaluationRecord baseTrainingV = none := by
  decide +kernel

theorem target_syntax_rejections :
    readEvaluationRecord (setMember "targets" (naturals ["1", "06", "3"]) baseEvaluationV) =
      none ∧
    readEvaluationRecord (setMember "targets" (naturals ["1", "-6", "3"]) baseEvaluationV) =
      none ∧
    readEvaluationRecord (setMember "targets" (naturals ["1", "6.0", "3"]) baseEvaluationV) =
      none ∧
    readEvaluationRecord (setMember "targets" (.array [.string "1", .null, .string "3"])
      baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "targets" (.string "1") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "targets" (.object []) baseEvaluationV) = none := by
  decide +kernel

theorem identifier_and_reference_rejections :
    readEvaluationRecord (setMember "id" (.string "1eval") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "id" (.string "") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "id" (.string "eval id") baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "dataset" (refV "artifact" "00" emptyDigest)
      baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "dataset" (refV "1artifact" "0" emptyDigest)
      baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "preprocessing" (refV "artifact" "0"
      "E3B0C44298FC1C149AFBF4C8996FB92427AE41E4649B934CA495991B7852B855") baseEvaluationV) =
      none ∧
    readEvaluationRecord (setMember "preprocessing" (refV "artifact" "0" "e3b0")
      baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "dataset" (dropMember "sha256" artifactV)
      baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "dataset" (appendMember "zextension" .null artifactV)
      baseEvaluationV) = none ∧
    readEvaluationRecord (setMember "dataset" (.string "artifact") baseEvaluationV) = none ∧
    readTrainingRecord (setMember "preprocessing" (refV "artifact" "-1" emptyDigest)
      baseTrainingV) = none ∧
    readTrainingRecord (setMember "dataset" (swapFirstTwo artifactV) baseTrainingV) = none := by
  decide +kernel

/-! ## Consistency: decoded, then rejected by `EvaluationValid` -/

/-- The structural reader retains these records unchanged; the separate check rejects them. -/
theorem consistency_is_separate :
    (readEvaluationRecord (setMember "targets" (naturals ["1", "6"]) baseEvaluationV)).map
      (fun ev => (ev.targets, decide (EvaluationValid ev))) = some ([1, 6], false) ∧
    (readEvaluationRecord (setMember "targets" (naturals ["1", "6", "3", "2"])
      baseEvaluationV)).map (fun ev => (ev.targets, decide (EvaluationValid ev))) =
      some ([1, 6, 3, 2], false) ∧
    (readEvaluationRecord (setMember "targets" (naturals []) baseEvaluationV)).map
      (fun ev => (ev.targets, decide (EvaluationValid ev))) = some ([], false) ∧
    (readEvaluationRecord (setMember "targets" (naturals ["0", "6", "3"]) baseEvaluationV)).map
      (fun ev => (ev.targets, decide (EvaluationValid ev))) = some ([0, 6, 3], false) ∧
    (readEvaluationRecord (setMember "targets" (naturals ["1", "7", "3"]) baseEvaluationV)).map
      (fun ev => (ev.targets, decide (EvaluationValid ev))) = some ([1, 7, 3], false) ∧
    (readEvaluationRecord (evaluationV "4" artifactV "eval" artifactV "3" "val"
      ["1", "4", "3"])).map (fun ev => (ev.classes, decide (EvaluationValid ev))) =
      some (4, false) := by
  decide +kernel

theorem consistency_rejections :
    readValidEvaluationRecord (setMember "targets" (naturals ["1", "6"]) baseEvaluationV) =
      none ∧
    readValidEvaluationRecord (setMember "targets" (naturals ["0", "6", "3"])
      baseEvaluationV) = none ∧
    readValidEvaluationRecord (setMember "targets" (naturals ["1", "7", "3"])
      baseEvaluationV) = none ∧
    readValidEvaluationRecord (evaluationV "4" artifactV "eval" artifactV "3" "val"
      ["1", "4", "3"]) = none := by
  decide +kernel

/-! ## Downstream values -/

/-- Length and SHA-256 of `example-expected.json` as stated in `examples.md`; not recomputed
here. -/
def baseDocument : Ref :=
  ⟨"expectedBytes", 2112, "2daff7e4072ddf0495c8bdd26daf8a73433110708857bd331df864ed73d4e2db"⟩

/-- The Expected subrecord of the base experiment, built from the decoded records. `3`, `2` and
`1` are that experiment's `conditions.trainingExamples`, `conditions.batchSize` and
`conditions.evaluationCrops`. -/
def baseExpected : Expected :=
  expectedOfRecords baseDocument .synthetic "experiment" baseEvaluation baseTraining 3 2 1

theorem base_supplies :
    EvaluationSupplies baseEvaluation baseExpected ∧ TrainingSupplies baseTraining baseExpected :=
  expectedOfRecords_supplies baseDocument .synthetic "experiment" baseEvaluation baseTraining 3 2 1

/-- Every member, written independently. -/
theorem base_expected_members :
    baseExpected =
      { document := baseDocument, purpose := .synthetic, experiment := "experiment",
        evaluation := "eval", dataset := artifact, preprocessing := artifact,
        evaluationSize := 3, classes := 6, targets := [1, 6, 3], trainingDataset := artifact,
        trainingPreprocessing := artifact, trainingSize := 3, trainingBatchSize := 2,
        conditionTrainingExamples := 3, conditionBatchSize := 2, evaluationCrops := 1 } :=
  rfl

/-- The general preservation theorems, instantiated: the references of `Expected` consumed
later are the original syntax of the decoded records. -/
theorem base_references_original :
    field? baseEvaluationV "dataset" = some (writeRef baseExpected.dataset) ∧
    field? baseEvaluationV "preprocessing" = some (writeRef baseExpected.preprocessing) ∧
    field? baseTrainingV "dataset" = some (writeRef baseExpected.trainingDataset) ∧
    field? baseTrainingV "preprocessing" = some (writeRef baseExpected.trainingPreprocessing) :=
  ⟨(suppliedEvaluation_original base_evaluation_decodes base_supplies.1).2.1,
    (suppliedEvaluation_original base_evaluation_decodes base_supplies.1).2.2.1,
    (suppliedTraining_original base_training_decodes base_supplies.2).1,
    (suppliedTraining_original base_training_decodes base_supplies.2).2.1⟩

theorem base_expected_geometry :
    ExpectedGeometry baseExpected ∧ geometry baseExpected .train = ⟨3, 2, 1⟩ ∧
      geometry baseExpected .test = ⟨3, 2, 1⟩ := by
  decide +kernel

/-- The reduction theorem, instantiated: given the decoded records, only the Experiment-level
conjuncts of `ExpectedGeometry` remain. -/
theorem base_geometry_reduction :
    ExpectedGeometry baseExpected ↔
      baseExpected.trainingSize = baseExpected.conditionTrainingExamples ∧
        baseExpected.trainingBatchSize = baseExpected.conditionBatchSize ∧
        0 < baseExpected.evaluationCrops ∧
        baseExpected.evaluationCrops ≤ baseExpected.conditionBatchSize :=
  expectedGeometry_iff_conditions base_evaluation_decodes base_training_decodes
    base_evaluation_valid.1 base_supplies.1 base_supplies.2

/-- The label reading of the existing evaluation projection succeeds on the built subrecord.
Each label is the declared target minus one. -/
theorem base_labels :
    ∃ labels : Fin baseExpected.evaluationSize → Fin baseExpected.classes,
      EmpiricalClassification.collectFin (fun i : Fin baseExpected.evaluationSize =>
          baseExpected.targets[i.val]?.bind (readLabel baseExpected.classes)) = some labels ∧
        ∀ i : Fin baseExpected.evaluationSize,
          baseExpected.targets[i.val]? = some ((labels i).val + 1) :=
  labels_supplied base_evaluation_valid.1 base_supplies.1

/-- A target above `classes` has no label in that reading. -/
theorem out_of_range_has_no_labels :
    ¬ ∃ labels : Fin 3 → Fin 6, EmpiricalClassification.collectFin
      (fun i : Fin 3 => [1, 7, 3][i.val]?.bind (readLabel 6)) = some labels := by
  rintro ⟨labels, h⟩
  have h7 := range_of_collectLabels (by rfl) h 7 (by decide)
  omega

/-- Supplying a subrecord is exact: reordered targets, or another identifier with equal
contents, do not supply it. -/
theorem supplies_is_exact :
    ¬ EvaluationSupplies baseEvaluation { baseExpected with targets := [6, 1, 3] } ∧
    ¬ EvaluationSupplies { baseEvaluation with id := "eval2" } baseExpected := by
  decide +kernel

end AdamW.EmpiricalV2.ExpectedDataDecodeChecks
