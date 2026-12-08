import ModernClassifierMeasurement
import ModernClassifierFixture

/-!
Executable test of the designated classifier measurement on three explicit samples, with one
supplied checkpoint per case and the fixture configuration.

**Inputs shared by every case.**

- Configuration: `ModernClassifierFixture.fixtureConfig`. Every BatchNorm
  epsilon is `1e-5`; in `.eval` it is rounded once to a positive binary32 value.
- Samples: three. Every image coordinate is the binary32 word `0x00000000`. Each target
  tensor is the one-hot binary32 vector of the sample's label. The measurement does not read
  target tensors; it reads the labels of the evaluation set, which is built from the same
  explicit label list.
- Batching: name `"eval"`, maximum batch size two. The library emits batches of lengths two
  and one, so the classifier is evaluated at both lengths.
- Checkpoint: supplied, typed at source batch size one. It is not initialized, trained or
  selected. In the batch-free reference order of `ModernClassifierStateTransport` (stem,
  groups one to three, head weight `[10, 256]`, head bias `[10]`), every tensor holds the word
  `0x00000000` except the head bias, which each case supplies.

**Cases.**

| case | head bias | labels | each of the three rows | measurement |
|---|---|---|---|---|
| `baseline` | ten zero words | `[0, 0, 1]` | ten zeros; Top-1 class 0 | rate `1/3` |
| `head-bias` | words below | `[0, 0, 1]` | `1, 5, -1, 2, -2, 3, -3, 0, 1/2, 0`; class 1 | rate `2/3` |
| `final-label` | ten zero words | `[0, 0, 0]` | ten zeros; Top-1 class 0 | rate `0` |
| `nan-bias` | nine zero words, then `0x7FC00000` | `[0, 0, 1]` | `nonfinite` | fails at position 0 |

The `head-bias` words for classes 0 to 9 are `0x3F800000`, `0x40A00000`, `0xBF800000`,
`0x40000000`, `0xC0000000`, `0x40400000`, `0xC0400000`, `0x00000000`, `0x3F000000` and
`0x00000000`. The `final-label` case changes only the label of sample 2, both in its target
tensor and in the evaluation set. The three finite rates are pairwise distinct.

**Expected values, derived from the source.** Every state tensor and image coordinate is
positive zero. The convolutions and their biases give zero. BatchNorm in `.eval`
(`Norm.batchNormEval`) computes `(x - mean) * inv (sqrt (max var 0 + eps)) * scale + bias`.
With zero running variance the denominator is `sqrt eps`, which is positive and finite because
`eps` is positive, and the centred input, scale and bias are zero. ReLU, the Shake combination
with coefficient one-half, residual sums, average pooling and the zero head weight therefore
give zero features. Each head row is a sum of zero products plus the bias. Adding a zero to a
finite word returns its exact value, so each row decodes to the exact values of the bias words,
and a NaN bias word stays NaN. `ModernTop1.rowTop1` selects the first maximum, which gives the
classes in the table. The rates follow from the labels: `baseline` mismatches only at position
2, the length-one final batch; `head-bias` mismatches at positions 0 and 1; `final-label` has
no mismatch. With a NaN in every row, `ModernTop1.evaluate` reports its first failed position,
0, and no rate exists. These values are derived from the source; they are not observed outputs.

**Endpoints.**

- `testError-<case>` calls the actual `ModernClassifierMeasurement.testError` once
  (`measuredTestError`) and compares the returned value exactly with the expected rate or
  failure. It checks the returned value only, not row values.
- `rows-<case>` calls the actual `ModernClassifierMeasurement.completeRows` once
  (`measuredRows`). It checks the exact decoded scores and the Top-1 decision of each of the
  three rows, or that each of the three rows is `nonfinite` and rejected. It then applies
  `evaluationFromRows` to that same result and checks every prediction, every target and the
  exact rate, or the row failure. `testError_eq_rows` proves that `testError` is
  `errorFraction` mapped over `evaluationFromRows` of `completeRows`, and
  `measuredTestError_eq_rows` instantiates it for these inputs. This helper yields `testError`'s
  value without a second classifier evaluation, but it is not a call of `testError`.
- `fixture` evaluates no classifier. It checks the library batch lengths; the exact decoding
  and Top-1 class of each supplied head bias through `ModernBinaryTop1.tensorRow` and
  `ModernTop1.rowTop1`; each expected rate against a mismatch count that does not use
  `ModernTop1`; that the finite rates are distinct; and that each one-hot target decodes to its
  label.
- `stages-baseline` is a diagnostic, not an endpoint of the measurement. It runs, stage by
  stage, the operations that `completeRows` applies to the first emitted batch of the
  `baseline` stream, with flushed markers (section *First-batch stage diagnostic*). It does not
  call `testError`, evaluates no second batch and yields no rate.

**Command line.** Arguments name cases (`fixture`, `rows-<case>`, `testError-<case>`,
`stages-baseline`), run in the given order. Every name is validated before any case runs. No
argument, or an unknown name, prints the case list and exits with code 2. Each check prints a
`CHECK` line, each case a `CASE` line with its endpoint and elapsed milliseconds, and the run a
`SUMMARY` line, all as `key=value` fields. The exit code is 0 when every check of every selected
case passes and 1 otherwise. A failure keeps its stage and original message. The diagnostic case
also prints `DIAGNOSTIC` and `STAGE` lines and flushes standard output after each of its lines;
the other cases print as before, without flushing.

**Operation contracts.** Compiled execution uses TorchLean's `implemented_by` replacements of
`Rep.const`, `Rep.map`, `Rep.zipWith` and `Rep.stack` (`constFast`, `mapFast`, `zipWithFast`,
`stackFast`), proved `csimp` replacements in TorchLean and FloatLib, and any `extern` symbol
reached through the import closure. Their agreement with the logical definitions is not
established here. A passing run is test evidence about compiled execution on these inputs. It
is not a Lean proof that the measurement succeeds, of numerical stability for other inputs, or
of agreement with a native framework.

**Not established.** That these images or labels describe dataset samples; the provenance of
the supplied checkpoint; success, finiteness or cost for other configurations, checkpoints or
inputs.
-/

namespace ModernClassifierMeasurementExecutable

open ModernClassifierEvaluation (Binary32)

/-! ### Binary32 words -/

/-- The binary32 value with the given 32-bit interchange word. -/
def binaryWord (bits : Nat) : Binary32 :=
  FloatLib.Floats.ExecFloat.Binary.ofNatBits bits

/-- Positive zero, word `0x00000000`. -/
def zeroWord : Binary32 :=
  binaryWord 0x00000000

/-- One, word `0x3F800000`. -/
def oneWord : Binary32 :=
  binaryWord 0x3F800000

/-! ### The supplied checkpoint -/

/-- A head bias holding the listed words at classes `0, …, 9`. -/
def headBias (bits : List Nat) : TorchLean.Tensor Binary32 [10] :=
  TorchLean.Tensor.dim fun (j : Fin 10) =>
    TorchLean.Tensor.scalar (binaryWord (bits.getD j.val 0))

/-- The supplied state in the batch-free reference order: stem, groups one to three, head
weight `[10, 256]`, head bias `[10]`. Every tensor holds the zero word except the head bias. -/
def batchFreeCheckpoint (bits : List Nat) :
    TorchLean.TensorPack Binary32 ModernClassifierStateTransport.batchFreeShapes :=
  TorchLean.TensorPack.append
    (TorchLean.TensorPack.fill zeroWord :
      TorchLean.TensorPack Binary32 ModernClassifierStateTransport.stemStateShapes)
    (TorchLean.TensorPack.append
      (TorchLean.TensorPack.fill zeroWord :
        TorchLean.TensorPack Binary32 (ModernClassifierStateTransport.groupStateShapes 16 32 64))
      (TorchLean.TensorPack.append
        (TorchLean.TensorPack.fill zeroWord :
          TorchLean.TensorPack Binary32
            (ModernClassifierStateTransport.groupStateShapes 64 64 128))
        (TorchLean.TensorPack.append
          (TorchLean.TensorPack.fill zeroWord :
            TorchLean.TensorPack Binary32
              (ModernClassifierStateTransport.groupStateShapes 128 128 256))
          (TorchLean.TensorPack.pair
            (TorchLean.Tensor.full [10, Spec.Shape.size [256, 1, 1]] zeroWord)
            (headBias bits)))))

/-- The same supplied state at the measurement's checkpoint type, source batch size one and
the fixture configuration, read through the proved equation `classifierShapes_eq`. No tensor
is changed. -/
def suppliedCheckpoint (bits : List Nat) :
    TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes 1 ModernClassifierFixture.batchOne
        ModernClassifierFixture.fixtureConfig) :=
  TorchLean.TensorPack.cast
    (ModernClassifierStateTransport.classifierShapes_eq 1 ModernClassifierFixture.batchOne
      ModernClassifierFixture.fixtureConfig).symm
    (batchFreeCheckpoint bits)

/-! ### The three samples and their labels -/

/-- The image of every sample: shape `[3, 32, 32]`, every coordinate the zero word. -/
def zeroImage : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape :=
  TorchLean.Tensor.full ModernEvaluationCollation.imageShape zeroWord

/-- The one-hot binary32 target of a label. The measurement does not read it. -/
def oneHotTarget (label : Fin 10) : TorchLean.Tensor Binary32 [10] :=
  TorchLean.Tensor.dim fun (j : Fin 10) =>
    TorchLean.Tensor.scalar (if j = label then oneWord else zeroWord)

/-- The label of sample `t` in an explicit label list. -/
def labelAt (labels : List (Fin 10)) (t : Fin 3) : Fin 10 :=
  labels.getD t.val 0

/-- Sample `t`: the zero image and the one-hot target of its label. -/
def sampleAt (labels : List (Fin 10)) (t : Fin 3) :
    ModernClassifierMeasurement.ImageSample [10] :=
  { input := zeroImage, target := oneHotTarget (labelAt labels t) }

/-- The three supplied samples, in order. -/
def imageStream (labels : List (Fin 10)) :
    TorchLean.Data.SampleStream (ModernClassifierMeasurement.ImageSample [10]) :=
  TorchLean.Data.SampleStream.fromFunction 3 (sampleAt labels)

/-- Distinct example identifiers for the three positions. -/
def exampleName (t : Fin 3) : String :=
  if t = 0 then "synthetic-zero-image-0"
  else if t = 1 then "synthetic-zero-image-1"
  else "synthetic-zero-image-2"

theorem exampleName_injective : Function.Injective exampleName := by
  first
    | decide
    | (intro a b h
       fin_cases a <;> fin_cases b <;> first | rfl | (simp [exampleName] at h))

/-- The evaluation set: the three identifiers and the explicit labels. -/
def evaluationSet (labels : List (Fin 10)) : AdamW.EvaluationSet 3 10 where
  nonempty := by decide
  exampleId := exampleName
  uniqueIds := exampleName_injective
  target := labelAt labels

/-- The evaluation set at the type required by `testError` for this stream. -/
def streamEvaluationSet (labels : List (Fin 10)) :
    AdamW.EvaluationSet (imageStream labels).size 10 :=
  evaluationSet labels

/-! ### Executed endpoints and the shared-rows helper -/

/-- One call of the actual `testError`: batching name `"eval"`, maximum batch size two, the
three samples, the evaluation set, the fixture configuration and the supplied checkpoint at
source batch size one. -/
def measuredTestError (labels : List (Fin 10)) (bits : List Nat) :
    Except (ModernClassifierMeasurement.MeasurementFailure (imageStream labels).size) ℚ :=
  ModernClassifierMeasurement.testError "eval" 2 (imageStream labels) (streamEvaluationSet labels)
    ModernClassifierFixture.fixtureConfig 1 ModernClassifierFixture.batchOne
    (suppliedCheckpoint bits)

/-- One call of the actual `completeRows` on the same inputs. -/
def measuredRows (labels : List (Fin 10)) (bits : List Nat) :
    Except ModernClassifierMeasurement.RowsFailure
      (Fin (imageStream labels).size → ModernTop1.ScoreRow) :=
  ModernClassifierMeasurement.completeRows "eval" 2 (imageStream labels)
    ModernClassifierFixture.fixtureConfig 1 ModernClassifierFixture.batchOne
    (suppliedCheckpoint bits)

/-- The rest of the checkpoint evaluation applied to an already computed complete-rows
result: the same `mapError`, `bind`, `cellEvaluation` and `mapError` composition as the body
of `ModernClassifierMeasurement.checkpointEvaluation`. -/
def evaluationFromRows {n : Nat} (s : AdamW.EvaluationSet n 10)
    (rows : Except ModernClassifierMeasurement.RowsFailure (Fin n → ModernTop1.ScoreRow)) :
    Except (ModernClassifierMeasurement.MeasurementFailure n) (ModernTop1.Evaluation n) :=
  (rows.mapError ModernClassifierMeasurement.MeasurementFailure.rows).bind fun complete =>
    (ModernMeasurementCollection.cellEvaluation s complete).mapError
      ModernClassifierMeasurement.MeasurementFailure.row

/-- The checkpoint evaluation is `evaluationFromRows` of the complete rows. -/
theorem checkpointEvaluation_eq_rows {τ : Spec.Shape} (name : String) (batchSize : Nat)
    (stream : TorchLean.Data.SampleStream (ModernClassifierMeasurement.ImageSample τ))
    (s : AdamW.EvaluationSet stream.size 10) (cfg : ModernShakeClassifier.ClassifierConfig)
    (sourceBatch : Nat) (sourcePositive : 0 < sourceBatch)
    (checkpoint : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes sourceBatch sourcePositive cfg)) :
    ModernClassifierMeasurement.checkpointEvaluation name batchSize stream s cfg sourceBatch
        sourcePositive checkpoint =
      evaluationFromRows s
        (ModernClassifierMeasurement.completeRows name batchSize stream cfg sourceBatch
          sourcePositive checkpoint) := by
  first
    | (unfold ModernClassifierMeasurement.checkpointEvaluation evaluationFromRows; rfl)
    | rfl

/-- **The composition equation.** `testError` is `errorFraction` mapped over
`evaluationFromRows` of the complete rows. This is an equation of definitions; it asserts no
success. -/
theorem testError_eq_rows {τ : Spec.Shape} (name : String) (batchSize : Nat)
    (stream : TorchLean.Data.SampleStream (ModernClassifierMeasurement.ImageSample τ))
    (s : AdamW.EvaluationSet stream.size 10) (cfg : ModernShakeClassifier.ClassifierConfig)
    (sourceBatch : Nat) (sourcePositive : 0 < sourceBatch)
    (checkpoint : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes sourceBatch sourcePositive cfg)) :
    ModernClassifierMeasurement.testError name batchSize stream s cfg sourceBatch sourcePositive
        checkpoint =
      (evaluationFromRows s
        (ModernClassifierMeasurement.completeRows name batchSize stream cfg sourceBatch
          sourcePositive checkpoint)).map ModernTop1.errorFraction := by
  first
    | (unfold ModernClassifierMeasurement.testError
       rw [checkpointEvaluation_eq_rows])
    | rfl

/-- The same equation for this executable's inputs: the `testError` endpoint is the error
fraction of `evaluationFromRows` applied to the `completeRows` endpoint. -/
theorem measuredTestError_eq_rows (labels : List (Fin 10)) (bits : List Nat) :
    measuredTestError labels bits =
      (evaluationFromRows (streamEvaluationSet labels) (measuredRows labels bits)).map
        ModernTop1.errorFraction := by
  first
    | exact testError_eq_rows "eval" 2 (imageStream labels) (streamEvaluationSet labels)
        ModernClassifierFixture.fixtureConfig 1 ModernClassifierFixture.batchOne
        (suppliedCheckpoint bits)
    | (unfold measuredTestError measuredRows
       exact testError_eq_rows _ _ _ _ _ _ _ _)

/-- The lengths of the batches emitted by the library batching of the indexed stream, the
batching that `completeRows` uses. No classifier is evaluated. -/
def emittedLengths (labels : List (Fin 10)) : Option (List Nat) :=
  match TorchLean.Data.SampleStream.batches "eval" 2
      (ModernEvaluationBatchCoverage.indexed (imageStream labels)) with
  | .ok batches => some (batches.toList.map fun batch => batch.size)
  | .error _ => none

/-! ### Cases -/

/-- Expectations of a case whose rows are finite. -/
structure FiniteExpectation where
  /-- The exact decoded scores of each of the three rows. -/
  scores : List ℚ
  /-- The Top-1 class of each of the three rows. -/
  prediction : Fin 10
  /-- The exact rate. -/
  rate : ℚ

/-- One case: its name, head-bias words and explicit labels. `finite = none` means that each
of the three rows must be `nonfinite` and the measurement must fail at position 0 with reason
`nonfinite`. -/
structure Scenario where
  name : String
  biasBits : List Nat
  labels : List (Fin 10)
  finite : Option FiniteExpectation

/-- Ten zero words. -/
def zeroBiasBits : List Nat :=
  List.replicate 10 0x00000000

def baselineScenario : Scenario where
  name := "baseline"
  biasBits := zeroBiasBits
  labels := [0, 0, 1]
  finite := some { scores := List.replicate 10 0, prediction := 0, rate := 1 / 3 }

def headBiasScenario : Scenario where
  name := "head-bias"
  biasBits := [0x3F800000, 0x40A00000, 0xBF800000, 0x40000000, 0xC0000000,
    0x40400000, 0xC0400000, 0x00000000, 0x3F000000, 0x00000000]
  labels := [0, 0, 1]
  finite := some
    { scores := [1, 5, -1, 2, -2, 3, -3, 0, 1 / 2, 0], prediction := 1, rate := 2 / 3 }

def finalLabelScenario : Scenario where
  name := "final-label"
  biasBits := zeroBiasBits
  labels := [0, 0, 0]
  finite := some { scores := List.replicate 10 0, prediction := 0, rate := 0 }

def nanBiasScenario : Scenario where
  name := "nan-bias"
  biasBits := [0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
    0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x7FC00000]
  labels := [0, 0, 1]
  finite := none

/-- Every case, in order. -/
def scenarios : List Scenario :=
  [baselineScenario, headBiasScenario, finalLabelScenario, nanBiasScenario]

/-- The rate of a constant prediction, from the labels alone: the number of differing labels
over three. It does not use `ModernTop1`. -/
def independentRate (labels : List (Fin 10)) (prediction : Fin 10) : ℚ :=
  ((labels.filter fun label => label != prediction).length : ℚ) / 3

/-- Whether no value occurs twice. -/
def pairwiseDistinct : List ℚ → Bool
  | [] => true
  | q :: rest => !(rest.contains q) && pairwiseDistinct rest

/-! ### Observations of results -/

/-- Whether a row decodes to exactly the expected scores. -/
def rowHasScores (expected : List ℚ) : ModernTop1.ScoreRow → Bool
  | .scores values => values.toList == expected
  | _ => false

/-- Whether a row is `nonfinite`. -/
def rowIsNonfinite : ModernTop1.ScoreRow → Bool
  | .nonfinite => true
  | _ => false

/-- Whether a Top-1 decision selected this class. -/
def top1Is (selected : Fin 10) : Except ModernTop1.RowError (Fin 10) → Bool
  | .ok observed => observed == selected
  | .error _ => false

/-- Whether a Top-1 decision rejected the row as `nonfinite`. -/
def top1RejectedNonfinite : Except ModernTop1.RowError (Fin 10) → Bool
  | .error .nonfinite => true
  | _ => false

/-- Whether a measurement result is exactly this rate. -/
def rateIs {n : Nat} (expected : ℚ) :
    Except (ModernClassifierMeasurement.MeasurementFailure n) ℚ → Bool
  | .ok observed => observed == expected
  | .error _ => false

/-- Whether a measurement result is the row failure at position 0 with reason `nonfinite`. -/
def failsAtFirstNonfinite {n : Nat} {α : Type} :
    Except (ModernClassifierMeasurement.MeasurementFailure n) α → Bool
  | .error (.row (position, .nonfinite)) => position.val == 0
  | _ => false

/-! ### Reporting -/

/-- A rational as `numerator/denominator`. -/
def ratText (q : ℚ) : String :=
  toString q.num ++ "/" ++ toString q.den

/-- Rationals as `[a,b,c]`. -/
def ratsText (values : List ℚ) : String :=
  "[" ++ ",".intercalate (values.map ratText) ++ "]"

/-- A value with no whitespace or `=`, so that each line splits into `key=value` fields. -/
def token (text : String) : String :=
  text.map fun c => if c == ' ' || c == '\n' || c == '\t' || c == '=' then '_' else c

/-- Natural numbers as `a,b,c`. -/
def natsText (values : List Nat) : String :=
  ",".intercalate (values.map toString)

def rowErrorText : ModernTop1.RowError → String
  | .missing => "missing"
  | .nonfinite => "nonfinite"
  | .computationFailed message => "computationFailed:" ++ message
  | .empty => "empty"
  | .wrongClassCount actual => "wrongClassCount:" ++ toString actual
  | .argmaxFailed => "argmaxFailed"

def evaluationFailureText : ModernClassifierEvaluation.EvaluationFailure → String
  | .builder message => "builder:" ++ message
  | .observers count => "observers:" ++ toString count
  | .outputIndex message => "outputIndex:" ++ message
  | .execution message => "execution:" ++ message

def rowsFailureText : ModernClassifierMeasurement.RowsFailure → String
  | .batching message => "batching:" ++ message
  | .emptyBatch batch => "emptyBatch:" ++ toString batch
  | .collation batch message => "collation:" ++ toString batch ++ ":" ++ message
  | .evaluation batch failure =>
      "evaluation:" ++ toString batch ++ ":" ++ evaluationFailureText failure
  | .placement positions => "placement:" ++ natsText positions

def measurementFailureText {n : Nat} : ModernClassifierMeasurement.MeasurementFailure n → String
  | .rows failure => "rows:" ++ rowsFailureText failure
  | .row (position, reason) => "row:" ++ toString position.val ++ ":" ++ rowErrorText reason

/-- A measurement result: the rendered value, or the failure with its stage and message. -/
def outcomeText {n : Nat} {α : Type} (valueText : α → String) :
    Except (ModernClassifierMeasurement.MeasurementFailure n) α → String
  | .ok value => valueText value
  | .error failure => measurementFailureText failure

def scoreRowText : ModernTop1.ScoreRow → String
  | .missing => "missing"
  | .nonfinite => "nonfinite"
  | .computationFailed message => "computationFailed:" ++ message
  | .tensor _ => "exact-tensor"
  | .scores values => ratsText values.toList

def top1Text : Except ModernTop1.RowError (Fin 10) → String
  | .ok selected => toString selected.val
  | .error reason => "error:" ++ rowErrorText reason

/-- The library batch lengths of a case's stream, as `a,b`. -/
def emittedLengthsText (labels : List (Fin 10)) : String :=
  match emittedLengths labels with
  | some lengths => natsText lengths
  | none => "batching-failed"

/-- Print one machine-readable check line and return whether it passed. -/
def reportCheck (caseName checkName observed expected : String) (passed : Bool) : IO Bool := do
  IO.println ("CHECK case=" ++ caseName ++ " check=" ++ checkName ++ " status=" ++
    (if passed then "pass" else "fail") ++ " observed=" ++ token observed ++
    " expected=" ++ token expected)
  pure passed

/-- Print the inputs of a case. -/
def printFixture (caseName : String) (sc : Scenario) : IO Unit :=
  IO.println ("FIXTURE case=" ++ caseName ++ " samples=3 max_batch=2 labels=" ++
    natsText (sc.labels.map Fin.val) ++ " head_bias_words=" ++ natsText sc.biasBits ++
    " image_word=0 other_state_word=0 checkpoint=supplied source_batch=1" ++
    " config=ModernClassifierFixture.fixtureConfig")

/-- Print the case line and return whether every check passed. -/
def finishCase (caseName endpoint : String) (failures elapsed : Nat) : IO Bool := do
  IO.println ("CASE case=" ++ caseName ++ " endpoint=" ++ endpoint ++ " status=" ++
    (if failures == 0 then "pass" else "fail") ++ " failed_checks=" ++ toString failures ++
    " elapsed_ms=" ++ toString elapsed)
  pure (failures == 0)

/-! ### Case runners -/

/-- The fixture checks. No classifier is evaluated. -/
@[noinline] def runFixtureCase : IO Bool := do
  let caseName := "fixture"
  let start ← IO.monoMsNow
  let mut failures : Nat := 0
  let rates := scenarios.filterMap fun sc => sc.finite.map fun e => e.rate
  if !(← reportCheck caseName "finite_rates_distinct" (ratsText rates) "three-distinct"
      (rates.length == 3 && pairwiseDistinct rates)) then
    failures := failures + 1
  for sc in scenarios do
    let lengths := emittedLengthsText sc.labels
    if !(← reportCheck caseName (sc.name ++ ".batch_lengths") lengths "2,1"
        (lengths == "2,1")) then
      failures := failures + 1
    if !(← reportCheck caseName (sc.name ++ ".label_count") (toString sc.labels.length) "3"
        (sc.labels.length == 3)) then
      failures := failures + 1
    let biasRow := ModernBinaryTop1.tensorRow (headBias sc.biasBits)
    let biasTop := ModernTop1.rowTop1 biasRow
    match sc.finite with
    | some e =>
        if !(← reportCheck caseName (sc.name ++ ".bias_decoded") (scoreRowText biasRow)
            (ratsText e.scores) (rowHasScores e.scores biasRow)) then
          failures := failures + 1
        if !(← reportCheck caseName (sc.name ++ ".bias_top1") (top1Text biasTop)
            (toString e.prediction.val) (top1Is e.prediction biasTop)) then
          failures := failures + 1
        let rate := independentRate sc.labels e.prediction
        if !(← reportCheck caseName (sc.name ++ ".independent_rate") (ratText rate)
            (ratText e.rate) (rate == e.rate)) then
          failures := failures + 1
    | none =>
        if !(← reportCheck caseName (sc.name ++ ".bias_decoded") (scoreRowText biasRow)
            "nonfinite" (rowIsNonfinite biasRow)) then
          failures := failures + 1
        if !(← reportCheck caseName (sc.name ++ ".bias_top1") (top1Text biasTop)
            "error:nonfinite" (top1RejectedNonfinite biasTop)) then
          failures := failures + 1
    for t in List.finRange 3 do
      let label := labelAt sc.labels t
      let targetTop := ModernTop1.rowTop1 (ModernBinaryTop1.tensorRow (oneHotTarget label))
      if !(← reportCheck caseName (sc.name ++ ".target" ++ toString t.val) (top1Text targetTop)
          (toString label.val) (top1Is label targetTop)) then
        failures := failures + 1
  let stop ← IO.monoMsNow
  finishCase caseName "none" failures (stop - start)

/-- The shared-rows endpoint: one call of `completeRows`, every row checked, then
`evaluationFromRows` on that same result, every prediction, target and the rate or failure
checked. -/
@[noinline] def runRowsCase (sc : Scenario) : IO Bool := do
  let caseName := "rows-" ++ sc.name
  printFixture caseName sc
  let mut failures : Nat := 0
  let lengths := emittedLengthsText sc.labels
  if !(← reportCheck caseName "batch_lengths" lengths "2,1" (lengths == "2,1")) then
    failures := failures + 1
  let start ← IO.monoMsNow
  let rows := measuredRows sc.labels sc.biasBits
  match rows with
  | .error failure =>
      let _ ← reportCheck caseName "complete_rows" (rowsFailureText failure) "ok" false
      failures := failures + 1
  | .ok complete =>
      for t in List.finRange (imageStream sc.labels).size do
        let row := complete t
        let top := ModernTop1.rowTop1 row
        let rowName := "row" ++ toString t.val
        match sc.finite with
        | some e =>
            if !(← reportCheck caseName (rowName ++ ".scores") (scoreRowText row)
                (ratsText e.scores) (rowHasScores e.scores row)) then
              failures := failures + 1
            if !(← reportCheck caseName (rowName ++ ".top1") (top1Text top)
                (toString e.prediction.val) (top1Is e.prediction top)) then
              failures := failures + 1
        | none =>
            if !(← reportCheck caseName (rowName ++ ".scores") (scoreRowText row) "nonfinite"
                (rowIsNonfinite row)) then
              failures := failures + 1
            if !(← reportCheck caseName (rowName ++ ".top1") (top1Text top) "error:nonfinite"
                (top1RejectedNonfinite top)) then
              failures := failures + 1
  let evaluation := evaluationFromRows (streamEvaluationSet sc.labels) rows
  match sc.finite, evaluation with
  | some e, .ok result =>
      for t in List.finRange (imageStream sc.labels).size do
        let label := sc.labels.getD t.val 0
        if !(← reportCheck caseName ("prediction" ++ toString t.val)
            (toString (result.prediction t).val) (toString e.prediction.val)
            (result.prediction t == e.prediction)) then
          failures := failures + 1
        if !(← reportCheck caseName ("target" ++ toString t.val)
            (toString (result.target t).val) (toString label.val)
            (result.target t == label)) then
          failures := failures + 1
      let rate := ModernTop1.errorFraction result
      if !(← reportCheck caseName "rate" (ratText rate) (ratText e.rate) (rate == e.rate)) then
        failures := failures + 1
  | some e, .error failure =>
      let _ ← reportCheck caseName "rate" (measurementFailureText failure) (ratText e.rate) false
      failures := failures + 1
  | none, outcome =>
      if !(← reportCheck caseName "measurement" (outcomeText (fun _ => "ok") outcome)
          "row:0:nonfinite" (failsAtFirstNonfinite outcome)) then
        failures := failures + 1
  let stop ← IO.monoMsNow
  finishCase caseName "completeRows+evaluationFromRows(testError_eq_rows)" failures
    (stop - start)

/-- The direct endpoint: one call of the actual `testError`, its returned value compared
exactly. -/
@[noinline] def runTestErrorCase (sc : Scenario) : IO Bool := do
  let caseName := "testError-" ++ sc.name
  printFixture caseName sc
  let mut failures : Nat := 0
  let lengths := emittedLengthsText sc.labels
  if !(← reportCheck caseName "batch_lengths" lengths "2,1" (lengths == "2,1")) then
    failures := failures + 1
  let start ← IO.monoMsNow
  let value := measuredTestError sc.labels sc.biasBits
  match sc.finite with
  | some e =>
      if !(← reportCheck caseName "testError" (outcomeText ratText value) (ratText e.rate)
          (rateIs e.rate value)) then
        failures := failures + 1
  | none =>
      if !(← reportCheck caseName "testError" (outcomeText ratText value) "row:0:nonfinite"
          (failsAtFirstNonfinite value)) then
        failures := failures + 1
  let stop ← IO.monoMsNow
  finishCase caseName "ModernClassifierMeasurement.testError" failures (stop - start)

/-! ### First-batch stage diagnostic

`stages-baseline` is a diagnostic case, not an endpoint of the measurement. It applies to the
first emitted batch of the `baseline` stream the operations that `completeRows` applies to that
batch, in the order of `ModernClassifierMeasurement.evaluateEmittedBatch`,
`ModernClassifierEvaluation.evaluateBatch` and `ModernClassifierEvaluation.evaluateBuilt`, through
the same definitions with the same arguments:

1. `checkpoint`: `suppliedCheckpoint` of the baseline head-bias words.
2. `stream_batching`: `imageStream` of the baseline labels, `ModernEvaluationBatchCoverage.indexed`
   and `TorchLean.Data.SampleStream.batches "eval" 2`. The first batch is the head of the emitted
   list, the batch that `evaluateEmittedFrom` handles with index `0`.
3. `collation_transport`: the nonempty check, `ModernEvaluationCollation.collateIndexed` at the
   batch's actual length, `ModernClassifierMeasurement.classifierImages` of `classifierInput`, and
   `ModernClassifierStateTransport.transport` of the one checkpoint to that length.
4. `graph_construction`: `ModernClassifierEvaluation.designatedBuild` at that length.
5. `inputs_index`: `ModernClassifierEvaluation.evaluationInputs`, the observer-array check, and
   `GraphM.mkIdx` of the builder's output reference against the built node shapes.
6. `compile_checked`: one `Runtime.Autograd.TypedGraph.compileChecked` call on the built graph,
   the inputs and the unit environment. That call validates every node and evaluates its forward
   value at software binary32: this stage is the checked numerical forward execution of the
   classifier on the batch, not a syntactic compilation.
7. `rows_top1`: `ModernClassifierEvaluation.decodedRow` of every row, paired with the retained
   positions as in `evaluateEmittedBatch`, and `ModernTop1.rowTop1` of each row.

Each returned object is computed once and passed on. The case calls neither `testError`,
`completeRows`, `evaluateBatch` nor a pure evaluation of the graph. It evaluates no second batch,
places no row and computes no rate. A failing stage prints the failure that `completeRows` would
return for batch `0` at that stage, rendered by `rowsFailureText`, and ends the case.

**Markers.** Every line of this case is flushed when it is printed. Before a stage the case prints
`STAGE … event=start`, then reads the clock. After the stage it prints an `event=returned` line
whose fields are computed from the value the stage returned, then reads the clock and prints
`event=done` with the elapsed milliseconds. Lean evaluates strictly and a tensor is its
materialized buffer, so the `returned` line cannot be printed before the returned value has been
computed, and the `done` line follows it. The fields read the spine of a pack, the length of a
buffer, list lengths, positions, an index and the size of the compiled context; no tensor entry is
read, except the ten decoded scores of each row in `rows_top1`. Input-independent constants may
be evaluated before the start marker of the stage that first uses them.

**Not established.** Completion or cost of the second batch, of placement and of the rate; any
measurement value; cost for other inputs. A `start` line without its `done` line shows which stage
was running when the process stopped, not why. Elapsed times are observations of one run, not a
statement about complexity or about equivalence with `testError`.
-/

/-- The name of the diagnostic case. -/
def stagesCaseName : String :=
  "stages-" ++ baselineScenario.name

/-- Print one line, then flush standard output, so that the line is kept if the process is
killed later. -/
def emitFlushed (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

/-- `reportCheck`, then flush standard output. -/
def reportCheckFlushed (caseName checkName observed expected : String) (passed : Bool) :
    IO Bool := do
  let checked ← reportCheck caseName checkName observed expected passed
  (← IO.getStdout).flush
  pure checked

/-- The number of tensors in a pack, read from the spine of the pack. No tensor entry is read. -/
def packLength {α : Type} [TorchLean.Storage α] : {ss : List Spec.Shape} →
    TorchLean.TensorPack α ss → Nat
  | [], .nil => 0
  | _ :: shapes, .cons _ rest => packLength (ss := shapes) rest + 1

/-- The length of the native buffer of a tensor. No entry is read. -/
def bufferLength {α : Type} [storage : TorchLean.Storage α] {s : Spec.Shape}
    (tensor : TorchLean.Tensor α s) : Nat :=
  storage.size (TorchLean.Tensor.Internal.Rep.buffer tensor)

/-- The leading fields of a stage marker. -/
def stageFields (caseName : String) (ordinal : Nat) (stage event : String) : String :=
  "STAGE case=" ++ caseName ++ " index=" ++ toString ordinal ++ " stage=" ++ stage ++
    " event=" ++ event

/-- Print and flush the start marker of a stage, then read the clock. The result is the start
time of the stage. -/
def stageStart (caseName : String) (ordinal : Nat) (stage operation : String)
    (caseStart : Nat) : IO Nat := do
  let now ← IO.monoMsNow
  emitFlushed (stageFields caseName ordinal stage "start" ++ " operation=" ++ operation ++
    " case_elapsed_ms=" ++ toString (now - caseStart))
  let start ← IO.monoMsNow
  pure start

/-- Print and flush fields computed from the value that a stage returned. The line cannot be
printed before those fields, and hence that value, have been computed. -/
def stageReturned (caseName : String) (ordinal : Nat) (stage fields : String) : IO Unit :=
  emitFlushed (stageFields caseName ordinal stage "returned" ++ fields)

/-- Read the clock, then print and flush the completion marker of the stage that started at
`start`. It is called after `stageReturned`. -/
def stageDone (caseName : String) (ordinal : Nat) (stage : String) (caseStart start : Nat) :
    IO Unit := do
  let stop ← IO.monoMsNow
  emitFlushed (stageFields caseName ordinal stage "done" ++ " elapsed_ms=" ++
    toString (stop - start) ++ " case_elapsed_ms=" ++ toString (stop - caseStart))

/-- Read the clock, then print and flush the failure marker of the stage that started at
`start`, with the rendered failure. -/
def stageFailed (caseName : String) (ordinal : Nat) (stage : String) (caseStart start : Nat)
    (failure : String) : IO Unit := do
  let stop ← IO.monoMsNow
  emitFlushed (stageFields caseName ordinal stage "failed" ++ " elapsed_ms=" ++
    toString (stop - start) ++ " case_elapsed_ms=" ++ toString (stop - caseStart) ++
    " failure=" ++ token failure)

/-- Print and flush the case line of the diagnostic. -/
def finishStages (caseName : String) (failures caseStart : Nat) : IO Bool := do
  let stop ← IO.monoMsNow
  let passed ← finishCase caseName "first-batch-stage-diagnostic" failures (stop - caseStart)
  (← IO.getStdout).flush
  pure passed

/-- Stages 5 to 7, in the order of `ModernClassifierEvaluation.evaluateBuilt` applied to
`evaluationInputs`: the graph inputs, the observer-array check, `GraphM.mkIdx` of the output
reference and one `compileChecked` call; then `decodedRow` of every row, paired with the retained
positions as in `ModernClassifierMeasurement.evaluateEmittedBatch`, and `ModernTop1.rowTop1` of
each row, checked against the scenario's expected rows. -/
def stagesFromGraph {n : Nat} (sc : Scenario) (caseName : String) (caseStart failures : Nat)
    (B : Nat) (positive : 0 < B) (retained : Array (Fin n))
    (state : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes B positive ModernClassifierFixture.fixtureConfig))
    (images : TorchLean.Tensor Binary32
      (ModernShakeConvolution.inputShape B 3 ModernShakeClassifier.size32))
    (output : Runtime.Autograd.TypedGraph.GraphM.Var [B, 10])
    (graph : Runtime.Autograd.TypedGraph.GraphM.StateWith Binary32 Unit
      (ModernShakeClassifier.classifierInputs B positive ModernClassifierFixture.fixtureConfig)) :
    IO Bool := do
  let mut failures := failures
  let inputsStart ← stageStart caseName 5 "inputs_index"
    "ModernClassifierEvaluation.evaluationInputs,bufferUpdates.size,GraphM.mkIdx" caseStart
  let inputs := ModernClassifierEvaluation.evaluationInputs B positive
    ModernClassifierFixture.fixtureConfig state images
  if graph.bufferUpdates.size = 0 then
    match Runtime.Autograd.TypedGraph.GraphM.mkIdx
        (Γ := ModernShakeClassifier.classifierInputs B positive
          ModernClassifierFixture.fixtureConfig)
        graph.nodeShapes output with
    | .error message =>
        stageFailed caseName 5 "inputs_index" caseStart inputsStart
          (rowsFailureText (.evaluation 0 (.outputIndex message)))
        finishStages caseName (failures + 1) caseStart
    | .ok index =>
        stageReturned caseName 5 "inputs_index"
          (" input_tensors=" ++ toString (packLength inputs) ++ " observers=0" ++
            " output_index=" ++ toString index.i.val)
        stageDone caseName 5 "inputs_index" caseStart inputsStart
        let compileStart ← stageStart caseName 6 "compile_checked"
          "Runtime.Autograd.TypedGraph.compileChecked(checked-numerical-forward-execution)"
          caseStart
        match Runtime.Autograd.TypedGraph.compileChecked graph.data inputs () with
        | .error message =>
            stageFailed caseName 6 "compile_checked" caseStart compileStart
              (rowsFailureText (.evaluation 0 (.execution message)))
            finishStages caseName (failures + 1) caseStart
        | .ok compiled =>
            stageReturned caseName 6 "compile_checked"
              (" context_entries=" ++ toString compiled.context.values.size)
            stageDone caseName 6 "compile_checked" caseStart compileStart
            let rowsStart ← stageStart caseName 7 "rows_top1"
              "ModernClassifierEvaluation.decodedRow,List.ofFn,ModernTop1.rowTop1" caseStart
            let batchRows := ModernClassifierEvaluation.decodedRow index compiled
            let entries := retained.toList.zip (List.ofFn batchRows)
            let decisions := entries.map fun entry =>
              (entry.1, entry.2, ModernTop1.rowTop1 entry.2)
            stageReturned caseName 7 "rows_top1"
              (" rows=" ++ toString decisions.length ++
                " positions=" ++ natsText (decisions.map fun decision => decision.1.val) ++
                " top1=" ++ token (",".intercalate
                  (decisions.map fun decision => top1Text decision.2.2)))
            stageDone caseName 7 "rows_top1" caseStart rowsStart
            for decision in decisions do
              let rowName := "row" ++ toString decision.1.val
              let row := decision.2.1
              let top := decision.2.2
              match sc.finite with
              | some e =>
                  if !(← reportCheckFlushed caseName (rowName ++ ".scores") (scoreRowText row)
                      (ratsText e.scores) (rowHasScores e.scores row)) then
                    failures := failures + 1
                  if !(← reportCheckFlushed caseName (rowName ++ ".top1") (top1Text top)
                      (toString e.prediction.val) (top1Is e.prediction top)) then
                    failures := failures + 1
              | none =>
                  if !(← reportCheckFlushed caseName (rowName ++ ".scores") (scoreRowText row)
                      "nonfinite" (rowIsNonfinite row)) then
                    failures := failures + 1
                  if !(← reportCheckFlushed caseName (rowName ++ ".top1") (top1Text top)
                      "error:nonfinite" (top1RejectedNonfinite top)) then
                    failures := failures + 1
            finishStages caseName failures caseStart
  else
    stageFailed caseName 5 "inputs_index" caseStart inputsStart
      (rowsFailureText (.evaluation 0 (.observers graph.bufferUpdates.size)))
    finishStages caseName (failures + 1) caseStart

/-- Stages 3 and 4 for one emitted batch, in the order of
`ModernClassifierMeasurement.evaluateEmittedBatch` and `ModernClassifierEvaluation.evaluateBatch`:
the nonempty check, `collateIndexed` at the batch's actual length, `classifierImages` of
`classifierInput`, `transport` of the one checkpoint to that length, then `designatedBuild` at
that length. Stages 5 to 7 follow in `stagesFromGraph`. -/
def stagesFromBatch {n : Nat} (sc : Scenario) (caseName : String) (caseStart failures : Nat)
    (checkpoint : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes 1 ModernClassifierFixture.batchOne
        ModernClassifierFixture.fixtureConfig))
    (batch : Array (Fin n × ModernClassifierMeasurement.ImageSample [10]))
    (positions : List Nat) : IO Bool := do
  let mut failures := failures
  let collationStart ← stageStart caseName 3 "collation_transport"
    ("ModernEvaluationCollation.collateIndexed,classifierInput,classifierImages," ++
      "ModernClassifierStateTransport.transport") caseStart
  if positive : 0 < batch.size then
    match ModernEvaluationCollation.collateIndexed batch.size batch with
    | .error message =>
        stageFailed caseName 3 "collation_transport" caseStart collationStart
          (rowsFailureText (.collation 0 message))
        finishStages caseName (failures + 1) caseStart
    | .ok collation =>
        let images := ModernClassifierMeasurement.classifierImages
          (ModernEvaluationCollation.classifierInput collation.2)
        let state := ModernClassifierStateTransport.transport batch.size positive checkpoint
        let retained := collation.1.toList.map fun position => position.val
        stageReturned caseName 3 "collation_transport"
          (" positions=" ++ natsText retained ++
            " image_buffer_length=" ++ toString (bufferLength images) ++
            " state_tensors=" ++ toString (packLength state))
        stageDone caseName 3 "collation_transport" caseStart collationStart
        if !(← reportCheckFlushed caseName "collated_positions" (natsText retained)
            (natsText positions) (retained == positions)) then
          failures := failures + 1
        let buildStart ← stageStart caseName 4 "graph_construction"
          "ModernClassifierEvaluation.designatedBuild" caseStart
        match ModernClassifierEvaluation.designatedBuild batch.size positive
            ModernClassifierFixture.fixtureConfig with
        | .error message =>
            stageFailed caseName 4 "graph_construction" caseStart buildStart
              (rowsFailureText (.evaluation 0 (.builder message)))
            finishStages caseName (failures + 1) caseStart
        | .ok (output, graph) =>
            stageReturned caseName 4 "graph_construction"
              (" nodes=" ++ toString graph.nodeShapes.length ++
                " observers=" ++ toString graph.bufferUpdates.size ++
                " output_id=" ++ toString output.id)
            stageDone caseName 4 "graph_construction" caseStart buildStart
            stagesFromGraph sc caseName caseStart failures batch.size positive collation.1
              state images output graph
  else
    stageFailed caseName 3 "collation_transport" caseStart collationStart
      (rowsFailureText (.emptyBatch 0))
    finishStages caseName (failures + 1) caseStart

/-- The first-batch stage diagnostic of a scenario: stages 1 and 2, the first-batch checks,
then `stagesFromBatch` on the first emitted batch. -/
@[noinline] def runStagesCase (sc : Scenario) : IO Bool := do
  let caseName := "stages-" ++ sc.name
  emitFlushed ("DIAGNOSTIC case=" ++ caseName ++ " kind=first-batch-stage-diagnostic" ++
    " evaluated=first-emitted-batch-only testError=not-called second_batch=not-evaluated" ++
    " placement=not-performed rate=not-computed paper_replication=no")
  printFixture caseName sc
  (← IO.getStdout).flush
  let caseStart ← IO.monoMsNow
  let mut failures : Nat := 0
  let checkpointStart ← stageStart caseName 1 "checkpoint" "suppliedCheckpoint" caseStart
  let checkpoint := suppliedCheckpoint sc.biasBits
  stageReturned caseName 1 "checkpoint" (" tensors=" ++ toString (packLength checkpoint))
  stageDone caseName 1 "checkpoint" caseStart checkpointStart
  let batchingStart ← stageStart caseName 2 "stream_batching"
    "imageStream,ModernEvaluationBatchCoverage.indexed,TorchLean.Data.SampleStream.batches"
    caseStart
  let stream := imageStream sc.labels
  match TorchLean.Data.SampleStream.batches "eval" 2
      (ModernEvaluationBatchCoverage.indexed stream) with
  | .error message =>
      stageFailed caseName 2 "stream_batching" caseStart batchingStart
        (rowsFailureText (.batching message))
      finishStages caseName (failures + 1) caseStart
  | .ok batches =>
      let emitted := batches.toList
      let lengths := emitted.map fun emittedBatch => emittedBatch.size
      match emitted with
      | [] =>
          stageFailed caseName 2 "stream_batching" caseStart batchingStart "no-emitted-batch"
          finishStages caseName (failures + 1) caseStart
      | batch :: _ =>
          let positions := batch.toList.map fun entry => entry.1.val
          stageReturned caseName 2 "stream_batching"
            (" batches=" ++ toString lengths.length ++ " lengths=" ++ natsText lengths ++
              " first_batch_size=" ++ toString batch.size ++
              " first_batch_positions=" ++ natsText positions)
          stageDone caseName 2 "stream_batching" caseStart batchingStart
          if !(← reportCheckFlushed caseName "batch_lengths" (natsText lengths) "2,1"
              (lengths == [2, 1])) then
            failures := failures + 1
          if !(← reportCheckFlushed caseName "first_batch_size" (toString batch.size) "2"
              (batch.size == 2)) then
            failures := failures + 1
          if !(← reportCheckFlushed caseName "first_batch_positions" (natsText positions) "0,1"
              (positions == [0, 1])) then
            failures := failures + 1
          stagesFromBatch sc caseName caseStart failures checkpoint batch positions

/-! ### Selection -/

/-- Every case name, in order. -/
def caseNames : List String :=
  ["fixture"] ++ scenarios.map (fun sc => "rows-" ++ sc.name) ++
    scenarios.map (fun sc => "testError-" ++ sc.name) ++ [stagesCaseName]

/-- The case named on the command line, if any. -/
def selectCase (name : String) : Option (IO Bool) :=
  if name == "fixture" then
    some runFixtureCase
  else if name == stagesCaseName then
    some (runStagesCase baselineScenario)
  else
    match scenarios.find? (fun sc => ("rows-" ++ sc.name) == name) with
    | some sc => some (runRowsCase sc)
    | none =>
        (scenarios.find? (fun sc => ("testError-" ++ sc.name) == name)).map
          runTestErrorCase

/-- Usage, listing every case. -/
def usageLine : String :=
  "USAGE cases=" ++ ",".intercalate caseNames

/-- Validate every argument, then run the selected cases in order. -/
def run (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.println usageLine
    return 2
  let selected := args.map fun name => (name, selectCase name)
  match selected.find? (fun entry => entry.2.isNone) with
  | some (name, _) =>
      IO.println ("ERROR unknown_case=" ++ token name)
      IO.println usageLine
      return 2
  | none => pure ()
  let mut executed := 0
  let mut failed := 0
  for (_, choice) in selected do
    match choice with
    | some action =>
        let passed ← action
        executed := executed + 1
        if !passed then
          failed := failed + 1
    | none => pure ()
  IO.println ("SUMMARY executed=" ++ toString executed ++ " failed=" ++ toString failed ++
    " status=" ++ (if failed == 0 then "pass" else "fail"))
  return (if failed == 0 then 0 else 1)

end ModernClassifierMeasurementExecutable

/-- Executable entry point. It only delegates to `ModernClassifierMeasurementExecutable.run`. -/
def main (args : List String) : IO UInt32 :=
  ModernClassifierMeasurementExecutable.run args
