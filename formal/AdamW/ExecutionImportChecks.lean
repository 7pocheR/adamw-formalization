import AdamW.ExecutionImport
import AdamW.ExecutionChecks
import AdamW.ExecutionCoordinatesChecks

/-!
# Synthetic checks of the import of version-2 captures

A synthetic version-2 record set that agrees with the synthetic context of the
interface checks: the declaration has two training examples in one batch of
two, four test examples of class `0` (one-based `1`) whose identifiers are
`EmpiricalV2.evaluationId`, six classes and one evaluation crop; the designated
input is the synthetic input with that evaluation set, the network semantics
is `toyNetwork`, the options are those of the synthetic `ADAMW` grid. Two runs
(rate indices `0` and `1`) of one Observed document, each one segment with one
capture per configured epoch, record the epoch words at `pass_call`, the loss
words at `criterion_return` and the rank tensors at `score_topk_indices` that
the synthetic execution computes; pass identifiers are distinct and update
ordinals continue across the epochs.

The checks import the runs, show that the imported observations are the
outputs of the synthetic executions and therefore satisfy the production
premise, assemble the grid by key with its provenance, and show that changed
values, mixed documents, mixed segments, failed and partial captures,
designations that disagree with the declaration, empty, foreign and truncated
runs give no observation or another one. These are synthetic records, not
decoded documents or measured data.
-/

namespace AdamW.Execution.ImportSynthetic

open ExperimentComparisons ExperimentDesign MatchedLoss EmpiricalTensor
open AdamW.Execution.Synthetic (adamwBase training trainingLabels toyNetwork syntheticBatches)

/-! ## Declaration, input and designation -/

def artifact : EmpiricalV2.Ref :=
  ⟨"artifact", 0, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"⟩

/-- The version-2 declaration of the synthetic experiment. -/
def expected : EmpiricalV2.Expected where
  document := artifact
  purpose := .synthetic
  experiment := "experiment"
  evaluation := "evaluation"
  dataset := artifact
  preprocessing := artifact
  evaluationSize := 4
  classes := 6
  targets := [1, 1, 1, 1]
  trainingDataset := artifact
  trainingPreprocessing := artifact
  trainingSize := 2
  trainingBatchSize := 2
  conditionTrainingExamples := 2
  conditionBatchSize := 2
  evaluationCrops := 1

/-- The declared evaluation set: the identifiers `EmpiricalV2.evaluationId` and
class `0` for every example. -/
def evaluationSet : EvaluationSet 4 6 where
  nonempty := by decide
  exampleId i := EmpiricalV2.evaluationId expected i
  uniqueIds := by decide +kernel
  target _ := 0

/-- The synthetic input with the declared evaluation set. -/
def importInput : Input 2 4 6 :=
  ⟨training trainingLabels, evaluationSet, "synthetic image bytes", ⟨"none", 0, false, 1⟩⟩

/-- The synthetic context of the interface checks with the declared evaluation
set. -/
abbrev importContext : Context ℤ ℤ Unit 1 2 4 6 :=
  Synthetic.context 16 releasedProgram importInput toyNetwork

/-- Tokens and loaded binary64 values of the synthetic nominal grid. -/
def coordinateLoading : GridLoading Synthetic.grid where
  rate i := {
    token := ⟨if i = 0 then "0.1" else "0.2"⟩
    word := if i = 0 then 0x3FB999999999999A else 0x3FC999999999999A
    value := if i = 0 then 3602879701896397 / 36028797018963968
      else 3602879701896397 / 18014398509481984
    corresponds := by fin_cases i <;> decide +kernel
    finite := by fin_cases i <;> decide +kernel }
  decay _ := ⟨⟨"0.1"⟩, Coordinates.tenthWord,
    3602879701896397 / 36028797018963968,
    Coordinates.tenth_corresponds, Coordinates.tenthWord_value⟩

/-- The designation: the context above, the synthetic `ADAMW` options and grid,
and seed value `0` for the seed identifier. -/
def designation : ImportDesignation ℤ ℤ Unit 1 expected 2 1 where
  context := importContext
  base := adamwBase
  grid := Synthetic.grid
  loading := coordinateLoading
  seedOf s := if s = "seed" then some 0 else none

/-- The designation agrees with the declaration. -/
theorem designation_agrees : designation.Agrees := by decide +kernel

/-! ## Records -/

def missing {α : Type} : EmpiricalV2.Observation α := .unobserved .notRequested

/-- A contiguous `int32` vector with little-endian words. -/
def vector (values : List ℕ) : Tensor where
  descriptor := ⟨.int32, [values.length], [1], 1, values.length⟩
  storage := values.flatMap (encodeLittleEndian 4)

/-- A contiguous `int64` rank matrix with five one-based classes per row. -/
def rankMatrix (rows : List (List ℕ)) : Tensor where
  descriptor := ⟨.int64, [rows.length, 5], [5, 1], 1, rows.length * 5⟩
  storage := rows.flatten.flatMap (encodeLittleEndian 8)

def one : EmpiricalV2.Scalar := BinaryFloat.ofNat BinaryFloat.binary64 0x3ff0000000000000 (by decide)
def two : EmpiricalV2.Scalar := BinaryFloat.ofNat BinaryFloat.binary64 0x4000000000000000 (by decide)
def half : EmpiricalV2.Scalar := BinaryFloat.ofNat BinaryFloat.binary64 0x3fe0000000000000 (by decide)
/-- The word of `1/8`. -/
def eighth : EmpiricalV2.Scalar := BinaryFloat.ofNat BinaryFloat.binary64 0x3fc0000000000000 (by decide)
/-- The word of `3381921/33554432`. -/
def lossA : EmpiricalV2.Scalar := BinaryFloat.ofNat BinaryFloat.binary64 0x3fb9cd5080000000 (by decide)
/-- The word of `2024929/33554432`. -/
def lossB : EmpiricalV2.Scalar := BinaryFloat.ofNat BinaryFloat.binary64 0x3faee5e100000000 (by decide)

theorem eighth_value : BinaryFloat.toRat eighth = some (1 / 8) := by decide +kernel

theorem lossA_value : BinaryFloat.toRat lossA = some (3381921 / 33554432) := by decide +kernel

theorem lossB_value : BinaryFloat.toRat lossB = some (2024929 / 33554432) := by decide +kernel

/-- The one-based rank row of test example `i` when the first `top1` examples
rank class `1` (zero-based) first. -/
def rankRow (top1 i : ℕ) : List ℕ := if i < top1 then [2, 1, 3, 4, 5] else [1, 2, 3, 4, 5]

def testBatch (top1 j : ℕ) (ranks : Option Tensor) : EmpiricalV2.Batch where
  enqueue := j
  indices := .observed .loader_indices (vector [2 * j + 1, 2 * j + 2])
  targets := .observed .loader_targets (vector [1, 1])
  ranks := match ranks with
    | some t => .observed .score_topk_indices t
    | none => .observed .score_topk_indices (rankMatrix [rankRow top1 (2 * j), rankRow top1 (2 * j + 1)])
  rankInput := missing
  cropOutput := missing
  loss := missing
  update := .notApplicable .testHasNoUpdate
  nativeScore := missing
  optimizer := .notApplicable .testHasNoUpdate

def testPass (id : String) (epoch : EmpiricalV2.Observation EmpiricalV2.Scalar)
    (batches : List EmpiricalV2.Batch) : EmpiricalV2.Pass where
  id := id
  kind := .test
  size := 4
  batchSize := 2
  crops := 1
  epoch := epoch
  updateStart := .notApplicable .testHasNoUpdate
  drawnPermutation := .observed .loader_drawn_permutation (vector [4, 1, 3, 2])
  effectivePermutation := .observed .loader_effective_permutation (vector [1, 2, 3, 4])
  batches := batches
  consumption := [0, 1]
  ended := true
  nativeLoss := .notApplicable .testHasNoLossAggregate
  nativeTop1 := missing
  nativeTop5 := missing

def trainBatch (update : ℕ) (loss : EmpiricalV2.Observation EmpiricalV2.Scalar) : EmpiricalV2.Batch where
  enqueue := 0
  indices := .observed .loader_indices (vector [1, 2])
  targets := .observed .loader_targets (vector [1, 2])
  ranks := missing
  rankInput := missing
  cropOutput := missing
  loss := loss
  update := .observed .wrapper_update update
  nativeScore := missing
  optimizer := missing

def trainPass (id : String) (epoch : EmpiricalV2.Observation EmpiricalV2.Scalar) (start : ℕ)
    (batches : List EmpiricalV2.Batch) : EmpiricalV2.Pass where
  id := id
  kind := .train
  size := 2
  batchSize := 2
  crops := 1
  epoch := epoch
  updateStart := .observed .wrapper_update start
  drawnPermutation := .observed .loader_drawn_permutation (vector [2, 1])
  effectivePermutation := .observed .loader_effective_permutation (vector [1, 2])
  batches := batches
  consumption := [0]
  ended := true
  nativeLoss := missing
  nativeTop1 := missing
  nativeTop5 := missing

/-- The payload of the capture of epoch `epoch` of run `name` with the given
epoch and loss records: the update count `start` before the epoch's one call,
and the number of test examples ranked with class `1` first. -/
def payloadOf (name : String) (epoch : ℕ) (word : EmpiricalV2.Observation EmpiricalV2.Scalar)
    (start : ℕ) (loss : EmpiricalV2.Observation EmpiricalV2.Scalar) (top1 : ℕ) : EmpiricalV2.Payload :=
  ⟨testPass (name ++ "-test-" ++ toString epoch) word
      [testBatch top1 0 none, testBatch top1 1 none],
    .observed .pass_return (trainPass (name ++ "-train-" ++ toString epoch) word start
      [trainBatch start loss]),
    missing, missing⟩

/-- The payload with the epoch word observed at `pass_call` and the loss word
observed at `criterion_return`. -/
def payload (name : String) (epoch : ℕ) (word : EmpiricalV2.Scalar) (start : ℕ)
    (loss : EmpiricalV2.Scalar) (top1 : ℕ) : EmpiricalV2.Payload :=
  payloadOf name epoch (.observed .pass_call word) start (.observed .criterion_return loss) top1

def capture (p : EmpiricalV2.Payload) : EmpiricalV2.Capture :=
  ⟨some 0, true, true, false, some p, missing⟩

def entry (document : String) (rate checkpoint : ℕ) (captures : List EmpiricalV2.Capture) :
    EmpiricalV2.Entry :=
  ⟨document, artifact, .synthetic, ⟨"experiment", "seed", rate, 0, checkpoint⟩, ["context"], captures⟩

/-- A run at rate index `rate` of the Observed document `observed`, segment `0`. -/
def run (rate : ℕ) (captures : List (ℕ × EmpiricalV2.Entry)) : RunCaptures where
  document := "observed"
  segments := ["context"]
  segment := 0
  experiment := "experiment"
  seed := "seed"
  rate := rate
  decay := 0
  captures := captures

def run₀ : RunCaptures := run 0
  [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)]),
   (0, entry "observed" 0 1 [capture (payload "r0" 2 two 1 lossA 3)])]

def run₁ : RunCaptures := run 1
  [(0, entry "observed" 1 0 [capture (payload "r1" 1 one 0 eighth 1)]),
   (0, entry "observed" 1 1 [capture (payload "r1" 2 two 1 lossB 2)])]

/-- The imported observation of a run, at the literal sizes of the synthetic
context. -/
def imported (r : RunCaptures) : Option (Observation 4 6) := importRun expected r

/-- The pass identifiers of the records are distinct. -/
theorem pass_identifiers_distinct :
    ([run₀, run₁].flatMap fun r => r.captures.flatMap fun p =>
        (p.2.captures.filterMap EmpiricalV2.Capture.payload).flatMap fun q =>
          q.test.id :: ((q.train.atSite .pass_return).map EmpiricalV2.Pass.id).toList).Nodup := by
  decide +kernel

/-- The training passes of the run at rate index `0` record `updateStart` and the
update of their one call: `0` and `0` at epoch one, `1` and `1` at epoch two. -/
theorem update_ordinals :
    (run₀.captures.map fun p =>
        (p.2.captures.filterMap EmpiricalV2.Capture.payload).flatMap fun q =>
          (q.train.atSite .pass_return).toList.flatMap fun t =>
            t.updateStart :: t.batches.map EmpiricalV2.Batch.update) =
      [[.observed .wrapper_update 0, .observed .wrapper_update 0],
       [.observed .wrapper_update 1, .observed .wrapper_update 1]] := by
  decide +kernel

/-! ## Import, production premise and assembly -/

/-- The observation of the synthetic execution under the options of cell
`(a, 0)`, or the empty observation. -/
def executed (a : Fin 2) : Observation 4 6 :=
  (importContext.outputOf syntheticBatches (coordinateLoading.options adamwBase (a, 0))).getD ⟨[]⟩

theorem executed_runs (a : Fin 2) :
    importContext.outputOf syntheticBatches (coordinateLoading.options adamwBase (a, 0)) =
      some (executed a) := by
  revert a
  decide +kernel

/-- The imported observation of the run at rate index `0` is the output of the
synthetic execution under the options of cell `(0, 0)`. -/
theorem run₀_output : imported run₀ = some (executed 0) := by decide +kernel

theorem run₁_output : imported run₁ = some (executed 1) := by decide +kernel

/-- The imported synthetic observation satisfies the production premise under
the synthetic semantics. -/
theorem run₀_produced :
    importContext.ProducedBy (coordinateLoading.options adamwBase (0, 0)) (executed 0) :=
  (Synthetic.produced_iff 16 releasedProgram importInput toyNetwork _ _).mpr (executed_runs 0)

theorem run₁_produced :
    importContext.ProducedBy (coordinateLoading.options adamwBase (1, 0)) (executed 1) :=
  (Synthetic.produced_iff 16 releasedProgram importInput toyNetwork _ _).mpr (executed_runs 1)

/-- The imported runs of the document `observed`. -/
def importedGrid : Option (List (ImportedRun 4 6)) :=
  importGrid expected designation "observed" [run₁, run₀]

theorem importedGrid_some : importedGrid.isSome = true := by decide +kernel

/-- A run is keyed by its loaded option value, not the decimal coordinate. -/
theorem imported_loaded_rate :
    (importKeyed expected designation run₀).map (fun x => x.keyed.key.options.learningRate) =
      some (3602879701896397 / 36028797018963968) := by
  decide +kernel

theorem loaded_rate_not_nominal :
    (designation.options (0, 0) 0).learningRate ≠ Synthetic.grid.learningRate 0 := by
  decide +kernel

/-- Every imported run carries the designated key of its options. -/
theorem grid_keys :
    ∀ x ∈ importedGrid.getD [], x.keyed.key = importContext.key x.keyed.key.options := by
  decide +kernel

/-- The observation of every imported run is the output of the synthetic
execution under the options of its key. -/
theorem grid_outputs :
    ∀ x ∈ importedGrid.getD [],
      importContext.outputOf syntheticBatches x.keyed.key.options = some x.keyed.observation := by
  decide +kernel

/-- Every imported run records the document, the Expected reference, the
segment and the capture positions. -/
theorem grid_provenance :
    (importedGrid.getD []).map (fun x => (x.keyed.label, x.document, x.expected, x.segment, x.positions)) =
      [("experiment seed", "observed", artifact, 0, [0, 0]),
       ("experiment seed", "observed", artifact, 0, [0, 0])] := by
  decide +kernel

/-- Every imported run satisfies the production premise under the options of
its key. -/
theorem grid_produced :
    ∀ x ∈ (importedGrid.getD []).map ImportedRun.keyed,
      x.key = importContext.key x.key.options ∧ importContext.ProducedBy x.key.options x.observation := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact ⟨grid_keys y hy,
    (Synthetic.produced_iff 16 releasedProgram importInput toyNetwork _ _).mpr (grid_outputs y hy)⟩

/-- Assembly by key over the two cells succeeds, in an order other than the
supply order. -/
theorem assembled_some :
    (assemble (fun a : Fin 2 => importContext.key (coordinateLoading.options adamwBase (a, 0)))
      ((importedGrid.getD []).map ImportedRun.keyed)).isSome = true := by
  decide +kernel

/-- End to end: the observation that assembly gives to every cell is produced by
the synthetic execution under that cell's options. -/
theorem assembled_produced {f : Fin 2 → Observation 4 6}
    (h : assemble (fun a : Fin 2 => importContext.key (coordinateLoading.options adamwBase (a, 0)))
      ((importedGrid.getD []).map ImportedRun.keyed) = some f) (a : Fin 2) :
    importContext.ProducedBy (coordinateLoading.options adamwBase (a, 0)) (f a) :=
  assemble_produced importContext (fun a => coordinateLoading.options adamwBase (a, 0))
    grid_produced h a

/-! ## Changed values -/

/-- Another loss word at epoch two changes the imported observation, which is
then not the output of the synthetic execution. -/
theorem changed_loss_word :
    imported
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)]),
          (0, entry "observed" 0 1 [capture (payload "r0" 2 two 1 lossB 3)])]) ≠
      some (executed 0) := by
  decide +kernel

theorem changed_loss_word_imported :
    (importRun expected
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)]),
          (0, entry "observed" 0 1 [capture (payload "r0" 2 two 1 lossB 3)])])).isSome = true := by
  decide +kernel

/-- Another rank row changes the imported observation. -/
theorem changed_rank_row :
    imported
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 2)]),
          (0, entry "observed" 0 1 [capture (payload "r0" 2 two 1 lossA 3)])]) ≠
      some (executed 0) := by
  decide +kernel

theorem changed_rank_row_imported :
    (importRun expected
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 2)]),
          (0, entry "observed" 0 1 [capture (payload "r0" 2 two 1 lossA 3)])])).isSome = true := by
  decide +kernel

/-! ## Rejections -/

/-- Entries of two Observed documents, and an entry whose selected capture lies
in another segment, form no run; within one document a run whose checkpoints
come from two segments is rejected whichever segment it names. -/
theorem mixed_rejected :
    importRun expected
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)]),
          (0, entry "other" 0 1 [capture (payload "r0" 2 two 1 lossA 3)])]) = none ∧
      importRun expected
        { run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)]),
            (0, entry "other" 0 1 [capture (payload "r0" 2 two 1 lossA 3)])] with
          document := "other" } = none ∧
      importRun expected
        { run 0 [(0, { entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)] with
              segmentContexts := ["context", "restart"] }),
            (0, { entry "observed" 0 1 [{ capture (payload "r0" 2 two 1 lossA 3) with segment := some 1 }] with
              segmentContexts := ["context", "restart"] })] with
          segments := ["context", "restart"] } = none ∧
      importRun expected
        { run 0 [(0, { entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)] with
              segmentContexts := ["context", "restart"] }),
            (0, { entry "observed" 0 1 [{ capture (payload "r0" 2 two 1 lossA 3) with segment := some 1 }] with
              segmentContexts := ["context", "restart"] })] with
          segments := ["context", "restart"], segment := 1 } = none := by
  decide +kernel

/-- A failed capture (evaluation error, not returned) and a partial capture
(started, not returned) give no observation, although their payloads carry the
same records. -/
theorem status_rejected :
    importRun expected
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)]),
          (0, entry "observed" 0 1 [{ capture (payload "r0" 2 two 1 lossA 3) with
            returned := false, evaluationError := true }])]) = none ∧
      importRun expected
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)]),
          (0, entry "observed" 0 1 [{ capture (payload "r0" 2 two 1 lossA 3) with
            returned := false }])]) = none := by
  decide +kernel

/-- The general statements apply: the failed capture at checkpoint `1` rejects
the run. -/
theorem failed_by_statements :
    importRun expected
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)]),
          (0, entry "observed" 0 1 [{ capture (payload "r0" 2 two 1 lossA 3) with
            returned := false, evaluationError := true }])]) = none :=
  importRun_none_of_rejected (j := 1) (by decide) (importCheckpoint_none_of_failed rfl rfl)

/-- A designation with the evaluation set of the interface checks (identifiers
`a` to `d`), or with batch size one, disagrees with the declaration and imports
nothing. -/
theorem disagreement_rejected :
    (importKeyed expected
      { designation with context := Synthetic.context 16 releasedProgram (Synthetic.input trainingLabels) toyNetwork }
      run₀).isNone = true ∧
    (importKeyed expected { designation with base := { adamwBase with batchSize := 1 } } run₀).isNone = true := by
  decide +kernel

/-- An empty run, a run of another experiment, and a run with one checkpoint
where two epochs are configured give no imported run; an unknown seed
identifier and a rate index outside the grid give none either. -/
theorem run_rejected :
    importRun expected (run 0 []) = none ∧
      importRun expected { run₀ with experiment := "other" } = none ∧
      (importRun expected (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)])])).isSome =
        true ∧
      (importKeyed expected designation
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)])])).isNone = true ∧
      (importKeyed expected designation { run₀ with seed := "other" }).isNone = true ∧
      (importKeyed expected designation { run₀ with rate := 2 }).isNone = true := by
  decide +kernel

/-- Missing records: a missing loss word, a missing rank tensor, a fractional
epoch word, differing epochs, and a capture position without capture give no
observation. -/
theorem records_rejected :
    importRun expected
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)]),
          (0, entry "observed" 0 1 [capture ⟨testPass "r0-test-2" (.observed .pass_call two)
              [testBatch 3 0 none, testBatch 3 1 none],
            .observed .pass_return (trainPass "r0-train-2" (.observed .pass_call two) 1
              [trainBatch 1 (.unobserved .captureInterrupted)]), missing, missing⟩])]) = none ∧
      importRun expected
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)]),
          (0, entry "observed" 0 1 [capture ⟨testPass "r0-test-2" (.observed .pass_call two)
              [testBatch 3 0 none, { testBatch 3 1 none with ranks := .unobserved .captureError }],
            .observed .pass_return (trainPass "r0-train-2" (.observed .pass_call two) 1
              [trainBatch 1 (.observed .criterion_return lossA)]), missing, missing⟩])]) = none ∧
      importRun expected
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)]),
          (0, entry "observed" 0 1 [capture (payload "r0" 2 half 1 lossA 3)])]) = none ∧
      importRun expected
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)]),
          (0, entry "observed" 0 1 [capture ⟨testPass "r0-test-2" (.observed .pass_call one)
              [testBatch 3 0 none, testBatch 3 1 none],
            .observed .pass_return (trainPass "r0-train-2" (.observed .pass_call two) 1
              [trainBatch 1 (.observed .criterion_return lossA)]), missing, missing⟩])]) = none ∧
      importRun expected
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)]),
          (1, entry "observed" 0 1 [capture (payload "r0" 2 two 1 lossA 3)])]) = none := by
  decide +kernel

/-- The explicitly selected retry is imported, and the capture without payload
before it is not chosen in its place. -/
theorem explicit_capture_selected :
    imported
        (run 0 [(0, entry "observed" 0 0 [capture (payload "r0" 1 one 0 eighth 3)]),
          (1, entry "observed" 0 1 [{ capture (payload "r0" 2 two 1 lossA 3) with payload := none },
            capture (payload "r0" 2 two 1 lossA 3)])]) = some (executed 0) := by
  decide +kernel

end AdamW.Execution.ImportSynthetic
