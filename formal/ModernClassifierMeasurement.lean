import ModernEvaluationCollation
import ModernClassifierStateTransport
import ModernClassifierEvaluation
import ModernMeasurementCollection

/-!
The complete finite test-error measurement of the designated classifier for one supplied
checkpoint.

**Inputs.** The inputs are:

- a supplied typed stream of samples (`ImageSample τ`), each an image of shape `[3, 32, 32]`
  and a target tensor of shape `τ` at software binary32;
- a batching name and a maximum batch size;
- one `ClassifierConfig`;
- one checkpoint pack, typed at an explicit positive source batch size.

The measurement also takes an `AdamW.EvaluationSet stream.size 10`. Its target function
supplies the labels.

**Complete rows** (`completeRows`). The stream is paired with original positions
(`ModernEvaluationBatchCoverage.indexed`) and split by the library operation
`SampleStream.batches`, which keeps a shorter final batch. Each emitted batch is handled in
order (`evaluateEmittedBatch`):

1. an empty batch is rejected with its index (an emitted batch is never empty);
2. the batch is collated by `collateIndexed` at its own actual length, keeping its positions;
3. the collated images are read at the classifier input type through the proved shape
   equation `imageShape_eq` (`classifierImages`);
4. `ModernClassifierEvaluation.evaluateBatch` evaluates the batch at that length, with the
   same `cfg` and with `ModernClassifierStateTransport.transport` of the one supplied
   checkpoint.

The definition contains no evaluator or score-table argument and no per-batch checkpoint.
In its source text the traversal (`evaluateEmittedFrom`) applies `evaluateBatch` once per
emitted batch and keeps that batch's rows, paired with the batch's retained positions. The
theorems below are equations about returned values; they state no execution count.

**Placement** (`assembleRows`). The retained positions, in traversal order, must be exactly
`0, 1, …, n - 1`. Then position `t` receives the row retained with position `t`. Otherwise
the positions are returned as a failure. No row is filled by a default value, no failing
batch or nonfinite row is dropped, and equal sample values are not merged.

**Measurement.** `checkpointEvaluation` feeds the complete rows to the existing
`ModernMeasurementCollection.cellEvaluation` with the supplied evaluation set. `testError`
is the resulting `ModernTop1.errorFraction`.

**Proved.**

- Image conversion. `inputShape_eq` gives `inputShape length 3 size32 = [length, 3, 32, 32]`,
  from `ModernShakeClassifier.grid_to_shape`. Row selection commutes with the conversion
  (`unstack_classifierImages`), and the conversion changes no tensor (`classifierImage_heq`).
- Coverage. After successful batching and traversal, the retained positions are each
  original position once, in order (`traversal_placed`), so placement never fails. Position
  `t` holds the row retained with position `t` (`completeRows_entries`).
- Every emitted batch (`completeRows_batch`). A successful result implies that each emitted
  batch was collated at its actual length and evaluated successfully, with the same `cfg`
  and the transported checkpoint. Its row `j` is the complete row at position
  `index * batchSize + j`. Row `j` of its converted image tensor is the converted image of
  that original sample, and row `j` of its collated targets is that sample's target.
- Every position (`completeRows_row`). The same relation, stated from each original
  position.
- Failures.
  - A batching failure keeps the library message (`completeRows_batching_error`,
    `completeRows_zero`, `completeRows_empty`).
  - After successful batching, every failure is an evaluator failure of one emitted batch,
    with that batch's index and the evaluator's original failure; every earlier batch
    succeeded (`completeRows_error`).
  - A failing emitted batch leaves no complete rows (`completeRows_failed_batch`).
  - A row rejected by Top-1, such as a `nonfinite` row, makes the measurement fail
    (`checkpointEvaluation_row_rejected`, `checkpointEvaluation_nonfinite`).
- Rate. A successful measurement's error fraction is exactly
  `Top1FinalMeasurement.rate` of its predictions (`checkpointEvaluation_rate`,
  `testError_ok`). The predictions are the Top-1 selections of the complete rows, and the
  targets are the evaluation set's own (`checkpointEvaluation_spec`).

**Targets and labels.** The collated target tensor is computed by the library collation
and related to each sample's target (`completeRows_batch`), but neither the classifier
evaluation nor the measurement reads it. Predictions are compared with `s.target`, the
target function of the supplied evaluation set. No one-hot or class decoding of target
tensors is defined.

**Not established.**

- That `s.target t` and `s.exampleId t` describe the sample at position `t` of the stream,
  or that the stream and the labels are decoded from actual dataset bytes. This remains an
  explicit dataset and protocol obligation.
- Success of the builder, emptiness of its observer array and success of compilation for
  any particular configuration, batch size or checkpoint. Every such failure is returned,
  not assumed away.
- Provenance or selection of the checkpoint, initialization and training.
- Agreement with native, GPU or historical execution, including the optimized `stackFast`
  implementation of the library stacking used by collation.
- Execution counts and cost.
-/

namespace ModernClassifierMeasurement

open TorchLean.Data
open ModernEvaluationBatchCoverage ModernEvaluationCollation
open ModernClassifierEvaluation (Binary32)

/-- One supplied evaluation sample: an image of shape `[3, 32, 32]` and a target tensor of
shape `τ`, at software binary32. -/
abbrev ImageSample (τ : Spec.Shape) : Type :=
  TorchLean.Sample.Supervised Binary32 imageShape τ

/-! ### The classifier input shape -/

/-- The designated classifier's per-example input shape, as written by
`ModernShakeConvolution.inputShape`: three channels over the library conversion of the
`size32` grid. -/
abbrev classifierImageShape : Spec.Shape :=
  Spec.Shape.prependDim (TorchLean.Tensor.to ModernShakeClassifier.size32 Spec.Shape) 3

/-- The image shape `[3, 32, 32]` is the classifier's per-example input shape. The library
conversion of the grid is evaluated by `ModernShakeClassifier.grid_to_shape`. -/
theorem imageShape_eq : imageShape = classifierImageShape := by
  first
    | exact congrArg (fun grid : Spec.Shape => Spec.Shape.prependDim grid 3)
        (ModernShakeClassifier.grid_to_shape 32).symm
    | (have grid : TorchLean.Tensor.to ModernShakeClassifier.size32 Spec.Shape = [32, 32] :=
          ModernShakeClassifier.grid_to_shape 32
       simp only [imageShape, classifierImageShape, grid] <;> rfl)

/-- The designated classifier's input shape at batch length `length` is
`[length, 3, 32, 32]`. -/
theorem inputShape_eq (length : Nat) :
    ModernShakeConvolution.inputShape length 3 ModernShakeClassifier.size32 =
      [length, 3, 32, 32] :=
  congrArg (Spec.Shape.dim length) imageShape_eq.symm

/-- One image of shape `[3, 32, 32]`, read at the classifier's per-example input shape
through the proved equation `imageShape_eq`. The tensor is not changed. -/
def classifierImage (image : TorchLean.Tensor Binary32 imageShape) :
    TorchLean.Tensor Binary32 classifierImageShape :=
  cast (congrArg (fun shape => TorchLean.Tensor Binary32 shape) imageShape_eq) image

/-- A collated image batch of length `length`, read at the designated classifier's input
type `inputShape length 3 size32` through the same proved equation. The tensor is not
changed. -/
def classifierImages {length : Nat}
    (images : TorchLean.Tensor Binary32 [length, 3, 32, 32]) :
    TorchLean.Tensor Binary32
      (ModernShakeConvolution.inputShape length 3 ModernShakeClassifier.size32) :=
  cast (congrArg (fun shape => TorchLean.Tensor Binary32 (Spec.Shape.dim length shape))
    imageShape_eq) images

/-- The converted image is the supplied image. -/
theorem classifierImage_heq (image : TorchLean.Tensor Binary32 imageShape) :
    HEq (classifierImage image) image :=
  cast_heq _ image

/-- The converted batch is the supplied batch. -/
theorem classifierImages_heq {length : Nat}
    (images : TorchLean.Tensor Binary32 [length, 3, 32, 32]) :
    HEq (classifierImages images) images :=
  cast_heq _ images

/-- Row selection commutes with a cast along an equation of row shapes. -/
theorem unstack_cast {α : Type} [TorchLean.Storage α] {length : Nat} {shape shape' : Spec.Shape}
    (equal : shape = shape') (images : TorchLean.Tensor α (Spec.Shape.dim length shape))
    (row : Fin length) :
    TorchLean.Tensor.unstack
        (cast (congrArg (fun s => TorchLean.Tensor α (Spec.Shape.dim length s)) equal) images)
        row =
      cast (congrArg (fun s => TorchLean.Tensor α s) equal)
        (TorchLean.Tensor.unstack images row) := by
  subst equal
  rfl

/-- **Row transport through the conversion.** Row `row` of the converted batch is the
converted row `row` of the collated batch. -/
theorem unstack_classifierImages {length : Nat}
    (images : TorchLean.Tensor Binary32 [length, 3, 32, 32]) (row : Fin length) :
    TorchLean.Tensor.unstack (classifierImages images) row =
      classifierImage (TorchLean.Tensor.unstack images row) :=
  unstack_cast imageShape_eq images row

/-! ### Failures -/

/-- A failure of the complete rows: its stage, the index of the responsible emitted batch
where there is one, and the original message or reason. -/
inductive RowsFailure where
  /-- `SampleStream.batches` rejected the request; its message is kept. -/
  | batching (message : String)
  /-- The emitted batch with this index is empty. -/
  | emptyBatch (batch : Nat)
  /-- Collation of the emitted batch with this index failed; the library message is kept. -/
  | collation (batch : Nat) (message : String)
  /-- The designated evaluation of the emitted batch with this index failed; its failure
  is kept. -/
  | evaluation (batch : Nat) (failure : ModernClassifierEvaluation.EvaluationFailure)
  /-- The retained positions, in traversal order, are not `0, 1, …, n - 1`; they are
  listed. -/
  | placement (positions : List Nat)
  deriving DecidableEq, Repr

/-- A failure of the checkpoint evaluation: a failure of the complete rows, or the existing
row-level failure of `cellEvaluation` with its example index. -/
inductive MeasurementFailure (n : Nat) where
  | rows (failure : RowsFailure)
  | row (failure : ModernTop1.EvaluationError n)

/-! ### Results of `Except` -/

section ExceptResults

variable {ε ε' α β : Type}

theorem ok_bind (value : α) (k : α → Except ε β) :
    (Except.ok value : Except ε α).bind k = k value :=
  rfl

theorem error_bind (failure : ε) (k : α → Except ε β) :
    (Except.error failure : Except ε α).bind k = .error failure :=
  rfl

theorem ok_mapError (f : ε → ε') (value : α) :
    (Except.ok value : Except ε α).mapError f = .ok value :=
  rfl

theorem error_mapError (f : ε → ε') (failure : ε) :
    (Except.error failure : Except ε α).mapError f = .error (f failure) :=
  rfl

theorem bind_eq_ok {x : Except ε α} {k : α → Except ε β} {y : β}
    (success : x.bind k = .ok y) : ∃ value, x = .ok value ∧ k value = .ok y := by
  cases x with
  | error failure => cases success
  | ok value => exact ⟨value, rfl, success⟩

theorem bind_eq_error {x : Except ε α} {k : α → Except ε β} {e : ε}
    (failed : x.bind k = .error e) :
    x = .error e ∨ ∃ value, x = .ok value ∧ k value = .error e := by
  cases x with
  | error failure => exact Or.inl (congrArg Except.error (Except.error.inj failed))
  | ok value => exact Or.inr ⟨value, rfl, failed⟩

theorem map_eq_error {g : α → β} {x : Except ε α} {e : ε}
    (failed : x.map g = .error e) : x = .error e := by
  cases x with
  | error failure =>
      -- `failed` lies in the output type `Except ε β`, the goal in the input type
      -- `Except ε α`; only the failure payload is shared.
      have payload : failure = e := Except.error.inj failed
      exact congrArg (@Except.error ε α) payload
  | ok value => cases failed

theorem mapError_eq_ok {f : ε → ε'} {x : Except ε α} {y : α}
    (success : x.mapError f = .ok y) : x = .ok y := by
  cases x with
  | error failure => cases success
  | ok value =>
      -- `success` lies in the output type `Except ε' α`, the goal in the input type
      -- `Except ε α`; only the success value is shared.
      have payload : value = y := Except.ok.inj success
      exact congrArg (@Except.ok ε α) payload

theorem mapError_eq_error {f : ε → ε'} {x : Except ε α} {e : ε'}
    (failed : x.mapError f = .error e) : ∃ failure, x = .error failure ∧ f failure = e := by
  cases x with
  | error failure => exact ⟨failure, rfl, Except.error.inj failed⟩
  | ok value => cases failed

theorem mapError_bind_eq_ok {f : ε → ε'} {x : Except ε α} {k : α → Except ε' β} {y : β}
    (success : (x.mapError f).bind k = .ok y) : ∃ value, x = .ok value ∧ k value = .ok y := by
  cases x with
  | error failure => cases success
  | ok value => exact ⟨value, rfl, success⟩

theorem mapError_bind_eq_error {f : ε → ε'} {x : Except ε α} {k : α → Except ε' β} {e : ε'}
    (failed : (x.mapError f).bind k = .error e) :
    (∃ failure, x = .error failure ∧ f failure = e) ∨
      ∃ value, x = .ok value ∧ k value = .error e := by
  cases x with
  | error failure => exact Or.inl ⟨failure, rfl, Except.error.inj failed⟩
  | ok value => exact Or.inr ⟨value, rfl, failed⟩

theorem mapError_bind_eq_error_of_ok {f : ε → ε'} {x : Except ε α} {k : α → Except ε' β}
    {e : ε'} {value : α} (succeeded : x = .ok value)
    (failed : (x.mapError f).bind k = .error e) : k value = .error e := by
  subst succeeded
  exact failed

theorem mapError_map_eq_ok {f : ε → ε'} {g : α → β} {x : Except ε α} {y : β}
    (success : (x.mapError f).map g = .ok y) : ∃ value, x = .ok value ∧ g value = y := by
  cases x with
  | error failure => cases success
  | ok value => exact ⟨value, rfl, Except.ok.inj success⟩

theorem mapError_map_eq_error {f : ε → ε'} {g : α → β} {x : Except ε α} {e : ε'}
    (failed : (x.mapError f).map g = .error e) :
    ∃ failure, x = .error failure ∧ f failure = e := by
  cases x with
  | error failure => exact ⟨failure, rfl, Except.error.inj failed⟩
  | ok value => cases failed

end ExceptResults

/-! ### Retained positions paired with evaluated rows -/

/-- Pairing positions with evaluated rows keeps the positions, in order. -/
theorem zip_fst {β : Type} {size length : Nat} (positions : Array (Fin size))
    (values : Fin length → β) (sized : positions.size = length) :
    (positions.toList.zip (List.ofFn values)).map Prod.fst = positions.toList := by
  apply List.map_fst_zip
  rw [Array.length_toList, List.length_ofFn]
  exact Nat.le_of_eq sized

/-- Entry `row` of the pairing is position `row` with evaluated row `row`. -/
theorem zip_getElem? {β : Type} {size length : Nat} (positions : Array (Fin size))
    (values : Fin length → β) (sized : positions.size = length) (row : Fin length) :
    (positions.toList.zip (List.ofFn values))[row.val]? =
      some (positions[row.val]'(Nat.lt_of_lt_of_eq row.isLt sized.symm), values row) := by
  first
    | (apply List.getElem?_zip_eq_some.mpr
       constructor
       · rw [Array.getElem?_toList]
         exact Array.getElem?_eq_getElem (Nat.lt_of_lt_of_eq row.isLt sized.symm)
       · have inside : row.val < (List.ofFn values).length := by
           rw [List.length_ofFn]
           exact row.isLt
         rw [List.getElem?_eq_getElem inside, List.getElem_ofFn] <;> rfl)
    | (have inside : row.val < (positions.toList.zip (List.ofFn values)).length := by
         rw [List.length_zip, Array.length_toList, List.length_ofFn, sized, Nat.min_self]
         exact row.isLt
       rw [List.getElem?_eq_getElem inside, List.getElem_zip, Array.getElem_toList,
         List.getElem_ofFn] <;> rfl)

/-! ### Placement by retained position -/

/-- Entries whose positions are `0, 1, …, size - 1` number `size`. -/
theorem placed_length {β : Type} {size : Nat} {entries : List (Fin size × β)}
    (placed : entries.map Prod.fst = List.finRange size) : entries.length = size := by
  have lengths := congrArg List.length placed
  rw [List.length_map, List.length_finRange] at lengths
  exact lengths

theorem placed_lt {β : Type} {size : Nat} {entries : List (Fin size × β)}
    (placed : entries.map Prod.fst = List.finRange size) (position : Fin size) :
    position.val < entries.length := by
  rw [placed_length placed]
  exact position.isLt

/-- With positions `0, 1, …, size - 1`, the entry at traversal index `t` carries position
`t`. -/
theorem placed_getElem {β : Type} {size : Nat} {entries : List (Fin size × β)}
    (placed : entries.map Prod.fst = List.finRange size) (position : Fin size) :
    (entries[position.val]'(placed_lt placed position)).1 = position := by
  have inside : position.val < (entries.map Prod.fst).length := by
    rw [List.length_map]
    exact placed_lt placed position
  have mapped := List.getElem_of_eq placed inside
  first
    | (rw [List.getElem_map, List.getElem_finRange] at mapped
       exact mapped.trans (Fin.ext rfl))
    | (simp only [List.getElem_map, List.getElem_finRange] at mapped
       exact mapped.trans (Fin.ext rfl))

/-- Place every retained row at its retained position. The rows are accepted only when the
retained positions, in traversal order, are exactly `0, 1, …, size - 1`; position `t` then
receives the row retained with position `t`. Otherwise the positions are returned as a
failure. No row is filled by a default value. -/
def assembleRows {size : Nat} (entries : List (Fin size × ModernTop1.ScoreRow)) :
    Except RowsFailure (Fin size → ModernTop1.ScoreRow) :=
  if placed : entries.map Prod.fst = List.finRange size then
    .ok fun position => (entries[position.val]'(placed_lt placed position)).2
  else
    .error (.placement (entries.map fun entry => entry.1.val))

theorem assembleRows_of_placed {size : Nat} {entries : List (Fin size × ModernTop1.ScoreRow)}
    (placed : entries.map Prod.fst = List.finRange size) :
    assembleRows entries =
      .ok fun position => (entries[position.val]'(placed_lt placed position)).2 := by
  unfold assembleRows
  rw [dite_eq_left placed]

theorem assembleRows_not_placed {size : Nat} {entries : List (Fin size × ModernTop1.ScoreRow)}
    (misplaced : entries.map Prod.fst ≠ List.finRange size) :
    assembleRows entries = .error (.placement (entries.map fun entry => entry.1.val)) := by
  unfold assembleRows
  rw [dite_eq_right misplaced]

/-- Placement succeeds only on positions `0, 1, …, size - 1`, and then reads each row at
its own position. -/
theorem assembleRows_placed {size : Nat} {entries : List (Fin size × ModernTop1.ScoreRow)}
    {rows : Fin size → ModernTop1.ScoreRow} (success : assembleRows entries = .ok rows) :
    ∃ placed : entries.map Prod.fst = List.finRange size,
      rows = fun position => (entries[position.val]'(placed_lt placed position)).2 := by
  by_cases placed : entries.map Prod.fst = List.finRange size
  · rw [assembleRows_of_placed placed] at success
    cases success
    exact ⟨placed, rfl⟩
  · rw [assembleRows_not_placed placed] at success
    cases success

/-- After placement, the entry at traversal index `t` is position `t` with row `t`. -/
theorem assembleRows_entry {size : Nat} {entries : List (Fin size × ModernTop1.ScoreRow)}
    {rows : Fin size → ModernTop1.ScoreRow} (success : assembleRows entries = .ok rows)
    (position : Fin size) :
    ∃ inside : position.val < entries.length,
      entries[position.val]'inside = (position, rows position) := by
  obtain ⟨placed, rfl⟩ := assembleRows_placed success
  refine ⟨placed_lt placed position, ?_⟩
  first
    | exact Prod.ext (placed_getElem placed position) rfl
    | (have pair : entries[position.val]'(placed_lt placed position) =
          ((entries[position.val]'(placed_lt placed position)).1,
            (entries[position.val]'(placed_lt placed position)).2) := rfl
       rw [placed_getElem placed position] at pair
       exact pair)

/-- The same statement by traversal index. -/
theorem assembleRows_getElem {size : Nat} {entries : List (Fin size × ModernTop1.ScoreRow)}
    {rows : Fin size → ModernTop1.ScoreRow} (success : assembleRows entries = .ok rows)
    (index : Nat) (below : index < entries.length) :
    ∃ inside : index < size, entries[index]'below = (⟨index, inside⟩, rows ⟨index, inside⟩) := by
  obtain ⟨placed, _⟩ := assembleRows_placed success
  have inside : index < size := by
    rw [← placed_length placed]
    exact below
  obtain ⟨_, entryEq⟩ := assembleRows_entry success ⟨index, inside⟩
  exact ⟨inside, entryEq⟩

/-! ### The designated evaluation of every emitted batch -/

/-- One emitted batch, with its index: reject an empty batch, collate at the batch's actual
length, read the images at the classifier input type, and evaluate them with the designated
classifier, the fixed configuration and the transport of the one supplied checkpoint. The
evaluated rows are paired with the retained positions, in batch order. -/
def evaluateEmittedBatch {τ : Spec.Shape} {size : Nat}
    (cfg : ModernShakeClassifier.ClassifierConfig) (sourceBatch : Nat)
    (sourcePositive : 0 < sourceBatch)
    (checkpoint : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes sourceBatch sourcePositive cfg))
    (index : Nat) (batch : Array (Fin size × ImageSample τ)) :
    Except RowsFailure (List (Fin size × ModernTop1.ScoreRow)) :=
  if positive : 0 < batch.size then
    ((collateIndexed batch.size batch).mapError (RowsFailure.collation index)).bind
      fun collation =>
        ((ModernClassifierEvaluation.evaluateBatch batch.size positive cfg
            (ModernClassifierStateTransport.transport batch.size positive checkpoint)
            (classifierImages (classifierInput collation.2))).mapError
              (RowsFailure.evaluation index)).map
          fun batchRows => collation.1.toList.zip (List.ofFn batchRows)
  else
    .error (.emptyBatch index)

/-- The emitted batches in order from index `index`. Each batch's paired rows are kept; the
first failure is returned. -/
def evaluateEmittedFrom {τ : Spec.Shape} {size : Nat}
    (cfg : ModernShakeClassifier.ClassifierConfig) (sourceBatch : Nat)
    (sourcePositive : 0 < sourceBatch)
    (checkpoint : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes sourceBatch sourcePositive cfg)) :
    Nat → List (Array (Fin size × ImageSample τ)) →
      Except RowsFailure (List (List (Fin size × ModernTop1.ScoreRow)))
  | _, [] => .ok []
  | index, batch :: rest =>
      (evaluateEmittedBatch cfg sourceBatch sourcePositive checkpoint index batch).bind
        fun entries =>
          (evaluateEmittedFrom cfg sourceBatch sourcePositive checkpoint (index + 1) rest).map
            fun results => entries :: results

/-- **The complete rows.** Batch the indexed stream with the library operation, evaluate
every emitted batch in order, and place each row at its retained original position. -/
def completeRows {τ : Spec.Shape} (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ)) (cfg : ModernShakeClassifier.ClassifierConfig)
    (sourceBatch : Nat) (sourcePositive : 0 < sourceBatch)
    (checkpoint : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes sourceBatch sourcePositive cfg)) :
    Except RowsFailure (Fin stream.size → ModernTop1.ScoreRow) :=
  ((SampleStream.batches name batchSize (indexed stream)).mapError RowsFailure.batching).bind
    fun batches =>
      (evaluateEmittedFrom cfg sourceBatch sourcePositive checkpoint 0 batches.toList).bind
        fun results => assembleRows results.flatten

/-- **The checkpoint evaluation.** The complete rows, evaluated by the existing
`cellEvaluation` with the supplied evaluation set and its own target function. -/
def checkpointEvaluation {τ : Spec.Shape} (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ)) (s : AdamW.EvaluationSet stream.size 10)
    (cfg : ModernShakeClassifier.ClassifierConfig) (sourceBatch : Nat)
    (sourcePositive : 0 < sourceBatch)
    (checkpoint : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes sourceBatch sourcePositive cfg)) :
    Except (MeasurementFailure stream.size) (ModernTop1.Evaluation stream.size) :=
  ((completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint).mapError
      MeasurementFailure.rows).bind
    fun rows => (ModernMeasurementCollection.cellEvaluation s rows).mapError MeasurementFailure.row

/-- **The test error** of the supplied checkpoint: the existing error fraction of the
checkpoint evaluation. -/
def testError {τ : Spec.Shape} (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ)) (s : AdamW.EvaluationSet stream.size 10)
    (cfg : ModernShakeClassifier.ClassifierConfig) (sourceBatch : Nat)
    (sourcePositive : 0 < sourceBatch)
    (checkpoint : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes sourceBatch sourcePositive cfg)) :
    Except (MeasurementFailure stream.size) ℚ :=
  (checkpointEvaluation name batchSize stream s cfg sourceBatch sourcePositive checkpoint).map
    ModernTop1.errorFraction

/-! ### One batch and the traversal -/

section Traversal

variable {τ : Spec.Shape} {size : Nat} {cfg : ModernShakeClassifier.ClassifierConfig}
  {sourceBatch : Nat} {sourcePositive : 0 < sourceBatch}
  {checkpoint : TorchLean.TensorPack Binary32
    (ModernShakeClassifier.classifierShapes sourceBatch sourcePositive cfg)}

/-- A successful batch is nonempty, collated at its actual length with its own positions,
and evaluated by `evaluateBatch` with the same `cfg` and the transported checkpoint. Its
entries pair the positions with all evaluated rows, in order. -/
theorem evaluateEmittedBatch_ok {index : Nat} {batch : Array (Fin size × ImageSample τ)}
    {entries : List (Fin size × ModernTop1.ScoreRow)}
    (success : evaluateEmittedBatch cfg sourceBatch sourcePositive checkpoint index batch =
      .ok entries) :
    ∃ (positive : 0 < batch.size)
      (collated : TorchLean.Sample.Batch Binary32 batch.size imageShape τ)
      (batchRows : Fin batch.size → ModernTop1.ScoreRow),
      collateIndexed batch.size batch = .ok (batch.map Prod.fst, collated) ∧
      ModernClassifierEvaluation.evaluateBatch batch.size positive cfg
          (ModernClassifierStateTransport.transport batch.size positive checkpoint)
          (classifierImages (classifierInput collated)) = .ok batchRows ∧
      entries = (batch.map Prod.fst).toList.zip (List.ofFn batchRows) := by
  by_cases positive : 0 < batch.size
  · unfold evaluateEmittedBatch at success
    rw [dite_eq_left positive] at success
    obtain ⟨⟨positions, collated⟩, collation, evaluated⟩ := mapError_bind_eq_ok success
    obtain ⟨batchRows, evaluation, rfl⟩ := mapError_map_eq_ok evaluated
    obtain ⟨rfl, _⟩ := collateIndexed_ok_iff.mp collation
    exact ⟨positive, collated, batchRows, collation, evaluation, rfl⟩
  · unfold evaluateEmittedBatch at success
    rw [dite_eq_right positive] at success
    cases success

/-- A nonempty batch fails only in the designated evaluation: collation at its actual
length succeeds, and the batch's failure is the evaluator's failure with the batch index. -/
theorem evaluateEmittedBatch_error {index : Nat} {batch : Array (Fin size × ImageSample τ)}
    {failure : RowsFailure} (positive : 0 < batch.size)
    (failed : evaluateEmittedBatch cfg sourceBatch sourcePositive checkpoint index batch =
      .error failure) :
    ∃ (collated : TorchLean.Sample.Batch Binary32 batch.size imageShape τ)
      (evalFailure : ModernClassifierEvaluation.EvaluationFailure),
      collateIndexed batch.size batch = .ok (batch.map Prod.fst, collated) ∧
      ModernClassifierEvaluation.evaluateBatch batch.size positive cfg
          (ModernClassifierStateTransport.transport batch.size positive checkpoint)
          (classifierImages (classifierInput collated)) = .error evalFailure ∧
      failure = .evaluation index evalFailure := by
  obtain ⟨collated, collation⟩ :=
    collateIndexed_ok_of_size (batch := batch) (n := batch.size) rfl
  unfold evaluateEmittedBatch at failed
  rw [dite_eq_left positive] at failed
  have evaluated := mapError_bind_eq_error_of_ok collation failed
  obtain ⟨evalFailure, evaluation, rfl⟩ := mapError_map_eq_error evaluated
  exact ⟨collated, evalFailure, collation, evaluation, rfl⟩

/-- An empty batch is rejected with its index; the classifier is not reached. -/
theorem evaluateEmittedBatch_empty (index : Nat) :
    evaluateEmittedBatch cfg sourceBatch sourcePositive checkpoint index
      (#[] : Array (Fin size × ImageSample τ)) = .error (.emptyBatch index) := by
  first
    | rfl
    | (unfold evaluateEmittedBatch
       rw [dite_eq_right
         (Nat.lt_irrefl 0 : ¬ 0 < (#[] : Array (Fin size × ImageSample τ)).size)])

theorem evaluateEmittedFrom_nil (start : Nat) :
    evaluateEmittedFrom cfg sourceBatch sourcePositive checkpoint start
      ([] : List (Array (Fin size × ImageSample τ))) = .ok [] := by
  first
    | rfl
    | simp only [evaluateEmittedFrom]

theorem evaluateEmittedFrom_cons (start : Nat) (batch : Array (Fin size × ImageSample τ))
    (rest : List (Array (Fin size × ImageSample τ))) :
    evaluateEmittedFrom cfg sourceBatch sourcePositive checkpoint start (batch :: rest) =
      (evaluateEmittedBatch cfg sourceBatch sourcePositive checkpoint start batch).bind
        fun entries =>
          (evaluateEmittedFrom cfg sourceBatch sourcePositive checkpoint (start + 1) rest).map
            fun results => entries :: results := by
  first
    | rfl
    | simp only [evaluateEmittedFrom]

/-- A successful traversal keeps one result per batch, and result `k` is the successful
evaluation of batch `k` with index `start + k`. -/
theorem evaluateEmittedFrom_ok :
    ∀ (bs : List (Array (Fin size × ImageSample τ))) (start : Nat)
      (results : List (List (Fin size × ModernTop1.ScoreRow))),
      evaluateEmittedFrom cfg sourceBatch sourcePositive checkpoint start bs = .ok results →
      results.length = bs.length ∧
        ∀ (k : Nat) (batch : Array (Fin size × ImageSample τ))
          (entries : List (Fin size × ModernTop1.ScoreRow)),
          bs[k]? = some batch → results[k]? = some entries →
          evaluateEmittedBatch cfg sourceBatch sourcePositive checkpoint (start + k) batch =
            .ok entries := by
  intro bs
  induction bs with
  | nil =>
      intro start results success
      rw [evaluateEmittedFrom_nil] at success
      cases success
      refine ⟨rfl, ?_⟩
      intro k batch entries batchEq _
      first
        | (rw [List.getElem?_nil] at batchEq; cases batchEq)
        | cases batchEq
        | simp at batchEq
  | cons batch rest ih =>
      intro start results success
      rw [evaluateEmittedFrom_cons] at success
      obtain ⟨entries, evaluated, tail⟩ := bind_eq_ok success
      obtain ⟨tailResults, tailEq, rfl⟩ := map_eq_ok tail
      obtain ⟨lengths, related⟩ := ih (start + 1) tailResults tailEq
      refine ⟨congrArg (· + 1) lengths, ?_⟩
      intro k batch' entries' batchEq entriesEq
      cases k with
      | zero =>
          rw [List.getElem?_cons_zero] at batchEq entriesEq
          cases batchEq
          cases entriesEq
          exact evaluated
      | succ k =>
          rw [List.getElem?_cons_succ] at batchEq entriesEq
          have index : start + (k + 1) = start + 1 + k := by omega
          rw [index]
          exact related k batch' entries' batchEq entriesEq

/-- The positions retained by a successful traversal are the positions of its batches,
batch by batch and in order. -/
theorem evaluateEmittedFrom_positions :
    ∀ (bs : List (Array (Fin size × ImageSample τ))) (start : Nat)
      (results : List (List (Fin size × ModernTop1.ScoreRow))),
      evaluateEmittedFrom cfg sourceBatch sourcePositive checkpoint start bs = .ok results →
      results.map (List.map Prod.fst) = bs.map fun batch => batch.toList.map Prod.fst := by
  intro bs
  induction bs with
  | nil =>
      intro start results success
      rw [evaluateEmittedFrom_nil] at success
      cases success
      rfl
  | cons batch rest ih =>
      intro start results success
      rw [evaluateEmittedFrom_cons] at success
      obtain ⟨entries, evaluated, tail⟩ := bind_eq_ok success
      obtain ⟨tailResults, tailEq, rfl⟩ := map_eq_ok tail
      obtain ⟨_, _, batchRows, _, _, rfl⟩ := evaluateEmittedBatch_ok evaluated
      rw [List.map_cons, List.map_cons, ih (start + 1) tailResults tailEq,
        zip_fst (batch.map Prod.fst) batchRows Array.size_map, Array.toList_map]

/-- A failed traversal returns the failure of its first failing batch, with index
`start + k`; every earlier batch succeeded. -/
theorem evaluateEmittedFrom_error :
    ∀ (bs : List (Array (Fin size × ImageSample τ))) (start : Nat) (failure : RowsFailure),
      evaluateEmittedFrom cfg sourceBatch sourcePositive checkpoint start bs = .error failure →
      ∃ (k : Nat) (batch : Array (Fin size × ImageSample τ)), bs[k]? = some batch ∧
        evaluateEmittedBatch cfg sourceBatch sourcePositive checkpoint (start + k) batch =
          .error failure ∧
        ∀ (j : Nat) (earlier : Array (Fin size × ImageSample τ)), j < k →
          bs[j]? = some earlier →
          ∃ entries, evaluateEmittedBatch cfg sourceBatch sourcePositive checkpoint (start + j)
            earlier = .ok entries := by
  intro bs
  induction bs with
  | nil =>
      intro start failure failed
      rw [evaluateEmittedFrom_nil] at failed
      cases failed
  | cons batch rest ih =>
      intro start failure failed
      rw [evaluateEmittedFrom_cons] at failed
      rcases bind_eq_error failed with batchFailed | ⟨entries, evaluated, tailFailed⟩
      · refine ⟨0, batch, rfl, batchFailed, ?_⟩
        intro j earlier below _
        exact absurd below (Nat.not_lt_zero j)
      · obtain ⟨k, failing, failingEq, failingEval, before⟩ :=
          ih (start + 1) failure (map_eq_error tailFailed)
        refine ⟨k + 1, failing, failingEq, ?_, ?_⟩
        · have index : start + (k + 1) = start + 1 + k := by omega
          rw [index]
          exact failingEval
        · intro j earlier below earlierEq
          cases j with
          | zero =>
              rw [List.getElem?_cons_zero] at earlierEq
              cases earlierEq
              exact ⟨entries, evaluated⟩
          | succ j =>
              rw [List.getElem?_cons_succ] at earlierEq
              obtain ⟨found, foundEq⟩ := before j earlier (by omega) earlierEq
              have index : start + (j + 1) = start + 1 + j := by omega
              rw [index]
              exact ⟨found, foundEq⟩

end Traversal

/-! ### The complete rows -/

section Complete

variable {τ : Spec.Shape} {cfg : ModernShakeClassifier.ClassifierConfig}
  {sourceBatch : Nat} {sourcePositive : 0 < sourceBatch}
  {checkpoint : TorchLean.TensorPack Binary32
    (ModernShakeClassifier.classifierShapes sourceBatch sourcePositive cfg)}
  {name : String} {batchSize : Nat} {stream : SampleStream (ImageSample τ)}

/-- **Coverage.** After successful batching and traversal, the retained positions are every
original position once, in order. Placement therefore never fails. -/
theorem traversal_placed {batches : Array (Array (Fin stream.size × ImageSample τ))}
    {results : List (List (Fin stream.size × ModernTop1.ScoreRow))}
    (batched : SampleStream.batches name batchSize (indexed stream) = .ok batches)
    (traversal : evaluateEmittedFrom cfg sourceBatch sourcePositive checkpoint 0 batches.toList =
      .ok results) :
    results.flatten.map Prod.fst = List.finRange stream.size := by
  have positions := evaluateEmittedFrom_positions batches.toList 0 results traversal
  have flat : batches.flatten.toList.map Prod.fst =
      (Array.ofFn fun position => (position, stream.get position)).toList.map Prod.fst := by
    rw [indexed_flatten batched]
  rw [Array.toList_flatten, List.map_flatten, List.map_map, Array.toList_ofFn,
    List.map_ofFn] at flat
  rw [List.map_flatten, positions]
  first
    | exact flat
    | simpa [Function.comp_def, List.finRange] using flat

/-- A batching failure is returned with the library message. -/
theorem completeRows_batching_error {message : String}
    (failed : SampleStream.batches name batchSize (indexed stream) = .error message) :
    completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint =
      .error (.batching message) := by
  unfold completeRows
  rw [failed, error_mapError, error_bind]

/-- A zero maximum batch size is rejected with the library message. -/
theorem completeRows_zero :
    completeRows name 0 stream cfg sourceBatch sourcePositive checkpoint =
      .error (.batching s!"{name}: batchSize must be > 0") :=
  completeRows_batching_error (batches_zero name (indexed stream))

/-- An empty stream is rejected with the library message. -/
theorem completeRows_empty (positive : 0 < batchSize) (empty : stream.size = 0) :
    completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint =
      .error (.batching s!"{name}: empty sample stream") :=
  completeRows_batching_error (batches_empty name batchSize (indexed stream) positive empty)

/-- Complete rows require successful library batching. -/
theorem completeRows_batches {rows : Fin stream.size → ModernTop1.ScoreRow}
    (success : completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint =
      .ok rows) :
    ∃ batches, SampleStream.batches name batchSize (indexed stream) = .ok batches := by
  unfold completeRows at success
  obtain ⟨batches, batched, _⟩ := mapError_bind_eq_ok success
  exact ⟨batches, batched⟩

/-- Complete rows come from a successful traversal of the emitted batches and placement of
its retained entries. -/
theorem completeRows_traversal {batches : Array (Array (Fin stream.size × ImageSample τ))}
    {rows : Fin stream.size → ModernTop1.ScoreRow}
    (batched : SampleStream.batches name batchSize (indexed stream) = .ok batches)
    (success : completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint =
      .ok rows) :
    ∃ results : List (List (Fin stream.size × ModernTop1.ScoreRow)),
      evaluateEmittedFrom cfg sourceBatch sourcePositive checkpoint 0 batches.toList =
        .ok results ∧
      assembleRows results.flatten = .ok rows := by
  unfold completeRows at success
  rw [batched, ok_mapError, ok_bind] at success
  exact bind_eq_ok success

/-- **Every example exactly once.** The traversal keeps one result per emitted batch; its
retained positions are every original position once, in order; and position `t` of the
concatenation is `t` with the complete row at `t`. -/
theorem completeRows_entries {batches : Array (Array (Fin stream.size × ImageSample τ))}
    {rows : Fin stream.size → ModernTop1.ScoreRow}
    (batched : SampleStream.batches name batchSize (indexed stream) = .ok batches)
    (success : completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint =
      .ok rows) :
    ∃ results : List (List (Fin stream.size × ModernTop1.ScoreRow)),
      evaluateEmittedFrom cfg sourceBatch sourcePositive checkpoint 0 batches.toList =
        .ok results ∧
      results.length = batches.size ∧
      results.flatten.map Prod.fst = List.finRange stream.size ∧
      ∀ position : Fin stream.size,
        results.flatten[position.val]? = some (position, rows position) := by
  obtain ⟨results, traversal, assembled⟩ := completeRows_traversal batched success
  obtain ⟨lengths, _⟩ := evaluateEmittedFrom_ok batches.toList 0 results traversal
  refine ⟨results, traversal, ?_, traversal_placed batched traversal, ?_⟩
  · rw [lengths, Array.length_toList]
  · intro position
    obtain ⟨inside, entryEq⟩ := assembleRows_entry assembled position
    rw [List.getElem?_eq_getElem inside, entryEq]

/-- **Every emitted batch.** Complete rows imply that each emitted batch was collated at its
actual length and evaluated successfully by `evaluateBatch`, with the same `cfg` and the
transport of the one supplied checkpoint. Row `row` of the batch is the complete row at
position `index * batchSize + row`. Row `row` of its converted images is the converted image
of that original sample, and row `row` of its collated targets is that sample's target. -/
theorem completeRows_batch {batches : Array (Array (Fin stream.size × ImageSample τ))}
    {rows : Fin stream.size → ModernTop1.ScoreRow}
    (batched : SampleStream.batches name batchSize (indexed stream) = .ok batches)
    (success : completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint =
      .ok rows)
    (index : Nat) (below : index < batches.size) :
    ∃ (positive : 0 < batches[index].size)
      (collated : TorchLean.Sample.Batch Binary32 batches[index].size imageShape τ)
      (batchRows : Fin batches[index].size → ModernTop1.ScoreRow),
      collateIndexed batches[index].size batches[index] =
        .ok (batches[index].map Prod.fst, collated) ∧
      ModernClassifierEvaluation.evaluateBatch batches[index].size positive cfg
          (ModernClassifierStateTransport.transport batches[index].size positive checkpoint)
          (classifierImages (classifierInput collated)) = .ok batchRows ∧
      ∀ row : Fin batches[index].size,
        ∃ position : index * batchSize + row.val < stream.size,
          rows ⟨index * batchSize + row.val, position⟩ = batchRows row ∧
          TorchLean.Tensor.unstack (classifierImages (classifierInput collated)) row =
            classifierImage (stream.get ⟨index * batchSize + row.val, position⟩).input ∧
          TorchLean.Tensor.unstack collated.target row =
            (stream.get ⟨index * batchSize + row.val, position⟩).target := by
  obtain ⟨results, traversal, assembled⟩ := completeRows_traversal batched success
  obtain ⟨lengths, related⟩ := evaluateEmittedFrom_ok batches.toList 0 results traversal
  have resultsBelow : index < results.length := by
    rw [lengths, Array.length_toList]
    exact below
  have batchEq : batches.toList[index]? = some batches[index] := by
    rw [Array.getElem?_toList]
    exact Array.getElem?_eq_getElem below
  obtain ⟨entries, entriesEq⟩ : ∃ entries, results[index]? = some entries :=
    ⟨results[index], List.getElem?_eq_getElem resultsBelow⟩
  have evaluated := related index batches[index] entries batchEq entriesEq
  obtain ⟨positive, collated, batchRows, collation, evaluation, rfl⟩ :=
    evaluateEmittedBatch_ok evaluated
  refine ⟨positive, collated, batchRows, collation, evaluation, ?_⟩
  intro row
  obtain ⟨_, _, position, _, imageEq, targetEq⟩ :=
    emitted_image_rows batched index below collation row
  refine ⟨position, ?_, ?_, targetEq⟩
  · have entryAt : ((batches[index].map Prod.fst).toList.zip (List.ofFn batchRows))[row.val]? =
        some (⟨index * batchSize + row.val, position⟩, batchRows row) := by
      rw [zip_getElem? (batches[index].map Prod.fst) batchRows Array.size_map row,
        Array.getElem_map]
      obtain ⟨_, emitted⟩ := indexed_batches_getElem batched index row.val below row.isLt
      rw [emitted] <;> rfl
    have member :
        ((⟨index * batchSize + row.val, position⟩ : Fin stream.size), batchRows row) ∈
          results.flatten :=
      List.mem_flatten.mpr ⟨_, List.mem_iff_getElem?.mpr ⟨index, entriesEq⟩,
        List.mem_iff_getElem?.mpr ⟨row.val, entryAt⟩⟩
    obtain ⟨flatIndex, flatBelow, flatEq⟩ := List.mem_iff_getElem.mp member
    obtain ⟨flatInside, flatAt⟩ := assembleRows_getElem assembled flatIndex flatBelow
    rw [flatAt] at flatEq
    obtain ⟨positionEq, rowEq⟩ := Prod.mk.inj flatEq
    rw [← positionEq]
    exact rowEq
  · exact (unstack_classifierImages (classifierInput collated) row).trans
      (congrArg classifierImage imageEq)

/-- **Every original position.** Complete rows imply that the row at each original position
comes from exactly the emitted batch and batch row that hold it: that batch was collated at
its actual length and evaluated successfully with the same `cfg` and the transported
checkpoint, the batch row's converted image is the converted image of this sample, and its
collated target is this sample's target. -/
theorem completeRows_row {batches : Array (Array (Fin stream.size × ImageSample τ))}
    {rows : Fin stream.size → ModernTop1.ScoreRow}
    (batched : SampleStream.batches name batchSize (indexed stream) = .ok batches)
    (success : completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint =
      .ok rows)
    (position : Fin stream.size) :
    ∃ (index : Nat) (below : index < batches.size) (row : Fin batches[index].size)
      (positive : 0 < batches[index].size)
      (collated : TorchLean.Sample.Batch Binary32 batches[index].size imageShape τ)
      (batchRows : Fin batches[index].size → ModernTop1.ScoreRow),
      index * batchSize + row.val = position.val ∧
      collateIndexed batches[index].size batches[index] =
        .ok (batches[index].map Prod.fst, collated) ∧
      ModernClassifierEvaluation.evaluateBatch batches[index].size positive cfg
          (ModernClassifierStateTransport.transport batches[index].size positive checkpoint)
          (classifierImages (classifierInput collated)) = .ok batchRows ∧
      rows position = batchRows row ∧
      TorchLean.Tensor.unstack (classifierImages (classifierInput collated)) row =
        classifierImage (stream.get position).input ∧
      TorchLean.Tensor.unstack collated.target row = (stream.get position).target := by
  obtain ⟨results, traversal, assembled⟩ := completeRows_traversal batched success
  obtain ⟨lengths, related⟩ := evaluateEmittedFrom_ok batches.toList 0 results traversal
  obtain ⟨inside, entryEq⟩ := assembleRows_entry assembled position
  have member : (position, rows position) ∈ results.flatten := by
    rw [← entryEq]
    exact List.getElem_mem inside
  obtain ⟨entries, entriesMem, rowMem⟩ := List.mem_flatten.mp member
  obtain ⟨index, entriesEq⟩ := List.mem_iff_getElem?.mp entriesMem
  obtain ⟨offset, rowEq⟩ := List.mem_iff_getElem?.mp rowMem
  obtain ⟨resultsBelow, _⟩ := List.getElem?_eq_some_iff.mp entriesEq
  have below : index < batches.size := by
    rw [lengths, Array.length_toList] at resultsBelow
    exact resultsBelow
  have batchEq : batches.toList[index]? = some batches[index] := by
    rw [Array.getElem?_toList]
    exact Array.getElem?_eq_getElem below
  have evaluated := related index batches[index] entries batchEq entriesEq
  obtain ⟨positive, collated, batchRows, collation, evaluation, rfl⟩ :=
    evaluateEmittedBatch_ok evaluated
  have offsetBelow : offset < batches[index].size := by
    obtain ⟨zipBelow, _⟩ := List.getElem?_eq_some_iff.mp rowEq
    rw [List.length_zip, Array.length_toList, Array.size_map, List.length_ofFn,
      Nat.min_self] at zipBelow
    exact zipBelow
  obtain ⟨row, rfl⟩ : ∃ row : Fin batches[index].size, row.val = offset :=
    ⟨⟨offset, offsetBelow⟩, rfl⟩
  have combined :=
    (zip_getElem? (batches[index].map Prod.fst) batchRows Array.size_map row).symm.trans rowEq
  obtain ⟨positionEq, rowValueEq⟩ := Prod.mk.inj (Option.some.inj combined)
  rw [Array.getElem_map] at positionEq
  obtain ⟨emittedPosition, emitted⟩ :=
    indexed_batches_getElem batched index row.val below row.isLt
  rw [emitted] at positionEq
  have positionVal : index * batchSize + row.val = position.val := congrArg Fin.val positionEq
  have sameSample : stream.get ⟨index * batchSize + row.val, emittedPosition⟩ =
      stream.get position :=
    congrArg stream.get (Fin.ext positionVal)
  obtain ⟨_, _, _, _, imageEq, targetEq⟩ :=
    emitted_image_rows batched index below collation row
  refine ⟨index, below, row, positive, collated, batchRows, positionVal, collation, evaluation,
    rowValueEq.symm, ?_, ?_⟩
  · exact (unstack_classifierImages (classifierInput collated) row).trans
      (congrArg classifierImage
        (imageEq.trans (congrArg TorchLean.Sample.Supervised.input sameSample)))
  · exact targetEq.trans (congrArg TorchLean.Sample.Supervised.target sameSample)

/-- **Failures after batching.** Once batching succeeds, every failure of the complete rows
is an evaluator failure of one emitted batch, reported with that batch's index and the
evaluator's original failure. Collation at the batch's actual length succeeded, and every
earlier batch was evaluated successfully. Empty-batch, collation and placement failures do
not occur. -/
theorem completeRows_error {batches : Array (Array (Fin stream.size × ImageSample τ))}
    {failure : RowsFailure}
    (batched : SampleStream.batches name batchSize (indexed stream) = .ok batches)
    (failed : completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint =
      .error failure) :
    ∃ (index : Nat) (below : index < batches.size) (positive : 0 < batches[index].size)
      (collated : TorchLean.Sample.Batch Binary32 batches[index].size imageShape τ)
      (evalFailure : ModernClassifierEvaluation.EvaluationFailure),
      collateIndexed batches[index].size batches[index] =
        .ok (batches[index].map Prod.fst, collated) ∧
      ModernClassifierEvaluation.evaluateBatch batches[index].size positive cfg
          (ModernClassifierStateTransport.transport batches[index].size positive checkpoint)
          (classifierImages (classifierInput collated)) = .error evalFailure ∧
      failure = .evaluation index evalFailure ∧
      ∀ (earlier : Nat) (before : earlier < index),
        ∃ entries, evaluateEmittedBatch cfg sourceBatch sourcePositive checkpoint earlier
          (batches[earlier]'(Nat.lt_trans before below)) = .ok entries := by
  unfold completeRows at failed
  rw [batched, ok_mapError, ok_bind] at failed
  rcases bind_eq_error failed with traversalFailed | ⟨results, traversal, assembled⟩
  · obtain ⟨index, batch, batchEq, batchFailed, before⟩ :=
      evaluateEmittedFrom_error batches.toList 0 failure traversalFailed
    rw [Array.getElem?_toList] at batchEq
    obtain ⟨below, batchIs⟩ := Array.getElem?_eq_some_iff.mp batchEq
    subst batchIs
    have positive : 0 < batches[index].size := (batches_batch_size batched index below).1
    obtain ⟨collated, evalFailure, collation, evaluation, failureEq⟩ :=
      evaluateEmittedBatch_error positive batchFailed
    refine ⟨index, below, positive, collated, evalFailure, collation, evaluation, ?_, ?_⟩
    · rw [Nat.zero_add] at failureEq
      exact failureEq
    · intro earlier earlierBelow
      have earlierEq : batches.toList[earlier]? =
          some (batches[earlier]'(Nat.lt_trans earlierBelow below)) := by
        rw [Array.getElem?_toList]
        exact Array.getElem?_eq_getElem (Nat.lt_trans earlierBelow below)
      obtain ⟨entries, entriesEq⟩ := before earlier _ earlierBelow earlierEq
      rw [Nat.zero_add] at entriesEq
      exact ⟨entries, entriesEq⟩
  · rw [assembleRows_of_placed (traversal_placed batched traversal)] at assembled
    cases assembled

/-- **No failing batch is discarded.** If the designated evaluation of an emitted batch
fails, there are no complete rows. -/
theorem completeRows_failed_batch {batches : Array (Array (Fin stream.size × ImageSample τ))}
    (batched : SampleStream.batches name batchSize (indexed stream) = .ok batches)
    (index : Nat) (below : index < batches.size) (positive : 0 < batches[index].size)
    {collated : TorchLean.Sample.Batch Binary32 batches[index].size imageShape τ}
    (collation : collateIndexed batches[index].size batches[index] =
      .ok (batches[index].map Prod.fst, collated))
    {evalFailure : ModernClassifierEvaluation.EvaluationFailure}
    (failed : ModernClassifierEvaluation.evaluateBatch batches[index].size positive cfg
        (ModernClassifierStateTransport.transport batches[index].size positive checkpoint)
        (classifierImages (classifierInput collated)) = .error evalFailure)
    (rows : Fin stream.size → ModernTop1.ScoreRow) :
    completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint ≠ .ok rows := by
  intro success
  obtain ⟨_, _, _, collation', evaluation, _⟩ := completeRows_batch batched success index below
  rw [collation] at collation'
  cases collation'
  rw [failed] at evaluation
  cases evaluation

end Complete

/-! ### The measurement -/

section Measurement

variable {τ : Spec.Shape} {cfg : ModernShakeClassifier.ClassifierConfig}
  {sourceBatch : Nat} {sourcePositive : 0 < sourceBatch}
  {checkpoint : TorchLean.TensorPack Binary32
    (ModernShakeClassifier.classifierShapes sourceBatch sourcePositive cfg)}
  {name : String} {batchSize : Nat} {stream : SampleStream (ImageSample τ)}
  {s : AdamW.EvaluationSet stream.size 10}

/-- A successful checkpoint evaluation is the existing `cellEvaluation` of the complete
rows. -/
theorem checkpointEvaluation_ok {result : ModernTop1.Evaluation stream.size}
    (success : checkpointEvaluation name batchSize stream s cfg sourceBatch sourcePositive
      checkpoint = .ok result) :
    ∃ rows : Fin stream.size → ModernTop1.ScoreRow,
      completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint = .ok rows ∧
      ModernMeasurementCollection.cellEvaluation s rows = .ok result := by
  unfold checkpointEvaluation at success
  obtain ⟨rows, complete, evaluated⟩ := mapError_bind_eq_ok success
  exact ⟨rows, complete, mapError_eq_ok evaluated⟩

/-- **The rate.** The error fraction of a successful checkpoint evaluation is exactly the
saved final Top-1 rate of its predictions on the supplied evaluation set. -/
theorem checkpointEvaluation_rate {result : ModernTop1.Evaluation stream.size}
    (success : checkpointEvaluation name batchSize stream s cfg sourceBatch sourcePositive
      checkpoint = .ok result) :
    AdamW.Execution.Top1FinalMeasurement.rate s result.prediction =
      ModernTop1.errorFraction result := by
  obtain ⟨rows, _, evaluated⟩ := checkpointEvaluation_ok success
  exact ModernMeasurementCollection.cellEvaluation_rate s rows result evaluated

/-- A successful checkpoint evaluation uses the evaluation set's own targets, predicts the
Top-1 class of every complete row, and has the saved final Top-1 rate. -/
theorem checkpointEvaluation_spec {result : ModernTop1.Evaluation stream.size}
    (success : checkpointEvaluation name batchSize stream s cfg sourceBatch sourcePositive
      checkpoint = .ok result) :
    ∃ rows : Fin stream.size → ModernTop1.ScoreRow,
      completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint = .ok rows ∧
      ModernMeasurementCollection.cellEvaluation s rows = .ok result ∧
      result.target = s.target ∧
      (∀ position, ModernTop1.rowTop1 (rows position) = .ok (result.prediction position)) ∧
      AdamW.Execution.Top1FinalMeasurement.rate s result.prediction =
        ModernTop1.errorFraction result := by
  obtain ⟨rows, complete, evaluated⟩ := checkpointEvaluation_ok success
  obtain ⟨_, target, selected⟩ :=
    ModernMeasurementCollection.cellEvaluation_success s rows result evaluated
  exact ⟨rows, complete, evaluated, target, selected,
    ModernMeasurementCollection.cellEvaluation_rate s rows result evaluated⟩

/-- A failed checkpoint evaluation is a failure of the complete rows or the original
row-level failure of `cellEvaluation` on the complete rows. -/
theorem checkpointEvaluation_error {failure : MeasurementFailure stream.size}
    (failed : checkpointEvaluation name batchSize stream s cfg sourceBatch sourcePositive
      checkpoint = .error failure) :
    (∃ rowsFailure, completeRows name batchSize stream cfg sourceBatch sourcePositive
        checkpoint = .error rowsFailure ∧ failure = .rows rowsFailure) ∨
      ∃ (rows : Fin stream.size → ModernTop1.ScoreRow)
        (rowFailure : ModernTop1.EvaluationError stream.size),
        completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint =
          .ok rows ∧
        ModernMeasurementCollection.cellEvaluation s rows = .error rowFailure ∧
        failure = .row rowFailure := by
  unfold checkpointEvaluation at failed
  rcases mapError_bind_eq_error failed with
    ⟨rowsFailure, complete, rfl⟩ | ⟨rows, complete, evaluated⟩
  · exact Or.inl ⟨rowsFailure, complete, rfl⟩
  · obtain ⟨rowFailure, evaluation, rfl⟩ := mapError_eq_error evaluated
    exact Or.inr ⟨rows, rowFailure, complete, evaluation, rfl⟩

/-- **No rejected row is discarded.** If a complete row has no Top-1 class, the checkpoint
evaluation does not succeed. -/
theorem checkpointEvaluation_row_rejected {rows : Fin stream.size → ModernTop1.ScoreRow}
    (complete : completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint =
      .ok rows)
    (position : Fin stream.size) {reason : ModernTop1.RowError}
    (rejected : ModernTop1.rowTop1 (rows position) = .error reason)
    (result : ModernTop1.Evaluation stream.size) :
    checkpointEvaluation name batchSize stream s cfg sourceBatch sourcePositive checkpoint ≠
      .ok result := by
  intro success
  obtain ⟨_, complete', evaluated⟩ := checkpointEvaluation_ok success
  rw [complete] at complete'
  cases complete'
  have selected :=
    (ModernMeasurementCollection.cellEvaluation_success s _ result evaluated).2.2 position
  rw [rejected] at selected
  cases selected

/-- A `nonfinite` complete row makes the checkpoint evaluation fail. -/
theorem checkpointEvaluation_nonfinite {rows : Fin stream.size → ModernTop1.ScoreRow}
    (complete : completeRows name batchSize stream cfg sourceBatch sourcePositive checkpoint =
      .ok rows)
    (position : Fin stream.size) (nonfinite : rows position = .nonfinite)
    (result : ModernTop1.Evaluation stream.size) :
    checkpointEvaluation name batchSize stream s cfg sourceBatch sourcePositive checkpoint ≠
      .ok result :=
  checkpointEvaluation_row_rejected complete position (reason := .nonfinite)
    (by rw [nonfinite] <;> rfl) result

/-- **The test error.** A successful test error is the saved final Top-1 rate of the
predictions of the checkpoint evaluation. -/
theorem testError_ok {value : ℚ}
    (success : testError name batchSize stream s cfg sourceBatch sourcePositive checkpoint =
      .ok value) :
    ∃ result : ModernTop1.Evaluation stream.size,
      checkpointEvaluation name batchSize stream s cfg sourceBatch sourcePositive checkpoint =
        .ok result ∧
      value = AdamW.Execution.Top1FinalMeasurement.rate s result.prediction := by
  unfold testError at success
  obtain ⟨result, evaluated, rfl⟩ := map_eq_ok success
  exact ⟨result, evaluated, (checkpointEvaluation_rate evaluated).symm⟩

end Measurement

end ModernClassifierMeasurement
