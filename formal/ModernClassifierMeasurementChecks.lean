import ModernClassifierMeasurement

/-!
Checks for `ModernClassifierMeasurement`.

**Fixture.** Five supplied image samples with maximum batch size two. The library emits
two full batches and a shorter final batch. Positions 0, 2 and 4 hold the same sample
(`repeated_samples_check`). Targets are one-entry tensors; the measurement does not read
them. In every composition check the classifier configuration and the checkpoint are
arbitrary variables. No configuration, checkpoint, score table or classifier output is
supplied, and the classifier is never run.

**Kernel checks.** These are `decide +kernel` checks on closed terms, with no premise.
They evaluate the actual definitions and compare only positions, row-status tags or
failure flags. No tensor is computed.

- Placement (`assembleRows`):
  - positions in order are accepted, and each row stays at its own position;
  - equal rows are kept separately;
  - permuted, repeated, missing, extra and absent positions are rejected with the
    retained positions.
- Library batching of the indexed fixture gives positions `[0, 1]`, `[2, 3]` and `[4]`.
- Collation at each emitted batch's actual length, the length requested by
  `evaluateEmittedBatch`, keeps these positions. Collation at the configured maximum fails
  for the final batch.

**Symbolic checks without premises.** These are equations and an outcome characterization
about the actual composition, for every configuration and checkpoint:

- a zero maximum batch size and an empty stream are rejected with the library messages;
- an empty batch is rejected with its index;
- the traversal's returned failure is independent of the remaining batches;
- the complete rows of the fixture either exist, or fail with the evaluator failure of one
  of the three emitted batches, reported with that batch's index (`outcome_check`). This
  statement does not say which outcome occurs.

**Symbolic checks with hypothetical premises.** Each such premise is a named hypothesis of
the statement and is not established here:

- `success`: complete rows, or a test error, exist;
- the premise of `failed_tail_check`: the evaluator fails on the final batch;
- `nonfinite`: a complete row is `nonfinite`.

These checks state what such an outcome would entail. They are not evidence that the
outcome occurs, and they hold vacuously if it never does. Facts about batching and
collation that are true of the fixture are proved inside the checks, not assumed.

- Every position `p` comes from emitted batch `p / 2`, at row `p % 2`. That batch has the
  same configuration and the transported checkpoint; its converted image row is the
  converted image of sample `p`, and its target row is sample `p`'s target.
- The final batch has length one, is collated and evaluated at length one, and holds
  position 4.
- The equal samples at positions 0, 2 and 4 are row 0 of batches 0, 1 and 2.
- Every evaluated batch receives the transport of the one checkpoint. At every state
  position this transport holds the checkpoint's tensor.
- The traversal's retained positions are `0, 1, 2, 3, 4`, in order.
- A failing final batch leaves no complete rows, and a `nonfinite` row makes the
  measurement fail.
- The test error is exactly `Top1FinalMeasurement.rate` of the predictions, compared with
  the targets of the supplied evaluation set.

**Not established.**

- Label association: that an evaluation set's targets or identifiers describe the
  fixture's samples.
- Checkpoint provenance or selection.
- Success of the classifier on any input.
- Agreement with native or historical execution.
-/

namespace ModernClassifierMeasurementChecks

open TorchLean.Data
open ModernEvaluationBatchCoverage ModernEvaluationCollation ModernClassifierMeasurement
open ModernClassifierEvaluation (Binary32)

/-! ### Fixture -/

/-- The image at even positions: every coordinate is the binary32 word `0x3F000000`. -/
private def evenImage : TorchLean.Tensor Binary32 imageShape :=
  TorchLean.Tensor.full imageShape ModernClassifierEvaluation.binary32Half

/-- The image at odd positions: every coordinate is the binary32 word zero. -/
private def oddImage : TorchLean.Tensor Binary32 imageShape :=
  TorchLean.Tensor.full imageShape (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0)

/-- A one-entry target tensor. Targets are collated, but no check reads their values. -/
private def oneTarget : TorchLean.Tensor Binary32 [1] :=
  TorchLean.Tensor.full [1] ModernClassifierEvaluation.binary32Half

/-- Sample `k`: the even image at even positions and the odd image at odd positions. -/
private def sampleAt (k : Fin 5) : ImageSample [1] :=
  if k.val % 2 = 0 then { input := evenImage, target := oneTarget }
  else { input := oddImage, target := oneTarget }

/-- Five supplied samples. -/
private def fiveImages : SampleStream (ImageSample [1]) :=
  SampleStream.fromFunction 5 sampleAt

/-- No samples. -/
private def noImages : SampleStream (ImageSample [1]) :=
  SampleStream.fromFunction 0 fun position => position.elim0

/-! ### Projections compared by the kernel checks -/

/-- Row status tags: missing 0, nonfinite 1, failed computation 2, exact tensor 3, score
array 4. -/
private def rowTag : ModernTop1.ScoreRow → Nat
  | .missing => 0
  | .nonfinite => 1
  | .computationFailed _ => 2
  | .tensor _ => 3
  | .scores _ => 4

/-- Placed rows as tags in position order, or the placement failure. -/
private def placedTags {size : Nat} :
    Except RowsFailure (Fin size → ModernTop1.ScoreRow) → Sum RowsFailure (List Nat)
  | .ok rows => .inr ((List.finRange size).map fun position => rowTag (rows position))
  | .error failure => .inl failure

/-- Retained positions of every emitted batch, or `none` for a batching failure. -/
private def emittedPositions {n : Nat} {β : Type} :
    Except String (Array (Array (Fin n × β))) → Option (List (List Nat))
  | .ok batches =>
      some (batches.toList.map fun batch => batch.toList.map fun entry => entry.1.val)
  | .error _ => none

/-- Positions retained by an indexed collation, or `none` for a failure. -/
private def retained {size : Nat} {γ : Type} :
    Except String (Array (Fin size) × γ) → Option (List Nat)
  | .ok (positions, _) => some (positions.toList.map Fin.val)
  | .error _ => none

/-- Whether a result is a failure. -/
private def isFailure {γ : Type} : Except String γ → Bool
  | .error _ => true
  | .ok _ => false

/-- For each emitted batch of the fixture: the positions retained by collation at the
batch's actual length, and whether collation at the configured maximum two fails. -/
private def collationOutcomes : List (Option (List Nat) × Bool) :=
  match SampleStream.batches "eval" 2 (indexed fiveImages) with
  | .ok batches =>
      batches.toList.map fun batch =>
        (retained (collateIndexed batch.size batch), isFailure (collateIndexed 2 batch))
  | .error _ => []

/-! ### Kernel checks of placement (no premise) -/

/-- Positions `0, 1, 2` in order are accepted. Each row stays at its own position,
including the `nonfinite` row and the failed computation. -/
theorem placement_in_order_check :
    placedTags (assembleRows
      ([(0, .missing), (1, .nonfinite), (2, .computationFailed "row")] :
        List (Fin 3 × ModernTop1.ScoreRow))) = .inr [0, 1, 2] := by
  decide +kernel

/-- Equal rows at different positions are kept separately. -/
theorem placement_equal_rows_check :
    placedTags (assembleRows
      ([(0, .nonfinite), (1, .nonfinite), (2, .missing)] :
        List (Fin 3 × ModernTop1.ScoreRow))) = .inr [1, 1, 0] := by
  decide +kernel

/-- Permuted positions of the right length are rejected, not reordered. -/
theorem placement_permuted_check :
    placedTags (assembleRows
      ([(1, .missing), (0, .nonfinite), (2, .missing)] :
        List (Fin 3 × ModernTop1.ScoreRow))) = .inl (.placement [1, 0, 2]) := by
  decide +kernel

/-- A repeated position with the right length is rejected; equal length alone is not
accepted. -/
theorem placement_repeated_check :
    placedTags (assembleRows
      ([(0, .missing), (0, .nonfinite), (2, .missing)] :
        List (Fin 3 × ModernTop1.ScoreRow))) = .inl (.placement [0, 0, 2]) := by
  decide +kernel

/-- A missing position is rejected; no default row is supplied. -/
theorem placement_missing_check :
    placedTags (assembleRows
      ([(0, .missing), (2, .missing)] : List (Fin 3 × ModernTop1.ScoreRow))) =
      .inl (.placement [0, 2]) := by
  decide +kernel

/-- An extra entry is rejected; no entry is discarded. -/
theorem placement_extra_check :
    placedTags (assembleRows
      ([(0, .missing), (1, .missing), (2, .missing), (2, .nonfinite)] :
        List (Fin 3 × ModernTop1.ScoreRow))) = .inl (.placement [0, 1, 2, 2]) := by
  decide +kernel

/-- No entries for three positions is rejected. -/
theorem placement_absent_check :
    placedTags (assembleRows ([] : List (Fin 3 × ModernTop1.ScoreRow))) =
      .inl (.placement []) := by
  decide +kernel

/-! ### Kernel checks of the fixture's batching and collation (no premise) -/

/-- The library emits the indexed fixture as `[0, 1]`, `[2, 3]` and `[4]`: two full
batches and a shorter final batch, which is present. -/
theorem five_emitted_positions_check :
    emittedPositions (SampleStream.batches "eval" 2 (indexed fiveImages)) =
      some [[0, 1], [2, 3], [4]] := by
  decide +kernel

/-- Collation at each emitted batch's actual length keeps its positions. At the
configured maximum two, collation succeeds for the full batches and fails for the final
batch. -/
theorem five_collation_check :
    collationOutcomes = [(some [0, 1], false), (some [2, 3], false), (some [4], true)] := by
  decide +kernel

/-- The fixture's positions, in order. -/
theorem five_positions_check :
    (List.finRange fiveImages.size).map Fin.val = [0, 1, 2, 3, 4] := by
  decide +kernel

/-! ### Fixture facts -/

/-- The fixture has five samples. -/
theorem five_size_check : fiveImages.size = 5 :=
  rfl

/-- Positions 0, 2 and 4 hold the same sample. -/
theorem repeated_samples_check :
    fiveImages.get ⟨0, by decide⟩ = fiveImages.get ⟨2, by decide⟩ ∧
      fiveImages.get ⟨2, by decide⟩ = fiveImages.get ⟨4, by decide⟩ :=
  ⟨rfl, rfl⟩

/-! ### Batching of the fixture, from the general theorems -/

/-- The library batching of the indexed fixture succeeds. -/
private theorem five_batched :
    ∃ batches : Array (Array (Fin fiveImages.size × ImageSample [1])),
      SampleStream.batches "eval" 2 (indexed fiveImages) = .ok batches :=
  (batches_success_iff "eval" 2 (indexed fiveImages)).mpr ⟨by decide, (by show 0 < 5; decide)⟩

/-- Three batches are emitted. -/
private theorem five_count {batches : Array (Array (Fin fiveImages.size × ImageSample [1]))}
    (batched : SampleStream.batches "eval" 2 (indexed fiveImages) = .ok batches) :
    batches.size = 3 := by
  rw [batches_count batched] <;> first | rfl | decide

/-- The final batch has actual length one: a second row would need global position
`2 * 2 + 1 < 5`. -/
private theorem five_final_length
    {batches : Array (Array (Fin fiveImages.size × ImageSample [1]))}
    (batched : SampleStream.batches "eval" 2 (indexed fiveImages) = .ok batches)
    (below : 2 < batches.size) : batches[2].size = 1 := by
  obtain ⟨positive, _, collated, collation⟩ := emitted_batch_collation batched 2 below
  rcases Nat.lt_or_ge 1 batches[2].size with long | short
  · obtain ⟨position, _⟩ := emitted_batch_rows batched 2 below collation ⟨1, long⟩
    exact absurd position (by show ¬ (2 * 2 + 1 < 5); decide)
  · omega

section Composition

variable (cfg : ModernShakeClassifier.ClassifierConfig) (sourceBatch : Nat)
  (sourcePositive : 0 < sourceBatch)
  (checkpoint : TorchLean.TensorPack Binary32
    (ModernShakeClassifier.classifierShapes sourceBatch sourcePositive cfg))

/-! ### Symbolic checks without premises -/

/-- A zero maximum batch size is rejected with the library message; no batch is collated
or evaluated. -/
theorem zero_batch_size_check (name : String) :
    completeRows name 0 fiveImages cfg sourceBatch sourcePositive checkpoint =
      .error (.batching s!"{name}: batchSize must be > 0") :=
  completeRows_zero

/-- An empty stream is rejected with the library message. -/
theorem empty_stream_check (name : String) :
    completeRows name 2 noImages cfg sourceBatch sourcePositive checkpoint =
      .error (.batching s!"{name}: empty sample stream") :=
  completeRows_empty (by decide) rfl

/-- An empty batch is rejected with its index; the classifier is not reached. -/
theorem empty_batch_check :
    evaluateEmittedBatch cfg sourceBatch sourcePositive checkpoint 7
      (#[] : Array (Fin fiveImages.size × ImageSample [1])) = .error (.emptyBatch 7) :=
  evaluateEmittedBatch_empty 7

/-- The traversal returns the first failure with that batch's index, independently of
`rest`. This equation makes no assertion about physical execution counts. Emitted batches
are never empty; the empty first batch here only exercises the traversal. -/
theorem first_failure_check (rest : List (Array (Fin fiveImages.size × ImageSample [1]))) :
    evaluateEmittedFrom cfg sourceBatch sourcePositive checkpoint 3 (#[] :: rest) =
      .error (.emptyBatch 3) := by
  rw [evaluateEmittedFrom_cons, evaluateEmittedBatch_empty,
    ModernClassifierMeasurement.error_bind]

/-- **No premise.** The complete rows of the fixture either exist, or fail with
`.evaluation index evalFailure` for one of the three emitted batches. Here `evalFailure`
is the designated evaluator's own failure on that batch, collated at its actual length and
evaluated with the transported checkpoint. Which outcome occurs is not determined here. -/
theorem outcome_check :
    (∃ rows : Fin fiveImages.size → ModernTop1.ScoreRow,
        completeRows "eval" 2 fiveImages cfg sourceBatch sourcePositive checkpoint =
          .ok rows) ∨
      ∃ batches : Array (Array (Fin fiveImages.size × ImageSample [1])),
        SampleStream.batches "eval" 2 (indexed fiveImages) = .ok batches ∧
        ∃ (index : Nat) (below : index < batches.size) (positive : 0 < batches[index].size)
          (collated : TorchLean.Sample.Batch Binary32 batches[index].size imageShape [1])
          (evalFailure : ModernClassifierEvaluation.EvaluationFailure),
          index < 3 ∧
          collateIndexed batches[index].size batches[index] =
            .ok (batches[index].map Prod.fst, collated) ∧
          ModernClassifierEvaluation.evaluateBatch batches[index].size positive cfg
              (ModernClassifierStateTransport.transport batches[index].size positive
                checkpoint)
              (classifierImages (classifierInput collated)) = .error evalFailure ∧
          completeRows "eval" 2 fiveImages cfg sourceBatch sourcePositive checkpoint =
            .error (.evaluation index evalFailure) := by
  obtain ⟨batches, batched⟩ := five_batched
  have split : (∃ rows : Fin fiveImages.size → ModernTop1.ScoreRow,
        completeRows "eval" 2 fiveImages cfg sourceBatch sourcePositive checkpoint =
          .ok rows) ∨
      ∃ failure : RowsFailure,
        completeRows "eval" 2 fiveImages cfg sourceBatch sourcePositive checkpoint =
          .error failure := by
    cases completeRows "eval" 2 fiveImages cfg sourceBatch sourcePositive checkpoint with
    | ok rows => exact Or.inl ⟨rows, rfl⟩
    | error failure => exact Or.inr ⟨failure, rfl⟩
  rcases split with succeeded | ⟨failure, failedRows⟩
  · exact Or.inl succeeded
  · obtain ⟨index, below, positive, collated, evalFailure, collation, evaluation, failureEq,
      _⟩ := completeRows_error batched failedRows
    have counted := five_count batched
    refine Or.inr ⟨batches, batched, index, below, positive, collated, evalFailure,
      by omega, collation, evaluation, ?_⟩
    rw [failedRows, failureEq]

/-! ### Symbolic checks with hypothetical premises -/

/-- **Hypothetical premise `success`**: complete rows exist. This is not established
here. Under it, every position `p` comes from emitted batch `p / 2`, at batch row `p % 2`.
That batch was collated at its actual length and evaluated with the same configuration and
the transported checkpoint. The batch row's converted image is the converted image of
sample `p`, and its target row is sample `p`'s target. -/
theorem position_correspondence_check (rows : Fin fiveImages.size → ModernTop1.ScoreRow)
    (success : completeRows "eval" 2 fiveImages cfg sourceBatch sourcePositive checkpoint =
      .ok rows)
    (position : Fin fiveImages.size) :
    ∃ batches : Array (Array (Fin fiveImages.size × ImageSample [1])),
      SampleStream.batches "eval" 2 (indexed fiveImages) = .ok batches ∧
      ∃ (index : Nat) (below : index < batches.size) (row : Fin batches[index].size)
        (positive : 0 < batches[index].size)
        (collated : TorchLean.Sample.Batch Binary32 batches[index].size imageShape [1])
        (batchRows : Fin batches[index].size → ModernTop1.ScoreRow),
        index = position.val / 2 ∧ row.val = position.val % 2 ∧
        collateIndexed batches[index].size batches[index] =
          .ok (batches[index].map Prod.fst, collated) ∧
        ModernClassifierEvaluation.evaluateBatch batches[index].size positive cfg
            (ModernClassifierStateTransport.transport batches[index].size positive checkpoint)
            (classifierImages (classifierInput collated)) = .ok batchRows ∧
        rows position = batchRows row ∧
        TorchLean.Tensor.unstack (classifierImages (classifierInput collated)) row =
          classifierImage (fiveImages.get position).input ∧
        TorchLean.Tensor.unstack collated.target row = (fiveImages.get position).target := by
  obtain ⟨batches, batched⟩ := five_batched
  obtain ⟨index, below, row, positive, collated, batchRows, positionVal, collation,
    evaluation, rowEq, imageEq, targetEq⟩ := completeRows_row batched success position
  have bounded := (batches_batch_size batched index below).2
  have rowBelow := row.isLt
  exact ⟨batches, batched, index, below, row, positive, collated, batchRows, by omega,
    by omega, collation, evaluation, rowEq, imageEq, targetEq⟩

/-- **Hypothetical premise `success`.** The final emitted batch has actual length one,
shorter than the maximum two. It was collated at length one and evaluated at that length
with the same configuration and the transported checkpoint. Its row 0 is the complete row
at position 4, and its converted image row is the converted image of sample 4. -/
theorem partial_tail_check (rows : Fin fiveImages.size → ModernTop1.ScoreRow)
    (success : completeRows "eval" 2 fiveImages cfg sourceBatch sourcePositive checkpoint =
      .ok rows) :
    ∃ batches : Array (Array (Fin fiveImages.size × ImageSample [1])),
      SampleStream.batches "eval" 2 (indexed fiveImages) = .ok batches ∧
      ∃ (below : 2 < batches.size) (positive : 0 < batches[2].size)
        (collated : TorchLean.Sample.Batch Binary32 batches[2].size imageShape [1])
        (batchRows : Fin batches[2].size → ModernTop1.ScoreRow),
        batches.size = 3 ∧ batches[2].size = 1 ∧
        collateIndexed batches[2].size batches[2] =
          .ok (batches[2].map Prod.fst, collated) ∧
        ModernClassifierEvaluation.evaluateBatch batches[2].size positive cfg
            (ModernClassifierStateTransport.transport batches[2].size positive checkpoint)
            (classifierImages (classifierInput collated)) = .ok batchRows ∧
        rows ⟨4, by decide⟩ = batchRows ⟨0, positive⟩ ∧
        TorchLean.Tensor.unstack (classifierImages (classifierInput collated)) ⟨0, positive⟩ =
          classifierImage (fiveImages.get ⟨4, by decide⟩).input := by
  obtain ⟨batches, batched⟩ := five_batched
  have counted := five_count batched
  have below : 2 < batches.size := by omega
  obtain ⟨positive, collated, batchRows, collation, evaluation, rowsOf⟩ :=
    completeRows_batch batched success 2 below
  obtain ⟨_, rowEq, imageEq, _⟩ := rowsOf ⟨0, positive⟩
  exact ⟨batches, batched, below, positive, collated, batchRows, counted,
    five_final_length batched below, collation, evaluation, rowEq, imageEq⟩

/-- **Hypothetical premise `success`.** The equal samples at positions 0, 2 and 4 are row 0
of emitted batches 0, 1 and 2 respectively. Each batch position is associated with the
designated evaluation using the same configuration and transported checkpoint, and each
row is kept at its own position. These are value equalities, not assertions of distinct
physical executions. All three converted image rows are the converted image of that one
sample. -/
theorem repeated_images_check (rows : Fin fiveImages.size → ModernTop1.ScoreRow)
    (success : completeRows "eval" 2 fiveImages cfg sourceBatch sourcePositive checkpoint =
      .ok rows) :
    ∃ batches : Array (Array (Fin fiveImages.size × ImageSample [1])),
      SampleStream.batches "eval" 2 (indexed fiveImages) = .ok batches ∧
      ∀ k : Nat, k < 3 →
        ∃ (below : k < batches.size) (positive : 0 < batches[k].size)
          (collated : TorchLean.Sample.Batch Binary32 batches[k].size imageShape [1])
          (batchRows : Fin batches[k].size → ModernTop1.ScoreRow),
          ModernClassifierEvaluation.evaluateBatch batches[k].size positive cfg
              (ModernClassifierStateTransport.transport batches[k].size positive checkpoint)
              (classifierImages (classifierInput collated)) = .ok batchRows ∧
          ∃ position : k * 2 + 0 < fiveImages.size,
            fiveImages.get ⟨k * 2 + 0, position⟩ = fiveImages.get ⟨0, by decide⟩ ∧
            rows ⟨k * 2 + 0, position⟩ = batchRows ⟨0, positive⟩ ∧
            TorchLean.Tensor.unstack (classifierImages (classifierInput collated))
                ⟨0, positive⟩ =
              classifierImage (fiveImages.get ⟨0, by decide⟩).input := by
  obtain ⟨batches, batched⟩ := five_batched
  have counted := five_count batched
  refine ⟨batches, batched, fun k bounded => ?_⟩
  have below : k < batches.size := by omega
  obtain ⟨positive, collated, batchRows, _, evaluation, rowsOf⟩ :=
    completeRows_batch batched success k below
  obtain ⟨position, rowEq, imageEq, _⟩ := rowsOf ⟨0, positive⟩
  have sameSample :
      fiveImages.get ⟨k * 2 + 0, position⟩ = fiveImages.get ⟨0, by decide⟩ := by
    have atIndex : ∀ (j : Nat) (inside : j < fiveImages.size), k * 2 + 0 = j →
        fiveImages.get ⟨k * 2 + 0, position⟩ = fiveImages.get ⟨j, inside⟩ :=
      fun j inside equal =>
        congrArg fiveImages.get
          (Fin.ext equal : (⟨k * 2 + 0, position⟩ : Fin fiveImages.size) = ⟨j, inside⟩)
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with atZero | atOne | atTwo
    · exact atIndex 0 (by decide) (by omega)
    · exact (atIndex 2 (by decide) (by omega)).trans repeated_samples_check.1.symm
    · exact (atIndex 4 (by decide) (by omega)).trans
        (repeated_samples_check.1.trans repeated_samples_check.2).symm
  exact ⟨below, positive, collated, batchRows, evaluation, position, sameSample, rowEq,
    imageEq.trans
      (congrArg (fun sample : ImageSample [1] => classifierImage sample.input) sameSample)⟩

/-- **Hypothetical premise `success`.** Every emitted batch was evaluated with the same
configuration and with the transport of the one supplied checkpoint to that batch's
actual length. At every position of the batch-free state list, the state given to that
batch holds the checkpoint's tensor. -/
theorem one_checkpoint_check (rows : Fin fiveImages.size → ModernTop1.ScoreRow)
    (success : completeRows "eval" 2 fiveImages cfg sourceBatch sourcePositive checkpoint =
      .ok rows) :
    ∃ batches : Array (Array (Fin fiveImages.size × ImageSample [1])),
      SampleStream.batches "eval" 2 (indexed fiveImages) = .ok batches ∧
      ∀ (index : Nat) (below : index < batches.size),
        ∃ (positive : 0 < batches[index].size)
          (collated : TorchLean.Sample.Batch Binary32 batches[index].size imageShape [1])
          (batchRows : Fin batches[index].size → ModernTop1.ScoreRow),
          ModernClassifierEvaluation.evaluateBatch batches[index].size positive cfg
              (ModernClassifierStateTransport.transport batches[index].size positive
                checkpoint)
              (classifierImages (classifierInput collated)) = .ok batchRows ∧
          ∀ (shape : Spec.Shape)
            (stateIndex : Proofs.Idx ModernClassifierStateTransport.batchFreeShapes shape),
            Proofs.getIdx
                (ModernClassifierStateTransport.transport batches[index].size positive
                  checkpoint)
                (ModernClassifierStateTransport.stateIdx batches[index].size positive cfg
                  stateIndex) =
              Proofs.getIdx checkpoint
                (ModernClassifierStateTransport.stateIdx sourceBatch sourcePositive cfg
                  stateIndex) := by
  obtain ⟨batches, batched⟩ := five_batched
  refine ⟨batches, batched, fun index below => ?_⟩
  obtain ⟨positive, collated, batchRows, _, evaluation, _⟩ :=
    completeRows_batch batched success index below
  exact ⟨positive, collated, batchRows, evaluation, fun _ stateIndex =>
    ModernClassifierStateTransport.getIdx_transport_stateIdx _ positive checkpoint
      stateIndex⟩

/-- **Hypothetical premise `success`.** The traversal keeps three results, one per emitted
batch. Its retained positions are `0, 1, 2, 3, 4`, in order, and position `t` of the
concatenation is `t` with the complete row at `t`. -/
theorem coverage_check (rows : Fin fiveImages.size → ModernTop1.ScoreRow)
    (success : completeRows "eval" 2 fiveImages cfg sourceBatch sourcePositive checkpoint =
      .ok rows) :
    ∃ (batches : Array (Array (Fin fiveImages.size × ImageSample [1])))
      (results : List (List (Fin fiveImages.size × ModernTop1.ScoreRow))),
      SampleStream.batches "eval" 2 (indexed fiveImages) = .ok batches ∧
      evaluateEmittedFrom cfg sourceBatch sourcePositive checkpoint 0 batches.toList =
        .ok results ∧
      results.length = 3 ∧
      (results.flatten.map Prod.fst).map Fin.val = [0, 1, 2, 3, 4] ∧
      ∀ position : Fin fiveImages.size,
        results.flatten[position.val]? = some (position, rows position) := by
  obtain ⟨batches, batched⟩ := five_batched
  obtain ⟨results, traversal, lengths, placed, located⟩ :=
    completeRows_entries batched success
  exact ⟨batches, results, batched, traversal, lengths.trans (five_count batched),
    (congrArg (List.map Fin.val) placed).trans five_positions_check, located⟩

/-- **Hypothetical premise: the evaluator fails on the final batch.** The batching and the
final batch's actual-length collation are proved here, not assumed. If the designated
evaluator then fails on that collated batch, there are no complete rows: the failing batch
is not discarded. -/
theorem failed_tail_check :
    ∃ batches : Array (Array (Fin fiveImages.size × ImageSample [1])),
      SampleStream.batches "eval" 2 (indexed fiveImages) = .ok batches ∧
      ∃ (below : 2 < batches.size) (positive : 0 < batches[2].size)
        (collated : TorchLean.Sample.Batch Binary32 batches[2].size imageShape [1]),
        collateIndexed batches[2].size batches[2] =
          .ok (batches[2].map Prod.fst, collated) ∧
        ∀ evalFailure : ModernClassifierEvaluation.EvaluationFailure,
          ModernClassifierEvaluation.evaluateBatch batches[2].size positive cfg
              (ModernClassifierStateTransport.transport batches[2].size positive checkpoint)
              (classifierImages (classifierInput collated)) = .error evalFailure →
          ∀ rows : Fin fiveImages.size → ModernTop1.ScoreRow,
            completeRows "eval" 2 fiveImages cfg sourceBatch sourcePositive checkpoint ≠
              .ok rows := by
  obtain ⟨batches, batched⟩ := five_batched
  have counted := five_count batched
  have below : 2 < batches.size := by omega
  obtain ⟨positive, _, collated, collation⟩ := emitted_batch_collation batched 2 below
  exact ⟨batches, batched, below, positive, collated, collation,
    fun _ failedEvaluation rows =>
      completeRows_failed_batch batched 2 below positive collation failedEvaluation rows⟩

/-- **Hypothetical premises `success` and `nonfinite`.** If the complete row at position 4,
row 0 of the final batch, is `nonfinite`, then the checkpoint evaluation does not succeed.
The row is neither dropped nor replaced. -/
theorem nonfinite_tail_check (s : AdamW.EvaluationSet fiveImages.size 10)
    (rows : Fin fiveImages.size → ModernTop1.ScoreRow)
    (success : completeRows "eval" 2 fiveImages cfg sourceBatch sourcePositive checkpoint =
      .ok rows)
    (nonfinite : rows ⟨4, by decide⟩ = .nonfinite)
    (result : ModernTop1.Evaluation fiveImages.size) :
    checkpointEvaluation "eval" 2 fiveImages s cfg sourceBatch sourcePositive checkpoint ≠
      .ok result :=
  checkpointEvaluation_nonfinite success ⟨4, by decide⟩ nonfinite result

/-- **Hypothetical premise `success`**: a test error is returned. The value is exactly
`Top1FinalMeasurement.rate` of the predictions, its denominator is the number of supplied
samples, and the targets compared are those of the supplied evaluation set. -/
theorem rate_check (s : AdamW.EvaluationSet fiveImages.size 10) {value : ℚ}
    (success : testError "eval" 2 fiveImages s cfg sourceBatch sourcePositive checkpoint =
      .ok value) :
    ∃ result : ModernTop1.Evaluation fiveImages.size,
      checkpointEvaluation "eval" 2 fiveImages s cfg sourceBatch sourcePositive checkpoint =
        .ok result ∧
      result.target = s.target ∧
      value = AdamW.Execution.Top1FinalMeasurement.rate s result.prediction ∧
      value = (AdamW.Execution.Top1FinalMeasurement.errorCount s result.prediction : ℚ) /
        fiveImages.size := by
  obtain ⟨result, evaluated, valueEq⟩ := testError_ok success
  obtain ⟨_, _, _, target, _, _⟩ := checkpointEvaluation_spec evaluated
  exact ⟨result, evaluated, target, valueEq, valueEq⟩

end Composition

end ModernClassifierMeasurementChecks
