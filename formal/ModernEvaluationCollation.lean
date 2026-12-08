import NN.API.Data.Loaders
import ModernEvaluationBatchCoverage

/-!
Collation of indexed evaluation batches by the pinned library operation
`TorchLean.Data.collate`.

**Collation.** `collate n batch` succeeds exactly when `batch.size = n`
(`collate_success_iff`). Its value is the library's own
`Internal.collateFn`, which stacks the inputs and the targets of `batch` along a
new leading axis in array order (`collate_eq_ok`). Any other requested length
returns the library's message `collate: expected batch size n, got m`,
unchanged (`collate_eq_error`). The library does not reject an empty array at
length zero. The positive length of an evaluation batch comes from
`ModernEvaluationBatchCoverage.batches_batch_size`, not from collation. Row `i`
of the collated input and row `i` of the collated target, selected with
`Tensor.unstack`, are the input and target of array entry `i` (`collate_rows`).
This uses the library theorem `Tensor.unstack_stackLeading`.

**Indexed batches.** `collateIndexed` keeps the original positions of an
indexed batch separately, in batch order, and passes the sample projection
unchanged to `collate`. Each collated row and its saved position come from the
same batch entry (`collateIndexed_rows`). No property of the sample values is
used, so equal samples at different positions keep their own positions.

**Emitted batches.** Take a batch emitted by `SampleStream.batches` from
`ModernEvaluationBatchCoverage.indexed stream`. Its actual length is positive
and at most the maximum size, and collation at that length succeeds
(`emitted_batch_collation`). Row `i` of batch `b` is the stream sample at global
position `b * batchSize + i`, and that position is saved
(`emitted_batch_rows`). This includes a shorter final batch, whose actual
length differs from the configured maximum; requesting the configured maximum
for it returns the library failure (`collateIndexed_eq_error`). For images of
shape `[3, 32, 32]`, the collated input has shape
`[actualLength, 3, 32, 32]` (`classifierInput`, `emitted_image_rows`). The
designated classifier writes this shape using `inputShape` and `size32`.
Converting to that consumed type and transporting the row equalities across
the conversion remain application-integration obligations. These statements
cover the non-dropping, actual-length route, not `Data.Loader.nextEpoch` or
`Data.collateStream`, whose fixed-size routes omit the partial final batch.

**Native execution boundary.** The library's `Tensor.stackLeading` reaches
the reference `Rep.stack`, whose compiled implementation is replaced by
`stackFast` through `implemented_by`. The row-preservation proofs here concern
the reference definition; they do not establish agreement of that optimized
implementation. A native execution interpretation must retain the explicit
primitive stacking contract and its trust status.

**Not established.** Raw dataset decoding and contents, preprocessing, any
interpretation of targets as class labels or one-hot encodings, checkpoint
selection or provenance, classifier execution and score aggregation. The typed
stream is supplied; nothing here identifies it with actual dataset bytes or a
historical execution.
-/

namespace ModernEvaluationCollation

open TorchLean.Data
open ModernEvaluationBatchCoverage

variable {β : Type} [TorchLean.Storage β] {σ τ : Spec.Shape}

/-! ### The library collation -/

/-- At the actual array length, collation succeeds with the library's own value: the
leading-axis stacks of the inputs and of the targets, in array order. -/
theorem collate_eq_ok {n : Nat} {batch : Array (TorchLean.Sample.Supervised β σ τ)}
    (sized : batch.size = n) :
    TorchLean.Data.collate n batch =
      .ok (TorchLean.Data.Internal.collateFn fun row : Fin n =>
        batch[row.val]'(Nat.lt_of_lt_of_eq row.isLt sized.symm)) := by
  first
    | (unfold TorchLean.Data.collate; rw [dite_eq_left sized]; try rfl; done)
    | (unfold TorchLean.Data.collate; split <;> first | rfl | contradiction)
    | (simp [TorchLean.Data.collate, sized]; done)

/-- Any other requested length returns the library's mismatched-length failure with its
exact message. -/
theorem collate_eq_error {n : Nat} {batch : Array (TorchLean.Sample.Supervised β σ τ)}
    (mismatch : batch.size ≠ n) :
    TorchLean.Data.collate n batch =
      .error s!"collate: expected batch size {n}, got {batch.size}" := by
  first
    | (unfold TorchLean.Data.collate; rw [dite_eq_right mismatch]; try rfl; done)
    | (unfold TorchLean.Data.collate; split <;> first | contradiction | rfl)
    | (simp [TorchLean.Data.collate, mismatch]; done)

/-- The library collates exactly when the requested length is the array length. An empty
array is therefore collated at length zero; collation itself does not require a positive
length. -/
theorem collate_success_iff (n : Nat) (batch : Array (TorchLean.Sample.Supervised β σ τ)) :
    (∃ collated, TorchLean.Data.collate n batch = .ok collated) ↔ batch.size = n := by
  constructor
  · rintro ⟨collated, success⟩
    by_cases sized : batch.size = n
    · exact sized
    · rw [collate_eq_error sized] at success
      cases success
  · intro sized
    exact ⟨_, collate_eq_ok sized⟩

/-- A successful collation was requested at the array length. -/
theorem collate_size {n : Nat} {batch : Array (TorchLean.Sample.Supervised β σ τ)}
    {collated : TorchLean.Sample.Batch β n σ τ}
    (success : TorchLean.Data.collate n batch = .ok collated) : batch.size = n :=
  (collate_success_iff n batch).mp ⟨collated, success⟩

/-- Selecting row `row` of the collated input and of the collated target recovers the
sample at that same array position. -/
theorem collate_rows {n : Nat} {batch : Array (TorchLean.Sample.Supervised β σ τ)}
    {collated : TorchLean.Sample.Batch β n σ τ}
    (success : TorchLean.Data.collate n batch = .ok collated) (row : Fin n) :
    batch[row.val]? =
      some { input := TorchLean.Tensor.unstack collated.input row,
             target := TorchLean.Tensor.unstack collated.target row } := by
  have sized := collate_size success
  rw [collate_eq_ok sized] at success
  cases success
  have inside : row.val < batch.size := Nat.lt_of_lt_of_eq row.isLt sized.symm
  rw [Array.getElem?_eq_getElem inside]
  first
    | (simp only [TorchLean.Data.Internal.collateFn, TorchLean.Tensor.unstack_stackLeading];
       done)
    | (simp only [TorchLean.Data.Internal.collateFn, TorchLean.Tensor.unstack_stackLeading];
       rfl)
    | (simp [TorchLean.Data.Internal.collateFn]; done)

/-- Row `row` of the collated input is the input of array entry `row`. -/
theorem collate_input_row {n : Nat} {batch : Array (TorchLean.Sample.Supervised β σ τ)}
    {collated : TorchLean.Sample.Batch β n σ τ}
    (success : TorchLean.Data.collate n batch = .ok collated) (row : Fin n) :
    TorchLean.Tensor.unstack collated.input row =
      (batch[row.val]'(Nat.lt_of_lt_of_eq row.isLt (collate_size success).symm)).input := by
  have rows := collate_rows success row
  rw [Array.getElem?_eq_getElem
    (Nat.lt_of_lt_of_eq row.isLt (collate_size success).symm)] at rows
  exact (congrArg TorchLean.Sample.Supervised.input (Option.some.inj rows)).symm

/-- Row `row` of the collated target is the target of array entry `row`. -/
theorem collate_target_row {n : Nat} {batch : Array (TorchLean.Sample.Supervised β σ τ)}
    {collated : TorchLean.Sample.Batch β n σ τ}
    (success : TorchLean.Data.collate n batch = .ok collated) (row : Fin n) :
    TorchLean.Tensor.unstack collated.target row =
      (batch[row.val]'(Nat.lt_of_lt_of_eq row.isLt (collate_size success).symm)).target := by
  have rows := collate_rows success row
  rw [Array.getElem?_eq_getElem
    (Nat.lt_of_lt_of_eq row.isLt (collate_size success).symm)] at rows
  exact (congrArg TorchLean.Sample.Supervised.target (Option.some.inj rows)).symm

/-! ### Indexed batches -/

/-- Collate the sample projection of an indexed batch with the library collation, keeping
the original positions separately in batch order. -/
def collateIndexed {size : Nat} (n : Nat)
    (batch : Array (Fin size × TorchLean.Sample.Supervised β σ τ)) :
    Except String (Array (Fin size) × TorchLean.Sample.Batch β n σ τ) :=
  (TorchLean.Data.collate n (batch.map Prod.snd)).map
    fun collated => (batch.map Prod.fst, collated)

/-- Success keeps the first components as the positions and is exactly a successful
library collation of the second components. -/
theorem collateIndexed_ok_iff {size n : Nat}
    {batch : Array (Fin size × TorchLean.Sample.Supervised β σ τ)}
    {positions : Array (Fin size)} {collated : TorchLean.Sample.Batch β n σ τ} :
    collateIndexed n batch = .ok (positions, collated) ↔
      positions = batch.map Prod.fst ∧
        TorchLean.Data.collate n (batch.map Prod.snd) = .ok collated := by
  constructor
  · intro success
    obtain ⟨value, collatedEq, pairEq⟩ := map_eq_ok success
    cases pairEq
    exact ⟨rfl, collatedEq⟩
  · rintro ⟨rfl, collatedEq⟩
    unfold collateIndexed
    rw [collatedEq] <;> rfl

/-- Indexed collation at the batch length succeeds and saves the batch's positions. -/
theorem collateIndexed_ok_of_size {size n : Nat}
    {batch : Array (Fin size × TorchLean.Sample.Supervised β σ τ)} (sized : batch.size = n) :
    ∃ collated, collateIndexed n batch = .ok (batch.map Prod.fst, collated) := by
  have projected : (batch.map Prod.snd).size = n := by
    rw [Array.size_map]
    exact sized
  exact ⟨_, collateIndexed_ok_iff.mpr ⟨rfl, collate_eq_ok projected⟩⟩

/-- Any other requested length returns the library failure for the projected samples,
whose reported length is the batch length. -/
theorem collateIndexed_eq_error {size n : Nat}
    {batch : Array (Fin size × TorchLean.Sample.Supervised β σ τ)}
    (mismatch : batch.size ≠ n) :
    collateIndexed n batch = .error s!"collate: expected batch size {n}, got {batch.size}" := by
  have projected : (batch.map Prod.snd).size ≠ n := by
    rw [Array.size_map]
    exact mismatch
  unfold collateIndexed
  rw [collate_eq_error projected, Array.size_map] <;> rfl

/-- Row `row` of an indexed collation: the saved position and both collated slices come
from the same batch entry. Nothing about the sample values is assumed, so equal samples at
different entries keep their own positions. -/
theorem collateIndexed_rows {size n : Nat}
    {batch : Array (Fin size × TorchLean.Sample.Supervised β σ τ)}
    {positions : Array (Fin size)} {collated : TorchLean.Sample.Batch β n σ τ}
    (success : collateIndexed n batch = .ok (positions, collated)) (row : Fin n) :
    ∃ entry, batch[row.val]? = some entry ∧ positions[row.val]? = some entry.1 ∧
      TorchLean.Tensor.unstack collated.input row = entry.2.input ∧
      TorchLean.Tensor.unstack collated.target row = entry.2.target := by
  obtain ⟨rfl, collatedEq⟩ := collateIndexed_ok_iff.mp success
  have rows := collate_rows collatedEq row
  rw [Array.getElem?_map] at rows
  cases entryEq : batch[row.val]? with
  | none =>
      rw [entryEq] at rows
      cases rows
  | some entry =>
      rw [entryEq] at rows
      have projected : entry.2 = _ := Option.some.inj rows
      refine ⟨entry, rfl, ?_, ?_, ?_⟩
      · rw [Array.getElem?_map, entryEq] <;> rfl
      · exact (congrArg TorchLean.Sample.Supervised.input projected).symm
      · exact (congrArg TorchLean.Sample.Supervised.target projected).symm

/-! ### Emitted batches of the indexed stream -/

/-- An emitted batch has a positive actual length, at most the maximum size, and indexed
collation at that actual length succeeds with the batch's own positions. -/
theorem emitted_batch_collation {stream : SampleStream (TorchLean.Sample.Supervised β σ τ)}
    {name : String} {batchSize : Nat}
    {batches : Array (Array (Fin stream.size × TorchLean.Sample.Supervised β σ τ))}
    (success : SampleStream.batches name batchSize (indexed stream) = .ok batches)
    (index : Nat) (below : index < batches.size) :
    0 < batches[index].size ∧ batches[index].size ≤ batchSize ∧
      ∃ collated : TorchLean.Sample.Batch β batches[index].size σ τ,
        collateIndexed batches[index].size batches[index] =
        .ok (batches[index].map Prod.fst, collated) := by
  obtain ⟨positive, bounded⟩ := batches_batch_size success index below
  exact ⟨positive, bounded, collateIndexed_ok_of_size rfl⟩

/-- Row `row` of an emitted batch collated at its actual length is the original stream
sample at global position `index * batchSize + row`, and that position is saved. -/
theorem emitted_batch_rows {stream : SampleStream (TorchLean.Sample.Supervised β σ τ)}
    {name : String} {batchSize : Nat}
    {batches : Array (Array (Fin stream.size × TorchLean.Sample.Supervised β σ τ))}
    (success : SampleStream.batches name batchSize (indexed stream) = .ok batches)
    (index : Nat) (below : index < batches.size)
    {positions : Array (Fin stream.size)}
    {collated : TorchLean.Sample.Batch β batches[index].size σ τ}
    (collation : collateIndexed batches[index].size batches[index] = .ok (positions, collated))
    (row : Fin batches[index].size) :
    ∃ position : index * batchSize + row.val < stream.size,
      positions[row.val]? = some ⟨index * batchSize + row.val, position⟩ ∧
      TorchLean.Tensor.unstack collated.input row =
        (stream.get ⟨index * batchSize + row.val, position⟩).input ∧
      TorchLean.Tensor.unstack collated.target row =
        (stream.get ⟨index * batchSize + row.val, position⟩).target := by
  obtain ⟨entry, entryEq, positionEq, inputEq, targetEq⟩ := collateIndexed_rows collation row
  obtain ⟨position, emitted⟩ := indexed_batches_getElem success index row.val below row.isLt
  rw [Array.getElem?_eq_getElem row.isLt, emitted] at entryEq
  cases entryEq
  exact ⟨position, positionEq, inputEq, targetEq⟩

/-! ### Application specialization: classifier images -/

/-- Shape of one input image of the designated classifier: three channels of 32 by 32. -/
abbrev imageShape : Spec.Shape := [3, 32, 32]

/-- The collated input of an image batch of actual length `length`, before the
propositional shape conversion required by the designated classifier. -/
def classifierInput {length : Nat} (collated : TorchLean.Sample.Batch β length imageShape τ) :
    TorchLean.Tensor β [length, 3, 32, 32] :=
  collated.input

/-- For an emitted batch of images collated at its actual length, row `row` of the
collated tensor of shape `[actualLength, 3, 32, 32]` is the image of the original
sample at its global position, which is saved; the collated target row is that sample's
target. -/
theorem emitted_image_rows
    {stream : SampleStream (TorchLean.Sample.Supervised β imageShape τ)}
    {name : String} {batchSize : Nat}
    {batches : Array (Array (Fin stream.size × TorchLean.Sample.Supervised β imageShape τ))}
    (success : SampleStream.batches name batchSize (indexed stream) = .ok batches)
    (index : Nat) (below : index < batches.size)
    {positions : Array (Fin stream.size)}
    {collated : TorchLean.Sample.Batch β batches[index].size imageShape τ}
    (collation : collateIndexed batches[index].size batches[index] = .ok (positions, collated))
    (row : Fin batches[index].size) :
    0 < batches[index].size ∧ batches[index].size ≤ batchSize ∧
      ∃ position : index * batchSize + row.val < stream.size,
        positions[row.val]? = some ⟨index * batchSize + row.val, position⟩ ∧
        TorchLean.Tensor.unstack (classifierInput collated) row =
          (stream.get ⟨index * batchSize + row.val, position⟩).input ∧
        TorchLean.Tensor.unstack collated.target row =
          (stream.get ⟨index * batchSize + row.val, position⟩).target := by
  obtain ⟨positive, bounded⟩ := batches_batch_size success index below
  exact ⟨positive, bounded, emitted_batch_rows success index below collation row⟩

end ModernEvaluationCollation
