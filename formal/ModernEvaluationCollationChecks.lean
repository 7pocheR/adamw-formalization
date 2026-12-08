import ModernEvaluationCollation

/-!
Checks for `ModernEvaluationCollation`.

The fixture is five supervised samples with one-entry natural-number input and
target tensors and maximum batch size two. Positions 0, 2 and 4 hold the same
sample (`equal_samples_check`).

**Kernel checks.** Each `decide +kernel` check evaluates the actual library
functions `SampleStream.batches` and `TorchLean.Data.collate`, through
`collateIndexed`. Only the retained positions and the failure flags are
compared, so no tensor is computed.

- Collating every emitted batch at its actual length retains positions
  `[0, 1]`, `[2, 3]` and `[4]`.
- Collating at the configured maximum two succeeds for the two full batches and
  fails for the short final batch.
- The library collates an empty array at length zero and rejects it at length
  one.

**Symbolic checks.** These are proofs from the general theorems; no tensor is
computed.

- Two arbitrary samples are recovered in order from their collated rows.
- An incorrect requested length returns the library message.
- One sample stored at two positions keeps both positions, and both rows
  recover that sample.
- The final batch of the five-sample case has actual length one. Collating it
  at the configured maximum fails. Collated at its actual length, its only row
  is the sample at global position 4, and that position is saved.
- On three symbolic images with maximum size two, the final batch has actual
  length one. Row 0 of its classifier input of shape
  `[actualLength, 3, 32, 32]` is image 2, and its target row is target 2.
-/

namespace ModernEvaluationCollationChecks

open TorchLean.Data
open ModernEvaluationBatchCoverage
open ModernEvaluationCollation

/-- Sample `k`: input `[10 + k]`, target `[k]`. -/
private def sampleAt (k : Nat) : TorchLean.Sample.Supervised Nat [1] [1] :=
  { input := TorchLean.Tensor.full [1] (10 + k), target := TorchLean.Tensor.full [1] k }

/-- Five samples; positions 0, 2 and 4 hold the same sample. -/
private def samples : Array (TorchLean.Sample.Supervised Nat [1] [1]) :=
  #[sampleAt 0, sampleAt 1, sampleAt 0, sampleAt 3, sampleAt 0]

/-- The supervised source, wrapped by the library without copying. -/
private def source : SampleStream (TorchLean.Sample.Supervised Nat [1] [1]) :=
  SampleStream.fromArray samples

/-- Positions retained by an indexed collation, or `none` for a failure. -/
private def retained {size : Nat} {γ : Type} :
    Except String (Array (Fin size) × γ) → Option (List Nat)
  | .ok (positions, _) => some (positions.toList.map Fin.val)
  | .error _ => none

/-- Whether a result is a failure. -/
private def failed {γ : Type} : Except String γ → Bool
  | .error _ => true
  | .ok _ => false

/-- For each emitted batch of the indexed source at maximum size two, the positions retained
by collating it at its actual length. -/
private def actualLengthPositions : List (Option (List Nat)) :=
  match SampleStream.batches "eval" 2 (indexed source) with
  | .ok batches => batches.toList.map fun batch => retained (collateIndexed batch.size batch)
  | .error _ => []

/-- For each emitted batch, whether collating it at the configured maximum two fails. -/
private def maximumLengthFailures : List Bool :=
  match SampleStream.batches "eval" 2 (indexed source) with
  | .ok batches => batches.toList.map fun batch => failed (collateIndexed 2 batch)
  | .error _ => []

/-! ### Kernel checks of the library functions -/

/-- Collating every emitted batch at its actual length retains positions `[0, 1]`, `[2, 3]`
and `[4]`, including the short final batch. -/
theorem actual_length_positions_check :
    actualLengthPositions = [some [0, 1], some [2, 3], some [4]] := by
  decide +kernel

/-- Requesting the configured maximum two collates the full batches and fails for the short
final batch. -/
theorem maximum_length_failures_check :
    maximumLengthFailures = [false, false, true] := by
  decide +kernel

/-- The library collates an empty array at length zero and rejects it at length one.
Positive batch length is supplied by the coverage theorem, not by collation. -/
theorem empty_batch_check :
    failed (TorchLean.Data.collate 0
        (#[] : Array (TorchLean.Sample.Supervised Nat [1] [1]))) = false ∧
      failed (TorchLean.Data.collate 1
        (#[] : Array (TorchLean.Sample.Supervised Nat [1] [1]))) = true := by
  decide +kernel

/-- Positions 0, 2 and 4 of the fixture hold the same sample. -/
theorem equal_samples_check :
    source.get ⟨0, by decide⟩ = source.get ⟨2, by decide⟩ ∧
      source.get ⟨2, by decide⟩ = source.get ⟨4, by decide⟩ :=
  ⟨rfl, rfl⟩

/-! ### Symbolic checks from the general theorems -/

/-- Two arbitrary samples are recovered in order from the rows of their collation. -/
theorem ordered_rows_check {β : Type} [TorchLean.Storage β] {σ τ : Spec.Shape}
    (earlier later : TorchLean.Sample.Supervised β σ τ) :
    ∃ collated : TorchLean.Sample.Batch β 2 σ τ,
      TorchLean.Data.collate 2 #[earlier, later] = .ok collated ∧
      TorchLean.Tensor.unstack collated.input 0 = earlier.input ∧
      TorchLean.Tensor.unstack collated.target 0 = earlier.target ∧
      TorchLean.Tensor.unstack collated.input 1 = later.input ∧
      TorchLean.Tensor.unstack collated.target 1 = later.target := by
  obtain ⟨collated, success⟩ := (collate_success_iff 2 #[earlier, later]).mpr rfl
  exact ⟨collated, success, collate_input_row success 0, collate_target_row success 0,
    collate_input_row success 1, collate_target_row success 1⟩

/-- An incorrect requested length returns the library failure with its message. -/
theorem wrong_length_check {β : Type} [TorchLean.Storage β] {σ τ : Spec.Shape}
    (earlier later : TorchLean.Sample.Supervised β σ τ) :
    TorchLean.Data.collate 3 #[earlier, later] =
      .error s!"collate: expected batch size {3}, got {(#[earlier, later] : Array _).size}" :=
  collate_eq_error (by show 2 ≠ 3; decide)

/-- One sample stored at two positions keeps both positions, and both collated rows recover
that sample. -/
theorem equal_values_check {β : Type} [TorchLean.Storage β] {σ τ : Spec.Shape} {size : Nat}
    (p q : Fin size) (sample : TorchLean.Sample.Supervised β σ τ) :
    ∃ (positions : Array (Fin size)) (collated : TorchLean.Sample.Batch β 2 σ τ),
      collateIndexed 2 #[(p, sample), (q, sample)] = .ok (positions, collated) ∧
      positions[0]? = some p ∧ positions[1]? = some q ∧
      TorchLean.Tensor.unstack collated.input 0 = sample.input ∧
      TorchLean.Tensor.unstack collated.input 1 = sample.input := by
  obtain ⟨collated, success⟩ :=
    collateIndexed_ok_of_size (n := 2) (batch := #[(p, sample), (q, sample)]) rfl
  obtain ⟨entry0, at0, position0, input0, _⟩ := collateIndexed_rows success 0
  obtain ⟨entry1, at1, position1, input1, _⟩ := collateIndexed_rows success 1
  have value0 : (#[(p, sample), (q, sample)] :
      Array (Fin size × TorchLean.Sample.Supervised β σ τ))[(0 : Fin 2).val]? =
        some (p, sample) := by
    first | rfl | simp
  have value1 : (#[(p, sample), (q, sample)] :
      Array (Fin size × TorchLean.Sample.Supervised β σ τ))[(1 : Fin 2).val]? =
        some (q, sample) := by
    first | rfl | simp
  rw [value0] at at0
  rw [value1] at at1
  cases at0
  cases at1
  exact ⟨_, collated, success, position0, position1, input0, input1⟩

/-- The final batch of the five-sample case has actual length one, shorter than the
maximum two. Collating it at the maximum fails with the library message. Collated at its
actual length, its only row is the sample at global position 4, and that position is
saved. -/
theorem final_batch_check :
    ∃ batches : Array (Array (Fin source.size × TorchLean.Sample.Supervised Nat [1] [1])),
      SampleStream.batches "eval" 2 (indexed source) = .ok batches ∧
      ∃ below : 2 < batches.size, ∃ nonempty : 0 < batches[2].size,
        batches[2].size = 1 ∧
        collateIndexed 2 batches[2] =
          .error s!"collate: expected batch size {2}, got {batches[2].size}" ∧
        ∃ (positions : Array (Fin source.size))
          (collated : TorchLean.Sample.Batch Nat batches[2].size [1] [1]),
          collateIndexed batches[2].size batches[2] = .ok (positions, collated) ∧
          positions[0]? = some ⟨4, by decide⟩ ∧
          TorchLean.Tensor.unstack collated.input ⟨0, nonempty⟩ = (sampleAt 0).input ∧
          TorchLean.Tensor.unstack collated.target ⟨0, nonempty⟩ = (sampleAt 0).target := by
  obtain ⟨batches, success⟩ :=
    (batches_success_iff "eval" 2 (indexed source)).mpr ⟨by decide, by decide⟩
  have counted : batches.size = 3 := by
    rw [batches_count success] <;> first | rfl | decide
  have below : 2 < batches.size := by
    rw [counted]
    decide
  obtain ⟨nonempty, _, collated, collation⟩ := emitted_batch_collation success 2 below
  have finalLength : batches[2].size = 1 := by
    rcases Nat.lt_or_ge 1 batches[2].size with long | short
    · obtain ⟨position, _⟩ := emitted_batch_rows success 2 below collation ⟨1, long⟩
      exact absurd position (by show ¬ (2 * 2 + 1 < 5); decide)
    · omega
  obtain ⟨_, positionEq, inputEq, targetEq⟩ :=
    emitted_batch_rows success 2 below collation ⟨0, nonempty⟩
  exact ⟨batches, success, below, nonempty, finalLength,
    collateIndexed_eq_error (by omega), _, collated, collation, positionEq, inputEq, targetEq⟩

/-- Three images with one target each. -/
private def imageStream {β : Type} [TorchLean.Storage β] {τ : Spec.Shape}
    (images : Fin 3 → TorchLean.Tensor β imageShape) (targets : Fin 3 → TorchLean.Tensor β τ) :
    SampleStream (TorchLean.Sample.Supervised β imageShape τ) :=
  SampleStream.fromFunction 3 fun i => { input := images i, target := targets i }

/-- With maximum size two, the final batch of three images has actual length one. Row 0 of
its classifier input, of shape `[actualLength, 3, 32, 32]`, is image 2, and its target row
is target 2. -/
theorem image_final_batch_check {β : Type} [TorchLean.Storage β] {τ : Spec.Shape}
    (images : Fin 3 → TorchLean.Tensor β imageShape) (targets : Fin 3 → TorchLean.Tensor β τ) :
    ∃ batches : Array (Array (Fin (imageStream images targets).size ×
        TorchLean.Sample.Supervised β imageShape τ)),
      SampleStream.batches "eval" 2 (indexed (imageStream images targets)) = .ok batches ∧
      ∃ below : 1 < batches.size, ∃ nonempty : 0 < batches[1].size,
        batches[1].size = 1 ∧
        ∃ (positions : Array (Fin (imageStream images targets).size))
          (collated : TorchLean.Sample.Batch β batches[1].size imageShape τ),
          collateIndexed batches[1].size batches[1] = .ok (positions, collated) ∧
          TorchLean.Tensor.unstack (classifierInput collated) ⟨0, nonempty⟩ =
            images ⟨2, by decide⟩ ∧
          TorchLean.Tensor.unstack collated.target ⟨0, nonempty⟩ = targets ⟨2, by decide⟩ := by
  obtain ⟨batches, success⟩ :=
    (batches_success_iff "eval" 2 (indexed (imageStream images targets))).mpr
      ⟨by decide, (by show 0 < 3; decide)⟩
  have counted : batches.size = 2 := by
    rw [batches_count success] <;> first | rfl | (show (3 + 2 - 1) / 2 = 2; decide)
  have below : 1 < batches.size := by
    rw [counted]
    decide
  obtain ⟨nonempty, _, collated, collation⟩ := emitted_batch_collation success 1 below
  have finalLength : batches[1].size = 1 := by
    rcases Nat.lt_or_ge 1 batches[1].size with long | short
    · obtain ⟨position, _⟩ := emitted_batch_rows success 1 below collation ⟨1, long⟩
      exact absurd position (by show ¬ (1 * 2 + 1 < 3); decide)
    · omega
  obtain ⟨_, _, _, _, inputEq, targetEq⟩ :=
    emitted_image_rows success 1 below collation ⟨0, nonempty⟩
  exact ⟨batches, success, below, nonempty, finalLength, _, collated, collation,
    inputEq, targetEq⟩

end ModernEvaluationCollationChecks
