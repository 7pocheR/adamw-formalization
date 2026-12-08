import ModernClassifierLabelledData

/-!
Bounded checks of the actual labelled-data adapter. All fixtures are parameterized by an
arbitrary image tensor: only positions, labels, identities, sizes and error constructors are
reduced. No image contents, classifier, optimizer or native arithmetic are executed.

Five examples with maximum batch size two produce lengths 2, 2 and 1. Positions 0, 2 and 4
have the same image and label but distinct identities. Changing only the label at position 2
changes both the generated evaluation label and the corresponding training label. Target
entries are derived with `oneHotRow_entry`, not by evaluating a large tensor. The final
size/coverage examples are explicitly conditional on the adapter's successful returned value.
-/

namespace ModernClassifierLabelledDataChecks

open TorchLean.Data
open ModernClassifierEvaluation (Binary32)
open ModernClassifierObjective (oneHotRow oneHotTargets binary32One binary32Zero)
open ModernClassifierLabelledData

private def labelAt (position : Fin 5) : Fin 10 :=
  if position.val = 1 then 3 else if position.val = 3 then 5 else 7

private def identityAt (position : Fin 5) : String :=
  #["example-0", "example-1", "example-2", "example-3", "example-4"][position]

private def fixture (image : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape) :
    Dataset where
  size := 5
  entry := fun position => ⟨image, labelAt position, identityAt position⟩

private def changed (image : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape) :
    Dataset where
  size := 5
  entry := fun position =>
    ⟨image, if position.val = 2 then 1 else labelAt position, identityAt position⟩

private def empty : Dataset where
  size := 0
  entry := Fin.elim0

private theorem fixture_unique
    (image : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape) :
    UniqueIds (fixture image) := by
  change Function.Injective identityAt
  decide +kernel

private theorem changed_unique
    (image : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape) :
    UniqueIds (changed image) := by
  change Function.Injective identityAt
  decide +kernel

/-- Error-preserving projection of the actual retained positions. -/
private def retainedPositions {size : Nat}
    (result : Except BatchFailure (List (TrainingBatch size))) :
    Except BatchFailure (List (List Nat)) :=
  result.map fun batches => batches.map fun batch => batch.positions.toList.map Fin.val

/-- Error-preserving size projection of the actual list consumed by training. -/
private def sizes (result : Except BatchFailure (List ModernClassifierSeededSequence.DataBatch)) :
    Except BatchFailure (List Nat) :=
  result.map fun batches => batches.map ModernClassifierSeededSequence.DataBatch.size

/-- Error-preserving integer-label projection; no one-hot tensor is reduced. -/
private def labels (result : Except BatchFailure (List ModernClassifierSeededSequence.DataBatch)) :
    Except BatchFailure (List (List Nat)) :=
  result.map fun batches => batches.map fun batch => List.ofFn fun row => (batch.labels row).val

private def fiveRaw (entry : Fin 5 → Example) : List (RawBatch 5) :=
  [#[(0, sample (entry 0)), (1, sample (entry 1))],
    #[(2, sample (entry 2)), (3, sample (entry 3))], #[(4, sample (entry 4))]]

private theorem five_pass_entries (entry : Fin 5 → Example) :
    ∃ batches : List (TrainingBatch 5),
      trainingPass ⟨5, entry⟩ "train" 2 = .ok batches ∧
        batches.map TrainingBatch.entries = fiveRaw entry := by
  obtain ⟨batches, returned⟩ :=
    (trainingPass_success_iff ⟨5, entry⟩ "train" 2).mpr
      ⟨by decide, by change 0 < 5; decide⟩
  obtain ⟨emitted, batched, saved⟩ := trainingPass_spec returned
  have actual : SampleStream.batches "train" 2
      (ModernEvaluationBatchCoverage.indexed (stream ⟨5, entry⟩)) =
        .ok (fiveRaw entry).toArray := by
    rw [ModernEvaluationBatchCoverage.batches_eq_ok "train" 2
      (ModernEvaluationBatchCoverage.indexed (stream ⟨5, entry⟩))
      (by decide) (by change 0 < 5; decide)]
    have count :
        ((ModernEvaluationBatchCoverage.indexed (stream ⟨5, entry⟩)).size + 2 - 1) / 2 = 3 := by
      change ((5 + 2 - 1) / 2 : Nat) = 3
      decide +kernel
    have indexedEntries :
        (ModernEvaluationBatchCoverage.indexed (stream ⟨5, entry⟩)).toArray =
          ([(0, sample (entry 0)), (1, sample (entry 1)),
            (2, sample (entry 2)), (3, sample (entry 3)), (4, sample (entry 4))] :
            List (Fin 5 × ModernClassifierMeasurement.ImageSample [10])).toArray := by
      apply Array.ext'
      change (Array.ofFn (fun position : Fin 5 =>
          (position, sample (entry position)))).toList =
        [(0, sample (entry 0)), (1, sample (entry 1)),
          (2, sample (entry 2)), (3, sample (entry 3)), (4, sample (entry 4))]
      simp only [Array.toList_ofFn, List.ofFn_succ, List.ofFn_zero] <;> rfl
    rw [count]
    apply congrArg Except.ok
    rewrite [indexedEntries]
    apply Array.ext'
    simp only [Array.toList_map, Array.toList_range, List.toList_toArray,
      List.extract_toArray, List.size_toArray] <;> rfl
  have emittedEq := Except.ok.inj (batched.symm.trans actual)
  exact ⟨batches, returned, saved.trans (congrArg Array.toList emittedEq)⟩

private theorem metadata_of_pass {data : Dataset} {name : String} {batchSize : Nat}
    {batches : List (TrainingBatch data.size)} {raw : List (RawBatch data.size)}
    (returned : trainingPass data name batchSize = .ok batches)
    (saved : batches.map TrainingBatch.entries = raw) :
    retainedPositions (trainingPass data name batchSize) =
        .ok (raw.map fun batch => batch.toList.map fun entry => entry.1.val) ∧
      sizes (trainingBatches data name batchSize) = .ok (raw.map Array.size) ∧
      labels (trainingBatches data name batchSize) =
        .ok (raw.map fun batch =>
          batch.toList.map fun entry => (data.entry entry.1).label.val) := by
  subst raw
  have consumed : trainingBatches data name batchSize =
      .ok (batches.map (TrainingBatch.data data)) :=
    trainingBatches_ok_iff.mpr ⟨batches, returned, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [retainedPositions, returned]
    change (Except.ok (batches.map fun batch => batch.positions.toList.map Fin.val) :
        Except BatchFailure (List (List Nat))) =
      .ok ((batches.map TrainingBatch.entries).map fun batch =>
        batch.toList.map fun entry => entry.1.val)
    apply congrArg (fun value : List (List Nat) =>
      (Except.ok value : Except BatchFailure (List (List Nat))))
    simp only [TrainingBatch.positions, Array.toList_map, List.map_map, Function.comp_def]
  · rw [sizes, consumed]
    change (Except.ok ((batches.map (TrainingBatch.data data)).map
        ModernClassifierSeededSequence.DataBatch.size) : Except BatchFailure (List Nat)) =
      .ok ((batches.map TrainingBatch.entries).map Array.size)
    apply congrArg (fun value : List Nat => (Except.ok value : Except BatchFailure (List Nat)))
    simp only [List.map_map, Function.comp_def, TrainingBatch.data]
  · rw [labels, consumed]
    change (Except.ok ((batches.map (TrainingBatch.data data)).map fun batch =>
        List.ofFn fun row => (batch.labels row).val) :
        Except BatchFailure (List (List Nat))) =
      .ok ((batches.map TrainingBatch.entries).map fun batch =>
        batch.toList.map fun entry => (data.entry entry.1).label.val)
    apply congrArg (fun value : List (List Nat) =>
      (Except.ok value : Except BatchFailure (List (List Nat))))
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro batch _
    have projected := congrArg (List.map (fun label : Fin 10 => label.val))
      (TrainingBatch.labels_list data batch)
    simpa only [List.map_ofFn, List.map_map, Function.comp_def] using projected

variable (image : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape)

/-- The actual batch adapter retains all five positions and the shorter final batch. -/
theorem shorter_final_positions_check :
    retainedPositions (trainingPass (fixture image) "train" 2) =
      .ok [[0, 1], [2, 3], [4]] := by
  obtain ⟨batches, returned, saved⟩ := five_pass_entries (fixture image).entry
  exact ((metadata_of_pass (data := fixture image) returned saved).1).trans (by rfl)

theorem shorter_final_sizes_check :
    sizes (trainingBatches (fixture image) "train" 2) = .ok [2, 2, 1] := by
  obtain ⟨batches, returned, saved⟩ := five_pass_entries (fixture image).entry
  exact ((metadata_of_pass (data := fixture image) returned saved).2.1).trans (by rfl)

/-- The labels are obtained from the original positions, including the final example. -/
theorem repeated_labels_retained_check :
    labels (trainingBatches (fixture image) "train" 2) = .ok [[7, 3], [7, 5], [7]] := by
  obtain ⟨batches, returned, saved⟩ := five_pass_entries (fixture image).entry
  exact ((metadata_of_pass (data := fixture image) returned saved).2.2).trans (by rfl)

/-- Equal sample values are not merged: their explicit example identities differ. -/
theorem equal_samples_distinct_ids_check :
    (stream (fixture image)).get (0 : Fin 5) = (stream (fixture image)).get (2 : Fin 5) ∧
      (stream (fixture image)).get (2 : Fin 5) = (stream (fixture image)).get (4 : Fin 5) ∧
      (evaluationSet (fixture image) (by change 0 < 5; decide)
        (fixture_unique image)).exampleId (0 : Fin 5) ≠
        (evaluationSet (fixture image) (by change 0 < 5; decide)
          (fixture_unique image)).exampleId (2 : Fin 5) ∧
      (evaluationSet (fixture image) (by change 0 < 5; decide)
        (fixture_unique image)).exampleId (2 : Fin 5) ≠
        (evaluationSet (fixture image) (by change 0 < 5; decide)
          (fixture_unique image)).exampleId (4 : Fin 5) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change "example-0" ≠ "example-2"
    decide +kernel
  · change "example-2" ≠ "example-4"
    decide +kernel

/-- A changed label at fixed position 2 changes the actual consumed training labels. -/
theorem changed_training_label_check :
    labels (trainingBatches (changed image) "train" 2) = .ok [[7, 3], [1, 5], [7]] := by
  obtain ⟨batches, returned, saved⟩ := five_pass_entries (changed image).entry
  exact ((metadata_of_pass (data := changed image) returned saved).2.2).trans (by rfl)

/-- The same position keeps its image and identity, but the generated evaluation label changes. -/
theorem changed_evaluation_label_check :
    ((stream (fixture image)).get (2 : Fin 5)).input =
        ((stream (changed image)).get (2 : Fin 5)).input ∧
      (evaluationSet (fixture image) (by change 0 < 5; decide)
        (fixture_unique image)).exampleId (2 : Fin 5) =
        (evaluationSet (changed image) (by change 0 < 5; decide)
          (changed_unique image)).exampleId (2 : Fin 5) ∧
      (evaluationSet (fixture image) (by change 0 < 5; decide)
        (fixture_unique image)).target (2 : Fin 5) = 7 ∧
      (evaluationSet (changed image) (by change 0 < 5; decide)
        (changed_unique image)).target (2 : Fin 5) = 1 ∧
      (evaluationSet (fixture image) (by change 0 < 5; decide)
        (fixture_unique image)).target (2 : Fin 5) ≠
        (evaluationSet (changed image) (by change 0 < 5; decide)
          (changed_unique image)).target (2 : Fin 5) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  change (7 : Fin 10) ≠ 1
  decide +kernel

/-- Only a single one-hot row entry is interpreted, using the existing constructor theorem. -/
theorem changed_oneHot_entry_check :
    (TorchLean.Tensor.unstack ((stream (fixture image)).get (2 : Fin 5)).target
        (7 : Fin 10)).item =
        binary32One ∧
      (TorchLean.Tensor.unstack ((stream (changed image)).get (2 : Fin 5)).target
        (7 : Fin 10)).item =
        binary32Zero := by
  constructor
  · change (TorchLean.Tensor.unstack (oneHotRow (7 : Fin 10)) (7 : Fin 10)).item = binary32One
    exact (ModernClassifierObjective.oneHotRow_entry (7 : Fin 10) (7 : Fin 10)).trans
      (if_pos rfl)
  · change (TorchLean.Tensor.unstack (oneHotRow (1 : Fin 10)) (7 : Fin 10)).item = binary32Zero
    exact (ModernClassifierObjective.oneHotRow_entry (1 : Fin 10) (7 : Fin 10)).trans
      (if_neg (by decide : (7 : Fin 10) ≠ 1))

theorem zero_batch_size_check :
    trainingBatches (fixture image) "train" 0 =
      .error (.batching "train: batchSize must be > 0") :=
  trainingBatches_error_iff.mpr (trainingPass_zero (fixture image) "train")

theorem empty_data_check :
    trainingBatches empty "train" 2 = .error (.batching "train: empty sample stream") :=
  trainingBatches_error_iff.mpr (trainingPass_empty empty "train" 2 (by decide) rfl)

/-- Zero size has the pinned library's priority even when the source is also empty. -/
theorem zero_before_empty_check :
    trainingBatches empty "train" 0 = .error (.batching "train: batchSize must be > 0") :=
  trainingBatches_error_iff.mpr (trainingPass_zero empty "train")

/-- One valid supplied row precedes two empty arrays. The first empty array's index is kept. -/
theorem first_failure_check :
    collateFrom 4
      [#[(0, (stream (fixture image)).get (0 : Fin 5))], (#[] : RawBatch 5), #[]] =
      .error (.emptyBatch 5) := by
  obtain ⟨first, returned⟩ := collateBatch_exists 4
    (#[(0, (stream (fixture image)).get (0 : Fin 5))] : RawBatch 5)
    (by change 0 < 1; decide)
  have failed : collateFrom 5 [(#[] : RawBatch 5), #[]] = .error (.emptyBatch 5) := by
    rw [collateFrom, collateBatch_empty, ModernClassifierMeasurement.error_bind]
  rw [collateFrom, returned, ModernClassifierMeasurement.ok_bind, failed] <;> rfl

/-- Conditional check: any actual returned list has three batches and contains five examples. -/
theorem returned_sizes_check (batches : List ModernClassifierSeededSequence.DataBatch)
    (returned : trainingBatches (fixture image) "train" 2 = .ok batches) :
    batches.length = 3 ∧ (batches.map ModernClassifierSeededSequence.DataBatch.size).sum = 5 := by
  have counted := trainingBatches_sizes returned
  have size : (fixture image).size = 5 := rfl
  have count : ((5 + 2 - 1) / 2 : Nat) = 3 := by decide +kernel
  simpa only [size, count] using counted

/-- Conditional check of the complete retained sample sequence, without executing its tensors. -/
theorem returned_coverage_check (batches : List (TrainingBatch 5))
    (returned : trainingPass (fixture image) "train" 2 = .ok batches) :
    (batches.map TrainingBatch.entries).toArray.flatten =
      Array.ofFn (fun position : Fin 5 => (position, sample ((fixture image).entry position))) :=
  trainingPass_coverage returned

#print axioms evaluation_association
#print axioms trainingPass_success_iff
#print axioms trainingPass_coverage
#print axioms trainingPass_positions
#print axioms trainingPass_labels
#print axioms trainingPass_total_size
#print axioms trainingPass_row
#print axioms trainingPass_error
#print axioms collateFrom_error
#print axioms trainingBatches_sizes
#print axioms trainingBatches_labels
#print axioms shorter_final_positions_check
#print axioms repeated_labels_retained_check
#print axioms changed_training_label_check
#print axioms first_failure_check

end ModernClassifierLabelledDataChecks
