import ModernClassifierSeededSequence
import ModernClassifierMeasurement

/-!
One supplied finite indexed dataset supplies the images, integer class labels and example
identities used by training and measurement. Its generated sample targets use the existing
`oneHotRow`; its generated `EvaluationSet` uses the same labels and identities. Nonemptiness
and uniqueness of identities are explicit conditions on the evaluation set, not on the
dataset type. Equal image/label values at different positions are retained.

Training uses the pinned `SampleStream.batches`, followed by the existing collation at each
emitted batch's actual length. Each result retains the original indexed samples and the
actual collation equation. The `DataBatch` list is computed from these results, with images
converted by `classifierImages` and labels read at the retained original positions. No
unrelated batch list or tensor/label agreement premise is an input to this construction.

This is an association of supplied typed contents, not a decoder or a historical loader.
Bytes-to-contents correspondence, preprocessing, augmentation, shuffling, scheduling, native
stacking agreement and actual execution remain separate obligations. Neither equal contents
nor distinct example identifiers establish execution identity or statistical independence.
A complete pass through these supplied entries is not automatically a paper epoch.
-/

namespace ModernClassifierLabelledData

open TorchLean.Data
open ModernClassifierEvaluation (Binary32)
open ModernClassifierObjective (oneHotRow oneHotTargets)
open ModernClassifierSeededSequence (DataBatch)
open ModernClassifierMeasurement (ImageSample classifierImage classifierImages)
open ModernEvaluationBatchCoverage
open ModernEvaluationCollation

/-- One typed example, with an explicit identity distinct from its image and label values. -/
structure Example where
  image : TorchLean.Tensor Binary32 imageShape
  label : Fin 10
  exampleId : String

/-- Supplied finite contents. Empty data remain representable and are rejected by batching. -/
structure Dataset where
  size : Nat
  entry : Fin size → Example

/-- The generated measurement sample uses the existing binary32 one-hot target constructor. -/
def sample (entry : Example) : ImageSample [10] where
  input := entry.image
  target := oneHotRow entry.label

/-- The pinned stream constructor, applied to the dataset's own indexed contents. -/
def stream (data : Dataset) : SampleStream (ImageSample [10]) :=
  SampleStream.fromFunction data.size fun position => sample (data.entry position)

/-- The identity condition required by `EvaluationSet`, without a condition on image values. -/
def UniqueIds (data : Dataset) : Prop :=
  Function.Injective fun position => (data.entry position).exampleId

/-- Labels and identities are derived from the same entries as the sample stream. -/
def evaluationSet (data : Dataset) (nonempty : 0 < data.size) (unique : UniqueIds data) :
    AdamW.EvaluationSet data.size 10 where
  nonempty := nonempty
  exampleId := fun position => (data.entry position).exampleId
  uniqueIds := unique
  target := fun position => (data.entry position).label

theorem evaluation_association (data : Dataset) (nonempty : 0 < data.size)
    (unique : UniqueIds data) (position : Fin data.size) :
    (stream data).get position = sample (data.entry position) ∧
      (evaluationSet data nonempty unique).exampleId position =
        (data.entry position).exampleId ∧
      (evaluationSet data nonempty unique).target position = (data.entry position).label ∧
      ((stream data).get position).target =
        oneHotRow ((evaluationSet data nonempty unique).target position) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Only the dataset-derived stream and evaluation set are passed to the existing measurement. -/
def testError (data : Dataset) (nonempty : 0 < data.size) (unique : UniqueIds data)
    (name : String) (batchSize : Nat) (cfg : ModernShakeClassifier.ClassifierConfig)
    (sourceBatch : Nat) (sourcePositive : 0 < sourceBatch)
    (checkpoint : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes sourceBatch sourcePositive cfg)) :
    Except (ModernClassifierMeasurement.MeasurementFailure data.size) ℚ :=
  ModernClassifierMeasurement.testError name batchSize (stream data)
    (evaluationSet data nonempty unique) cfg sourceBatch sourcePositive checkpoint

/-- The complete measurement, including every failure, is unchanged by the wrapper. -/
theorem testError_eq (data : Dataset) (nonempty : 0 < data.size) (unique : UniqueIds data)
    (name : String) (batchSize : Nat) (cfg : ModernShakeClassifier.ClassifierConfig)
    (sourceBatch : Nat) (sourcePositive : 0 < sourceBatch)
    (checkpoint : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes sourceBatch sourcePositive cfg)) :
    testError data nonempty unique name batchSize cfg sourceBatch sourcePositive checkpoint =
      ModernClassifierMeasurement.testError name batchSize (stream data)
        (evaluationSet data nonempty unique) cfg sourceBatch sourcePositive checkpoint := rfl

abbrev RawBatch (size : Nat) := Array (Fin size × ImageSample [10])

/-- Retained original samples and the actual accepted collation of those samples. -/
structure TrainingBatch (size : Nat) where
  entries : RawBatch size
  positive : 0 < entries.size
  tensors : TorchLean.Sample.Batch Binary32 entries.size imageShape [10]
  collation : TorchLean.Data.collate entries.size (entries.map Prod.snd) = .ok tensors

/-- Read each integer label at the original position retained with that input row. -/
def TrainingBatch.data (data : Dataset) (batch : TrainingBatch data.size) : DataBatch where
  size := batch.entries.size
  positive := batch.positive
  images := classifierImages batch.tensors.input
  labels := fun row => (data.entry (batch.entries[row].1)).label

/-- Original positions are retained in row order, independently of equal sample values. -/
def TrainingBatch.positions {size : Nat} (batch : TrainingBatch size) : Array (Fin size) :=
  batch.entries.map Prod.fst

theorem TrainingBatch.image_row (data : Dataset) (batch : TrainingBatch data.size)
    (row : Fin batch.entries.size) :
    TorchLean.Tensor.unstack (batch.data data).images row =
      classifierImage (batch.entries[row].2.input) := by
  change TorchLean.Tensor.unstack (classifierImages batch.tensors.input) row =
    classifierImage (batch.entries[row.val].2.input)
  rw [ModernClassifierMeasurement.unstack_classifierImages,
    collate_input_row batch.collation row] <;> simp only [Array.getElem_map]

theorem TrainingBatch.target_row {size : Nat} (batch : TrainingBatch size)
    (row : Fin batch.entries.size) :
    TorchLean.Tensor.unstack batch.tensors.target row = batch.entries[row].2.target := by
  change TorchLean.Tensor.unstack batch.tensors.target row = batch.entries[row.val].2.target
  rw [collate_target_row batch.collation row] <;> simp only [Array.getElem_map]

/-- Materializing the integer labels reads exactly the retained positions, in row order. -/
theorem TrainingBatch.labels_list (data : Dataset) (batch : TrainingBatch data.size) :
    List.ofFn (batch.data data).labels =
      batch.entries.toList.map (fun entry => (data.entry entry.1).label) := by
  have materialized :
      List.ofFn (fun row : Fin batch.entries.size => batch.entries[row]) =
        batch.entries.toList := by
    change List.ofFn (fun row : Fin batch.entries.size => batch.entries[row.val]) =
      batch.entries.toList
    simpa only [Array.toList_ofFn] using
      congrArg Array.toList (Array.ofFn_getElem (xs := batch.entries))
  have labels := congrArg
    (List.map (fun entry : Fin data.size × ImageSample [10] => (data.entry entry.1).label))
    materialized
  simpa only [List.map_ofFn, Function.comp_def, TrainingBatch.data] using labels

/-- Failures retain the library message and, for collation, the first responsible batch index. -/
inductive BatchFailure where
  | batching (message : String)
  | emptyBatch (index : Nat)
  | collation (index : Nat) (message : String)
  deriving DecidableEq, Repr

/-- Call the library collation at the actual length; keep its result and its return equation. -/
def collateBatch {size : Nat} (index : Nat) (batch : RawBatch size) :
    Except BatchFailure (TrainingBatch size) :=
  if positive : 0 < batch.size then
    match returned : TorchLean.Data.collate batch.size (batch.map Prod.snd) with
    | .error message => .error (.collation index message)
    | .ok tensors => .ok ⟨batch, positive, tensors, returned⟩
  else
    .error (.emptyBatch index)

theorem collateBatch_empty {size : Nat} (index : Nat) :
    collateBatch index (#[] : RawBatch size) = .error (.emptyBatch index) := rfl

theorem collateBatch_entries {size index : Nat} {batch : RawBatch size}
    {result : TrainingBatch size} (success : collateBatch index batch = .ok result) :
    result.entries = batch := by
  unfold collateBatch at success
  split at success
  · split at success
    · cases success
    · cases success
      rfl
  · cases success

/-- Actual-length collation succeeds for every nonempty batch; no tensor values are tested. -/
theorem collateBatch_exists {size : Nat} (index : Nat) (batch : RawBatch size)
    (positive : 0 < batch.size) : ∃ result, collateBatch index batch = .ok result := by
  obtain ⟨tensors, returned⟩ :=
    (collate_success_iff batch.size (batch.map Prod.snd)).mpr (by simp)
  simp only [collateBatch, dif_pos positive]
  split
  · rename_i message failed
    rw [returned] at failed
    cases failed
  · exact ⟨_, rfl⟩

/-- Process emitted batches in order, returning the first failure without dropping any batch. -/
def collateFrom {size : Nat} : Nat → List (RawBatch size) →
    Except BatchFailure (List (TrainingBatch size))
  | _, [] => .ok []
  | index, batch :: rest =>
      (collateBatch index batch).bind fun result =>
        (collateFrom (index + 1) rest).map fun results => result :: results

theorem collateFrom_entries {size : Nat} :
    ∀ (batches : List (RawBatch size)) (index : Nat) (results : List (TrainingBatch size)),
      collateFrom index batches = .ok results →
        results.map TrainingBatch.entries = batches := by
  intro batches
  induction batches with
  | nil =>
      intro index results success
      rw [collateFrom] at success
      cases success
      rfl
  | cons batch rest ih =>
      intro index results success
      rw [collateFrom] at success
      obtain ⟨result, collated, tail⟩ := ModernClassifierMeasurement.bind_eq_ok success
      obtain ⟨tailResults, tailEq, rfl⟩ := map_eq_ok tail
      simp only [List.map_cons, collateBatch_entries collated,
        ih (index + 1) tailResults tailEq]

theorem collateFrom_exists {size : Nat} :
    ∀ (batches : List (RawBatch size)) (index : Nat),
      (∀ batch ∈ batches, 0 < batch.size) →
      ∃ results, collateFrom index batches = .ok results := by
  intro batches
  induction batches with
  | nil =>
      intro index _
      exact ⟨[], rfl⟩
  | cons batch rest ih =>
      intro index positive
      obtain ⟨result, collated⟩ := collateBatch_exists index batch
        (positive batch (by simp))
      obtain ⟨tail, tailEq⟩ := ih (index + 1)
        (fun entry member => positive entry (List.mem_cons_of_mem batch member))
      refine ⟨result :: tail, ?_⟩
      rw [collateFrom, collated, ModernClassifierMeasurement.ok_bind, tailEq] <;> rfl

/-- Every failure is the first failing collation, and every earlier batch succeeded. -/
theorem collateFrom_error {size : Nat} :
    ∀ (batches : List (RawBatch size)) (start : Nat) (failure : BatchFailure),
      collateFrom start batches = .error failure →
      ∃ (k : Nat) (batch : RawBatch size), batches[k]? = some batch ∧
        collateBatch (start + k) batch = .error failure ∧
        ∀ (j : Nat) (earlier : RawBatch size), j < k → batches[j]? = some earlier →
          ∃ result, collateBatch (start + j) earlier = .ok result := by
  intro batches
  induction batches with
  | nil =>
      intro start failure failed
      rw [collateFrom] at failed
      cases failed
  | cons batch rest ih =>
      intro start failure failed
      rw [collateFrom] at failed
      rcases ModernClassifierMeasurement.bind_eq_error failed with
        headFailed | ⟨result, collated, tailFailed⟩
      · refine ⟨0, batch, rfl, headFailed, ?_⟩
        intro j earlier below _
        exact absurd below (Nat.not_lt_zero j)
      · obtain ⟨k, failing, failingEq, failingResult, before⟩ :=
          ih (start + 1) failure (ModernClassifierMeasurement.map_eq_error tailFailed)
        refine ⟨k + 1, failing, failingEq, ?_, ?_⟩
        · have index : start + (k + 1) = start + 1 + k := by omega
          rw [index]
          exact failingResult
        · intro j earlier below earlierEq
          cases j with
          | zero =>
              rw [List.getElem?_cons_zero] at earlierEq
              cases earlierEq
              exact ⟨result, collated⟩
          | succ j =>
              rw [List.getElem?_cons_succ] at earlierEq
              obtain ⟨found, foundEq⟩ := before j earlier (by omega) earlierEq
              have index : start + (j + 1) = start + 1 + j := by omega
              rw [index]
              exact ⟨found, foundEq⟩

/-- The actual pinned batching followed by actual-length collation, retaining positions. -/
def trainingPass (data : Dataset) (name : String) (batchSize : Nat) :
    Except BatchFailure (List (TrainingBatch data.size)) :=
  ((SampleStream.batches name batchSize (indexed (stream data))).mapError
    BatchFailure.batching).bind fun batches => collateFrom 0 batches.toList

/-- The actual list consumed by the existing concrete seeded training sequences. -/
def trainingBatches (data : Dataset) (name : String) (batchSize : Nat) :
    Except BatchFailure (List DataBatch) :=
  (trainingPass data name batchSize).map fun batches => batches.map (TrainingBatch.data data)

theorem trainingPass_spec {data : Dataset} {name : String} {batchSize : Nat}
    {results : List (TrainingBatch data.size)}
    (success : trainingPass data name batchSize = .ok results) :
    ∃ batches, SampleStream.batches name batchSize (indexed (stream data)) = .ok batches ∧
      results.map TrainingBatch.entries = batches.toList := by
  obtain ⟨batches, batched, traversed⟩ :=
    ModernClassifierMeasurement.mapError_bind_eq_ok success
  exact ⟨batches, batched, collateFrom_entries batches.toList 0 results traversed⟩

private theorem emitted_collation_exists {data : Dataset} {name : String} {batchSize : Nat}
    {batches : Array (RawBatch data.size)}
    (batched : SampleStream.batches name batchSize (indexed (stream data)) = .ok batches) :
    ∃ results, collateFrom 0 batches.toList = .ok results := by
  apply collateFrom_exists
  intro batch member
  obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨below, same⟩ := List.getElem?_eq_some_iff.mp atIndex
  have below' : index < batches.size := by simpa only [Array.length_toList] using below
  have same' : batches[index] = batch := by
    simpa only [Array.getElem_toList] using same
  rw [← same']
  exact (batches_batch_size batched index below').1

/-- The only domain conditions for a supplied training pass are positive batch size and
nonempty data. Identity uniqueness is needed by evaluation, not by collation. -/
theorem trainingPass_success_iff (data : Dataset) (name : String) (batchSize : Nat) :
    (∃ results, trainingPass data name batchSize = .ok results) ↔
      0 < batchSize ∧ 0 < data.size := by
  constructor
  · rintro ⟨results, success⟩
    obtain ⟨batches, batched, _⟩ := trainingPass_spec success
    exact (batches_success_iff name batchSize (indexed (stream data))).mp ⟨batches, batched⟩
  · intro domain
    obtain ⟨batches, batched⟩ :=
      (batches_success_iff name batchSize (indexed (stream data))).mpr domain
    obtain ⟨results, traversed⟩ := emitted_collation_exists batched
    refine ⟨results, ?_⟩
    rw [trainingPass, batched, ModernClassifierMeasurement.ok_mapError,
      ModernClassifierMeasurement.ok_bind, traversed]

theorem trainingPass_batching_error {data : Dataset} {name : String} {batchSize : Nat}
    {message : String}
    (failed : SampleStream.batches name batchSize (indexed (stream data)) = .error message) :
    trainingPass data name batchSize = .error (.batching message) := by
  rw [trainingPass, failed, ModernClassifierMeasurement.error_mapError,
    ModernClassifierMeasurement.error_bind]

theorem trainingPass_zero (data : Dataset) (name : String) :
    trainingPass data name 0 = .error (.batching s!"{name}: batchSize must be > 0") :=
  trainingPass_batching_error (batches_zero name (indexed (stream data)))

theorem trainingPass_empty (data : Dataset) (name : String) (batchSize : Nat)
    (positive : 0 < batchSize) (empty : data.size = 0) :
    trainingPass data name batchSize = .error (.batching s!"{name}: empty sample stream") :=
  trainingPass_batching_error
    (batches_empty name batchSize (indexed (stream data)) positive empty)

/-- Every top-level failure is the actual library batching failure, with its exact message.
The nonempty emitted batches always collate at their own lengths. -/
theorem trainingPass_error {data : Dataset} {name : String} {batchSize : Nat}
    {failure : BatchFailure} (failed : trainingPass data name batchSize = .error failure) :
    ∃ message, SampleStream.batches name batchSize (indexed (stream data)) = .error message ∧
      failure = .batching message := by
  cases batched : SampleStream.batches name batchSize (indexed (stream data)) with
  | error message =>
      rw [trainingPass_batching_error batched] at failed
      exact ⟨message, rfl, (Except.error.inj failed).symm⟩
  | ok batches =>
      obtain ⟨results, traversed⟩ := emitted_collation_exists batched
      rw [trainingPass, batched, ModernClassifierMeasurement.ok_mapError,
        ModernClassifierMeasurement.ok_bind, traversed] at failed
      cases failed

/-- The entire retained sequence contains exactly the original indexed samples in order. -/
theorem trainingPass_coverage {data : Dataset} {name : String} {batchSize : Nat}
    {results : List (TrainingBatch data.size)}
    (success : trainingPass data name batchSize = .ok results) :
    (results.map TrainingBatch.entries).toArray.flatten =
      Array.ofFn (fun position : Fin data.size => (position, sample (data.entry position))) := by
  obtain ⟨batches, batched, saved⟩ := trainingPass_spec success
  rw [saved]
  change batches.flatten =
    Array.ofFn (fun position : Fin (stream data).size => (position, (stream data).get position))
  exact indexed_flatten batched

theorem trainingPass_list_coverage {data : Dataset} {name : String} {batchSize : Nat}
    {results : List (TrainingBatch data.size)}
    (success : trainingPass data name batchSize = .ok results) :
    (results.map fun batch => batch.entries.toList).flatten =
      List.ofFn (fun position : Fin data.size => (position, sample (data.entry position))) := by
  have covered := congrArg Array.toList (trainingPass_coverage success)
  simpa [Array.toList_flatten, List.map_map, Function.comp_def] using covered

/-- Original positions occur once and in order, irrespective of repeated sample values. -/
theorem trainingPass_positions {data : Dataset} {name : String} {batchSize : Nat}
    {results : List (TrainingBatch data.size)}
    (success : trainingPass data name batchSize = .ok results) :
    (results.map fun batch => batch.positions.toList).flatten = List.finRange data.size := by
  have covered := congrArg (List.map Prod.fst) (trainingPass_list_coverage success)
  simpa [List.map_flatten, List.map_map, List.map_ofFn, TrainingBatch.positions,
    Array.toList_map, List.finRange, Function.comp_def] using covered

/-- The complete supplied-data pass retains the original integer-label sequence. -/
theorem trainingPass_labels {data : Dataset} {name : String} {batchSize : Nat}
    {results : List (TrainingBatch data.size)}
    (success : trainingPass data name batchSize = .ok results) :
    (results.map fun batch => List.ofFn (batch.data data).labels).flatten =
      List.ofFn (fun position : Fin data.size => (data.entry position).label) := by
  have covered := congrArg
    (List.map (fun entry : Fin data.size × ImageSample [10] => (data.entry entry.1).label))
    (trainingPass_list_coverage success)
  simpa only [List.map_flatten, List.map_map, List.map_ofFn, Function.comp_def,
    TrainingBatch.labels_list] using covered

theorem trainingPass_count {data : Dataset} {name : String} {batchSize : Nat}
    {results : List (TrainingBatch data.size)}
    (success : trainingPass data name batchSize = .ok results) :
    results.length = (data.size + batchSize - 1) / batchSize := by
  obtain ⟨batches, batched, saved⟩ := trainingPass_spec success
  have lengths : results.length = batches.size := by
    calc
      results.length = (results.map TrainingBatch.entries).length :=
        (List.length_map (as := results) TrainingBatch.entries).symm
      _ = batches.toList.length :=
        congrArg (fun entries : List (RawBatch data.size) => entries.length) saved
      _ = batches.size := rfl
  exact lengths.trans (batches_count batched)

/-- Sizes sum to the number of supplied examples, including any shorter final batch. -/
theorem trainingPass_total_size {data : Dataset} {name : String} {batchSize : Nat}
    {results : List (TrainingBatch data.size)}
    (success : trainingPass data name batchSize = .ok results) :
    (results.map fun batch => (batch.data data).size).sum = data.size := by
  have lengths := congrArg List.length (trainingPass_list_coverage success)
  change (results.map fun batch => batch.entries.toList.length).sum = data.size
  simpa only [List.length_flatten, List.map_map, Function.comp_def,
    List.length_ofFn] using lengths

/-- At batch index `index`, the actual retained input is the library's emitted batch. -/
theorem trainingPass_batch {data : Dataset} {name : String} {batchSize : Nat}
    {results : List (TrainingBatch data.size)}
    (success : trainingPass data name batchSize = .ok results)
    (index : Nat) (below : index < results.length) :
    ∃ (batches : Array (RawBatch data.size)) (inside : index < batches.size),
      SampleStream.batches name batchSize (indexed (stream data)) = .ok batches ∧
      results[index].entries = batches[index] := by
  obtain ⟨batches, batched, saved⟩ := trainingPass_spec success
  have lengths : results.length = batches.size := by
    calc
      results.length = (results.map TrainingBatch.entries).length :=
        (List.length_map (as := results) TrainingBatch.entries).symm
      _ = batches.toList.length :=
        congrArg (fun entries : List (RawBatch data.size) => entries.length) saved
      _ = batches.size := rfl
  have inside : index < batches.size := by omega
  refine ⟨batches, inside, batched, ?_⟩
  have same := List.getElem_of_eq saved (i := index) (by simpa using below)
  simp only [List.getElem_map] at same
  change results[index].entries = batches[index] at same
  exact same

theorem trainingPass_batch_size {data : Dataset} {name : String} {batchSize : Nat}
    {results : List (TrainingBatch data.size)}
    (success : trainingPass data name batchSize = .ok results)
    (index : Nat) (below : index < results.length) :
    0 < (results[index].data data).size ∧ (results[index].data data).size ≤ batchSize := by
  obtain ⟨batches, inside, batched, same⟩ := trainingPass_batch success index below
  change 0 < results[index].entries.size ∧ results[index].entries.size ≤ batchSize
  rw [same]
  exact batches_batch_size batched index inside

/-- Each retained row has its exact original position and the sample generated there. -/
theorem trainingPass_entry {data : Dataset} {name : String} {batchSize : Nat}
    {results : List (TrainingBatch data.size)}
    (success : trainingPass data name batchSize = .ok results)
    (index : Nat) (below : index < results.length)
    (row : Fin results[index].entries.size) :
    ∃ position : index * batchSize + row.val < data.size,
      results[index].entries[row] =
        (⟨index * batchSize + row.val, position⟩,
          sample (data.entry ⟨index * batchSize + row.val, position⟩)) := by
  obtain ⟨batches, inside, batched, same⟩ := trainingPass_batch success index below
  have rowInside : row.val < batches[index].size := by
    rw [← same]
    exact row.isLt
  obtain ⟨position, entry⟩ := indexed_batches_getElem batched index row.val inside rowInside
  change index * batchSize + row.val < data.size at position
  change batches[index][row.val] =
    (⟨index * batchSize + row.val, position⟩,
      sample (data.entry ⟨index * batchSize + row.val, position⟩)) at entry
  refine ⟨position, ?_⟩
  change results[index].entries[row.val] =
    (⟨index * batchSize + row.val, position⟩,
      sample (data.entry ⟨index * batchSize + row.val, position⟩))
  have selected := List.getElem_of_eq (congrArg Array.toList same)
    (i := row.val) row.isLt
  change results[index].entries[row.val] = batches[index][row.val] at selected
  exact selected.trans entry

/-- Images, integer labels, collated targets and objective targets all refer to the same
original entry. No image equality is used to identify its position. -/
theorem trainingPass_row {data : Dataset} {name : String} {batchSize : Nat}
    {results : List (TrainingBatch data.size)}
    (success : trainingPass data name batchSize = .ok results)
    (index : Nat) (below : index < results.length)
    (row : Fin results[index].entries.size) :
    ∃ position : index * batchSize + row.val < data.size,
      let original : Fin data.size := ⟨index * batchSize + row.val, position⟩
      results[index].positions[row.val]? = some original ∧
      (results[index].data data).labels row = (data.entry original).label ∧
      TorchLean.Tensor.unstack (results[index].data data).images row =
        classifierImage (data.entry original).image ∧
      TorchLean.Tensor.unstack results[index].tensors.target row =
        oneHotRow (data.entry original).label ∧
      TorchLean.Tensor.unstack (oneHotTargets (results[index].data data).labels) row =
        oneHotRow (data.entry original).label := by
  obtain ⟨position, entry⟩ := trainingPass_entry success index below row
  refine ⟨position, ?_⟩
  dsimp only
  have label : (results[index].data data).labels row =
      (data.entry ⟨index * batchSize + row.val, position⟩).label := by
    change (data.entry (results[index].entries[row].1)).label = _
    rw [entry]
  refine ⟨?_, label, ?_, ?_, ?_⟩
  · rw [TrainingBatch.positions, Array.getElem?_map,
      Array.getElem?_eq_getElem row.isLt]
    change some (results[index].entries[row].1) =
      some ⟨index * batchSize + row.val, position⟩
    rw [entry]
  · rw [TrainingBatch.image_row, entry] <;> rfl
  · rw [TrainingBatch.target_row, entry] <;> rfl
  · exact (ModernClassifierObjective.oneHotTargets_row
      (results[index].data data).labels row).trans (congrArg oneHotRow label)

/-- Success of the concrete `DataBatch` adapter is exactly a generated retained pass and its
data projection. This relation is derived from the computation, not an input assumption. -/
theorem trainingBatches_ok_iff {data : Dataset} {name : String} {batchSize : Nat}
    {batches : List DataBatch} :
    trainingBatches data name batchSize = .ok batches ↔
      ∃ retained, trainingPass data name batchSize = .ok retained ∧
        retained.map (TrainingBatch.data data) = batches := by
  constructor
  · exact map_eq_ok
  · rintro ⟨retained, success, rfl⟩
    rw [trainingBatches, success] <;> rfl

/-- Projection cannot replace or suppress a failure. -/
theorem trainingBatches_error_iff {data : Dataset} {name : String} {batchSize : Nat}
    {failure : BatchFailure} :
    trainingBatches data name batchSize = .error failure ↔
      trainingPass data name batchSize = .error failure := by
  constructor
  · exact ModernClassifierMeasurement.map_eq_error
  · intro failed
    rw [trainingBatches, failed] <;> rfl

theorem trainingBatches_success_iff (data : Dataset) (name : String) (batchSize : Nat) :
    (∃ batches, trainingBatches data name batchSize = .ok batches) ↔
      0 < batchSize ∧ 0 < data.size := by
  constructor
  · rintro ⟨batches, success⟩
    obtain ⟨retained, generated, _⟩ := trainingBatches_ok_iff.mp success
    exact (trainingPass_success_iff data name batchSize).mp ⟨retained, generated⟩
  · intro domain
    obtain ⟨retained, generated⟩ := (trainingPass_success_iff data name batchSize).mpr domain
    exact ⟨_, trainingBatches_ok_iff.mpr ⟨retained, generated, rfl⟩⟩

/-- The consumed data list has the library batch count and exactly the supplied sample count. -/
theorem trainingBatches_sizes {data : Dataset} {name : String} {batchSize : Nat}
    {batches : List DataBatch} (success : trainingBatches data name batchSize = .ok batches) :
    batches.length = (data.size + batchSize - 1) / batchSize ∧
      (batches.map DataBatch.size).sum = data.size := by
  obtain ⟨retained, generated, rfl⟩ := trainingBatches_ok_iff.mp success
  constructor
  · simpa only [List.length_map] using trainingPass_count generated
  · simpa only [List.map_map, Function.comp_def] using trainingPass_total_size generated

/-- The actual consumed label list is the dataset's entire label sequence, without filtering. -/
theorem trainingBatches_labels {data : Dataset} {name : String} {batchSize : Nat}
    {batches : List DataBatch} (success : trainingBatches data name batchSize = .ok batches) :
    (batches.map fun batch => List.ofFn batch.labels).flatten =
      List.ofFn (fun position : Fin data.size => (data.entry position).label) := by
  obtain ⟨retained, generated, rfl⟩ := trainingBatches_ok_iff.mp success
  simpa only [List.map_map, Function.comp_def] using trainingPass_labels generated

end ModernClassifierLabelledData
