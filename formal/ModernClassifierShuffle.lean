import ModernClassifierLabelledData
import Init.Data.Vector.Perm
import ModernClassifierShufflePermutation

/-!
Concrete shuffled preparation of the supplied labelled dataset. Original positions
remain paired with their samples through the pinned shuffle, epoch batching and
actual-length collation. The loader retains its original source between passes.
No stochastic independence, uniform distribution, historical randperm equivalence,
or identification of a supplied pass with a paper epoch is asserted.
-/

namespace ModernClassifierShuffle

open TorchLean.Data
open ModernClassifierLabelledData
open ModernClassifierMeasurement (ImageSample classifierImage)
open ModernClassifierSeededSequence (DataBatch)
open ModernEvaluationBatchCoverage

/-- The actual qsort preserves multiplicities for every comparator, including tied keys. -/
theorem qsort_perm {α : Type} (as : Array α) (lt : α → α → Bool)
    (lo : Nat := 0) (hi : Nat := as.size - 1) :
    Array.Perm (as.qsort lt lo hi) as := by
  exact ModernClassifierShufflePermutation.qsort_perm as lt lo hi

/-- The exact LCG transition used locally by the pinned shuffle. -/
def next (state : Nat) : Nat := (1103515245 * state + 12345) % 2147483648

/-- The pinned shuffle's fold step, retaining the state and keyed-position accumulator. -/
def keyStep {α : Type} : (Nat × Array (Nat × α)) → α →
    Nat × Array (Nat × α) :=
  fun (state, acc) index =>
    let state' := next state
    (state', acc.push (state', index))

/-- The exact original-position fold occurring before the pinned qsort. -/
def keyed (size seed : Nat) : Nat × Array (Nat × Fin size) :=
  (Array.ofFn (id : Fin size → Fin size)).foldl keyStep (seed, #[])

/-- The actual keyed qsort's original-position order, not an alternative permutation. -/
def positions (size seed : Nat) : Array (Fin size) :=
  ((keyed size seed).2.qsort (fun x y => x.1 < y.1)).map Prod.snd

private theorem keyFold_spec {α : Type} (xs : List α) (seed : Nat)
    (acc : Array (Nat × α)) :
    (xs.foldl keyStep (seed, acc)).1 = Nat.iterate next xs.length seed ∧
      (xs.foldl keyStep (seed, acc)).2.toList.map Prod.snd =
        acc.toList.map Prod.snd ++ xs := by
  induction xs generalizing seed acc with
  | nil => exact ⟨rfl, by simp⟩
  | cons x xs ih =>
    dsimp only [List.foldl_cons, keyStep]
    obtain ⟨state, saved⟩ := ih (next seed) (acc.push (next seed, x))
    constructor
    · simpa only [List.length_cons, Function.iterate_succ_apply] using state
    · simpa only [Array.toList_push, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append] using saved

private theorem keyed_spec (size seed : Nat) :
    (keyed size seed).1 = Nat.iterate next size seed ∧
      (keyed size seed).2.toList.map Prod.snd = List.finRange size := by
  have folded : (keyed size seed).1 = Nat.iterate next size seed ∧
      (keyed size seed).2.toList.map Prod.snd = List.ofFn (id : Fin size → Fin size) := by
    simpa only [keyed, ← Array.foldl_toList, Array.toList_ofFn, List.length_ofFn,
      Array.toList_empty, List.map_nil, List.nil_append] using
      keyFold_spec ((Array.ofFn (id : Fin size → Fin size)).toList) seed #[]
  have indices : List.ofFn (id : Fin size → Fin size) = List.finRange size := rfl
  exact ⟨folded.1, Eq.trans folded.2 indices⟩

theorem positions_perm (size seed : Nat) :
    (positions size seed).toList.Perm (List.finRange size) := by
  have perm := (qsort_perm (keyed size seed).2 (fun x y => x.1 < y.1)).toList.map Prod.snd
  rw [(keyed_spec size seed).2] at perm
  simpa only [positions, Array.toList_map] using perm

theorem positions_size (size seed : Nat) : (positions size seed).size = size := by
  simpa using (positions_perm size seed).length_eq

/-- Definitional correspondence with the pinned library shuffle. -/
theorem shuffle_eq {α : Type} (seed : Nat) (source : SampleStream α) :
    SampleStream.shuffle seed source =
      { nextSeed := (keyed source.size seed).1,
        stream := SampleStream.fromFunction (positions source.size seed).size
          fun row => source.get (positions source.size seed)[row] } := rfl

theorem shuffle_nextSeed {α : Type} (seed : Nat) (source : SampleStream α) :
    (SampleStream.shuffle seed source).nextSeed = Nat.iterate next source.size seed := by
  rw [shuffle_eq]
  exact (keyed_spec source.size seed).1

theorem shuffle_size {α : Type} (seed : Nat) (source : SampleStream α) :
    (SampleStream.shuffle seed source).stream.size = source.size := by
  rw [shuffle_eq]
  exact positions_size source.size seed

theorem shuffle_toArray {α : Type} (seed : Nat) (source : SampleStream α) :
    (SampleStream.shuffle seed source).stream.toArray =
      (positions source.size seed).map source.get := by
  rw [shuffle_eq]
  apply Array.ext
  · simp [SampleStream.toArray, SampleStream.fromFunction]
  · intro i hi hj
    simp [SampleStream.toArray, SampleStream.fromFunction]

/-- The selected library loader on the existing original-position indexed source. -/
def loader (data : Dataset) (batchSize seed : Nat) :
    EpochLoader (Fin data.size × ImageSample [10]) :=
  EpochLoader.fromStream (indexed (stream data)) batchSize true seed false

/-- The actual returned loader and ordered batches retaining original positions. -/
structure PreparedPass (data : Dataset) where
  nextLoader : EpochLoader (Fin data.size × ImageSample [10])
  batches : List (TrainingBatch data.size)

/-- The existing adapter supplies the concrete images and original-position labels. -/
def PreparedPass.data {data : Dataset} (result : PreparedPass data) : List DataBatch :=
  result.batches.map (TrainingBatch.data data)

/-- The library epoch operation followed by the existing ordered collation. -/
def prepare (data : Dataset) (name : String) (batchSize seed : Nat) :
    Except BatchFailure (PreparedPass data) :=
  ((EpochLoader.nextEpoch name (loader data batchSize seed)).mapError
    BatchFailure.batching).bind fun epoch =>
      (collateFrom 0 epoch.batches.toList).map fun batches =>
        { nextLoader := epoch.nextLoader, batches }

/-- The selected epoch keeps all batches and changes only the original loader's seed. -/
theorem nextEpoch_eq (data : Dataset) (name : String) (batchSize seed : Nat) :
    EpochLoader.nextEpoch name (loader data batchSize seed) =
      (SampleStream.batches name batchSize
        (SampleStream.shuffle seed (indexed (stream data))).stream).map fun batches =>
          ({ nextLoader := loader data batchSize
              (SampleStream.shuffle seed (indexed (stream data))).nextSeed,
             batches } : Epoch (EpochLoader (Fin data.size × ImageSample [10]))
              (RawBatch data.size)) := by
  have nextEpochFromSource {α : Type} (source : SampleStream α) :
      EpochLoader.nextEpoch name (EpochLoader.fromStream source batchSize true seed false) =
        (SampleStream.batches name batchSize (SampleStream.shuffle seed source).stream).map
          (fun raw => (⟨EpochLoader.fromStream source batchSize true
            (SampleStream.shuffle seed source).nextSeed false, raw⟩ :
              Epoch (EpochLoader α) (Array α))) := by
    cases returned : SampleStream.batches name batchSize
        (SampleStream.shuffle seed source).stream <;>
      simp [EpochLoader.nextEpoch, EpochLoader.fromStream, returned, Except.map]
  exact nextEpochFromSource (α := Fin data.size × ImageSample [10]) (indexed (stream data))

theorem prepare_eq (data : Dataset) (name : String) (batchSize seed : Nat) :
    prepare data name batchSize seed =
      ((SampleStream.batches name batchSize
        (SampleStream.shuffle seed (indexed (stream data))).stream).mapError
          BatchFailure.batching).bind fun raw =>
            (collateFrom 0 raw.toList).map fun batches =>
              ({ nextLoader := loader data batchSize
                  (SampleStream.shuffle seed (indexed (stream data))).nextSeed,
                 batches } : PreparedPass data) := by
  rw [prepare, nextEpoch_eq]
  cases SampleStream.batches name batchSize
    (SampleStream.shuffle seed (indexed (stream data))).stream <;> rfl

theorem prepare_of_batches {data : Dataset} {name : String} {batchSize seed : Nat}
    {raw : Array (RawBatch data.size)} {batches : List (TrainingBatch data.size)}
    (batched : SampleStream.batches name batchSize
      (SampleStream.shuffle seed (indexed (stream data))).stream = .ok raw)
    (collated : collateFrom 0 raw.toList = .ok batches) :
    prepare data name batchSize seed =
      .ok ⟨loader data batchSize (Nat.iterate next data.size seed), batches⟩ := by
  have expanded := prepare_eq data name batchSize seed
  dsimp only [indexed, stream, SampleStream.fromFunction] at expanded batched
  rw [expanded, batched, ModernClassifierMeasurement.ok_mapError,
    ModernClassifierMeasurement.ok_bind, collated]
  rw [shuffle_nextSeed]
  rfl

/-- Every retained batch is exactly an emitted batch, and the next loader is the actual one. -/
theorem prepare_spec {data : Dataset} {name : String} {batchSize seed : Nat}
    {result : PreparedPass data} (success : prepare data name batchSize seed = .ok result) :
    ∃ raw : Array (RawBatch data.size),
      SampleStream.batches name batchSize
        (SampleStream.shuffle seed (indexed (stream data))).stream = .ok raw ∧
      result.batches.map TrainingBatch.entries = raw.toList ∧
      result.nextLoader = loader data batchSize (Nat.iterate next data.size seed) := by
  rw [prepare_eq] at success
  obtain ⟨raw, batched, collated⟩ :=
    ModernClassifierMeasurement.mapError_bind_eq_ok success
  obtain ⟨batches, returned, rfl⟩ := map_eq_ok collated
  refine ⟨raw, batched, collateFrom_entries raw.toList 0 batches returned, ?_⟩
  rw [shuffle_nextSeed]
  rfl

theorem prepare_nextLoader {data : Dataset} {name : String} {batchSize seed : Nat}
    {result : PreparedPass data} (success : prepare data name batchSize seed = .ok result) :
    result.nextLoader = loader data batchSize (Nat.iterate next data.size seed) := by
  obtain ⟨_, _, _, nextLoader⟩ := prepare_spec success
  exact nextLoader

theorem prepare_nextSeed {data : Dataset} {name : String} {batchSize seed : Nat}
    {result : PreparedPass data} (success : prepare data name batchSize seed = .ok result) :
    result.nextLoader.seed = Nat.iterate next data.size seed := by
  rw [prepare_nextLoader success]
  rfl

/-- The next pass starts from the original source, not the previously permuted stream. -/
theorem prepare_source {data : Dataset} {name : String} {batchSize seed : Nat}
    {result : PreparedPass data} (success : prepare data name batchSize seed = .ok result) :
    result.nextLoader.samples = indexed (stream data) ∧
      result.nextLoader.batchSize = batchSize ∧
      result.nextLoader.shuffle = true ∧ result.nextLoader.dropLast = false := by
  rw [prepare_nextLoader success]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Ordered coverage uses the actual qsort order and retains the short final batch. -/
theorem prepare_coverage {data : Dataset} {name : String} {batchSize seed : Nat}
    {result : PreparedPass data} (success : prepare data name batchSize seed = .ok result) :
    (result.batches.map TrainingBatch.entries).toArray.flatten =
      (positions data.size seed).map fun original => (original, sample (data.entry original)) := by
  obtain ⟨raw, batched, saved, _⟩ := prepare_spec success
  rw [saved]
  change raw.flatten = _
  have flattened := batches_flatten batched
  have ordered := shuffle_toArray seed (indexed (stream data))
  dsimp only [indexed, stream, SampleStream.fromFunction] at flattened ordered
  exact Eq.trans flattened ordered

theorem prepare_list_coverage {data : Dataset} {name : String} {batchSize seed : Nat}
    {result : PreparedPass data} (success : prepare data name batchSize seed = .ok result) :
    (result.batches.map fun batch => batch.entries.toList).flatten =
      (positions data.size seed).toList.map fun original =>
        (original, sample (data.entry original)) := by
  have covered := congrArg Array.toList (prepare_coverage success)
  simpa only [Array.toList_flatten, Array.toList_map, List.toList_toArray,
    List.map_map, Function.comp_def] using covered

/-- Every original position occurs once, even when images, labels or sort keys coincide. -/
theorem prepare_positions {data : Dataset} {name : String} {batchSize seed : Nat}
    {result : PreparedPass data} (success : prepare data name batchSize seed = .ok result) :
    ((result.batches.map fun batch => batch.positions.toList).flatten).Perm
      (List.finRange data.size) := by
  have covered := congrArg (List.map Prod.fst) (prepare_list_coverage success)
  have ordered : (result.batches.map fun batch => batch.positions.toList).flatten =
      (positions data.size seed).toList := by
    simpa only [List.map_flatten, List.map_map, Function.comp_def,
      TrainingBatch.positions, Array.toList_map, List.map_id_fun', id_eq] using covered
  rw [ordered]
  exact positions_perm data.size seed

theorem prepare_count {data : Dataset} {name : String} {batchSize seed : Nat}
    {result : PreparedPass data} (success : prepare data name batchSize seed = .ok result) :
    result.batches.length = (data.size + batchSize - 1) / batchSize := by
  obtain ⟨raw, batched, saved, _⟩ := prepare_spec success
  have lengths : result.batches.length = raw.size := by
    simpa only [List.length_map, Array.length_toList] using congrArg List.length saved
  have counted := batches_count batched
  rw [shuffle_size] at counted
  exact lengths.trans counted

theorem prepare_batch_size {data : Dataset} {name : String} {batchSize seed : Nat}
    {result : PreparedPass data} (success : prepare data name batchSize seed = .ok result)
    (index : Nat) (below : index < result.batches.length) :
    0 < (result.batches[index].data data).size ∧
      (result.batches[index].data data).size ≤ batchSize := by
  obtain ⟨raw, batched, saved, _⟩ := prepare_spec success
  have lengths : result.batches.length = raw.size := by
    simpa only [List.length_map, Array.length_toList] using congrArg List.length saved
  have inside : index < raw.size := by omega
  have same := List.getElem_of_eq saved (i := index) (by simpa using below)
  simp only [List.getElem_map] at same
  change result.batches[index].entries = raw[index] at same
  change 0 < result.batches[index].entries.size ∧ result.batches[index].entries.size ≤ batchSize
  rw [same]
  exact batches_batch_size batched index inside

theorem prepare_total_size {data : Dataset} {name : String} {batchSize seed : Nat}
    {result : PreparedPass data} (success : prepare data name batchSize seed = .ok result) :
    (result.batches.map fun batch => (batch.data data).size).sum = data.size := by
  have lengths := congrArg List.length (prepare_list_coverage success)
  change (result.batches.map fun batch => batch.entries.toList.length).sum = data.size
  simpa only [List.length_flatten, List.map_map, Function.comp_def, List.length_map,
    Array.length_toList, positions_size] using lengths

theorem prepare_sizes {data : Dataset} {name : String} {batchSize seed : Nat}
    {result : PreparedPass data} (success : prepare data name batchSize seed = .ok result) :
    result.data.length = (data.size + batchSize - 1) / batchSize ∧
      (result.data.map DataBatch.size).sum = data.size := by
  constructor
  · simpa only [PreparedPass.data, List.length_map] using prepare_count success
  · simpa only [PreparedPass.data, List.map_map, Function.comp_def] using
      prepare_total_size success

/-- Each retained row's sample was generated at its retained original position. -/
theorem prepare_entry {data : Dataset} {name : String} {batchSize seed : Nat}
    {result : PreparedPass data} (success : prepare data name batchSize seed = .ok result)
    (index : Nat) (below : index < result.batches.length)
    (row : Fin result.batches[index].entries.size) :
    result.batches[index].entries[row].2 =
      sample (data.entry result.batches[index].entries[row].1) := by
  have batchMem : result.batches[index] ∈ result.batches := List.getElem_mem below
  have rowMem : result.batches[index].entries[row] ∈
      result.batches[index].entries.toList := by
    exact Array.getElem_mem_toList row.isLt
  have member : result.batches[index].entries[row] ∈
      (result.batches.map fun batch => batch.entries.toList).flatten :=
    List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, batchMem, rfl⟩, rowMem⟩
  rw [prepare_list_coverage success] at member
  obtain ⟨original, _, same⟩ := List.mem_map.mp member
  rw [← same]

/-- Input image, integer label, collated target and objective target share one position. -/
theorem prepare_row {data : Dataset} {name : String} {batchSize seed : Nat}
    {result : PreparedPass data} (success : prepare data name batchSize seed = .ok result)
    (index : Nat) (below : index < result.batches.length)
    (row : Fin result.batches[index].entries.size) :
    let batch := result.batches[index]
    let original := batch.entries[row].1
    (batch.data data).labels row = (data.entry original).label ∧
      TorchLean.Tensor.unstack (batch.data data).images row =
        classifierImage (data.entry original).image ∧
      TorchLean.Tensor.unstack batch.tensors.target row =
        ModernClassifierObjective.oneHotRow (data.entry original).label ∧
      TorchLean.Tensor.unstack
        (ModernClassifierObjective.oneHotTargets (batch.data data).labels) row =
        ModernClassifierObjective.oneHotRow (data.entry original).label := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [TrainingBatch.image_row, prepare_entry success index below row]
    rfl
  · rw [TrainingBatch.target_row, prepare_entry success index below row]
    rfl
  · exact ModernClassifierObjective.oneHotTargets_row
      (result.batches[index].data data).labels row

private theorem emitted_collations {data : Dataset} {name : String} {batchSize seed : Nat}
    {raw : Array (RawBatch data.size)}
    (batched : SampleStream.batches name batchSize
      (SampleStream.shuffle seed (indexed (stream data))).stream = .ok raw) :
    ∃ batches, collateFrom 0 raw.toList = .ok batches := by
  apply collateFrom_exists
  intro batch member
  obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨below, same⟩ := List.getElem?_eq_some_iff.mp atIndex
  have below' : index < raw.size := by simpa only [Array.length_toList] using below
  have same' : raw[index] = batch := by simpa only [Array.getElem_toList] using same
  rw [← same']
  exact (batches_batch_size batched index below').1

theorem prepare_success_iff (data : Dataset) (name : String) (batchSize seed : Nat) :
    (∃ result, prepare data name batchSize seed = .ok result) ↔
      0 < batchSize ∧ 0 < data.size := by
  constructor
  · rintro ⟨result, success⟩
    obtain ⟨raw, batched, _, _⟩ := prepare_spec success
    have domain := (batches_success_iff name batchSize
      (SampleStream.shuffle seed (indexed (stream data))).stream).mp ⟨raw, batched⟩
    simpa only [shuffle_size, indexed, stream, SampleStream.fromFunction] using domain
  · intro domain
    obtain ⟨raw, batched⟩ := (batches_success_iff name batchSize
      (SampleStream.shuffle seed (indexed (stream data))).stream).mpr
        (by simpa only [shuffle_size, indexed, stream, SampleStream.fromFunction] using domain)
    obtain ⟨batches, collated⟩ := emitted_collations batched
    exact ⟨_, prepare_of_batches batched collated⟩

theorem prepare_batching_error {data : Dataset} {name : String} {batchSize seed : Nat}
    {message : String}
    (failed : SampleStream.batches name batchSize
      (SampleStream.shuffle seed (indexed (stream data))).stream = .error message) :
    prepare data name batchSize seed = .error (.batching message) := by
  rw [prepare_eq, failed, ModernClassifierMeasurement.error_mapError,
    ModernClassifierMeasurement.error_bind]

theorem prepare_zero (data : Dataset) (name : String) (seed : Nat) :
    prepare data name 0 seed = .error (.batching s!"{name}: batchSize must be > 0") :=
  prepare_batching_error (batches_zero name _)

theorem prepare_empty (data : Dataset) (name : String) (batchSize seed : Nat)
    (positive : 0 < batchSize) (empty : data.size = 0) :
    prepare data name batchSize seed = .error (.batching s!"{name}: empty sample stream") :=
  prepare_batching_error (batches_empty name batchSize _ positive
    (by rw [shuffle_size]; exact empty))

theorem prepare_error {data : Dataset} {name : String} {batchSize seed : Nat}
    {failure : BatchFailure} (failed : prepare data name batchSize seed = .error failure) :
    ∃ message, SampleStream.batches name batchSize
      (SampleStream.shuffle seed (indexed (stream data))).stream = .error message ∧
      failure = .batching message := by
  cases batched : SampleStream.batches name batchSize
      (SampleStream.shuffle seed (indexed (stream data))).stream with
  | error message =>
    rw [prepare_batching_error batched] at failed
    exact ⟨message, rfl, (Except.error.inj failed).symm⟩
  | ok raw =>
    obtain ⟨batches, collated⟩ := emitted_collations batched
    rw [prepare_of_batches batched collated] at failed
    cases failed

/-- Calling the returned loader consumes precisely its updated seed and original source. -/
theorem nextEpoch_returned {data : Dataset} {name : String} {batchSize seed : Nat}
    {result : PreparedPass data} (success : prepare data name batchSize seed = .ok result)
    (nextName : String) :
    EpochLoader.nextEpoch nextName result.nextLoader =
      EpochLoader.nextEpoch nextName
        (loader data batchSize (Nat.iterate next data.size seed)) := by
  rw [prepare_nextLoader success]

theorem two_pass_seeds {data : Dataset} {firstName secondName : String}
    {batchSize seed : Nat} {first second : PreparedPass data}
    (firstReturned : prepare data firstName batchSize seed = .ok first)
    (secondReturned : prepare data secondName batchSize first.nextLoader.seed = .ok second) :
    second.nextLoader.seed = Nat.iterate next data.size (Nat.iterate next data.size seed) := by
  rw [prepare_nextSeed secondReturned, prepare_nextSeed firstReturned]

end ModernClassifierShuffle
