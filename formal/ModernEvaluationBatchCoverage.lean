import NN.Data.SampleStream

/-!
Coverage of a complete evaluation sample sequence by the pinned library
batching operation `TorchLean.Data.SampleStream.batches` and by the epoch
loader `TorchLean.Data.EpochLoader.nextEpoch` with shuffling and final-batch
dropping disabled.

**Batching.** For a positive maximum batch size `k` and a stream of `N > 0`
samples, the library emits `(N + k - 1) / k` batches, the `i`-th being
`stream.toArray.extract (i * k) (min ((i + 1) * k) N)`. Their concatenation
is exactly `stream.toArray`: the same samples, in the same order, each exactly
as often as in the stream (`batches_flatten`). Every emitted batch is nonempty
and has at most `k` samples (`batches_batch_size`), and entry `j` of batch `i`
is sample `i * k + j` (`batches_getElem`). A zero maximum size is rejected;
with a positive maximum size, an empty stream is rejected with its own message
(`batches_zero`, `batches_empty`). These are the only failures
(`batches_success_iff`).

**Epoch loader.** With `shuffle = false` and `dropLast = false`, one epoch is
the library batch sequence of the loader's original samples, every failure of
`SampleStream.batches` is returned unchanged, and the next loader equals the
given loader, so its seed and configuration are unchanged
(`nextEpoch_sequential`, `nextEpoch_sequential_coverage`). Shuffling, its
generator and its distribution are not modeled, and nothing is proved about
the `dropLast = true` route used by the fixed-size `Data.Loader.nextEpoch`.

**Positions.** `indexed` pairs each sample with its own original position,
using the library constructor `SampleStream.fromFunction`. Applied to that
stream, the concatenated batches are exactly `(t, stream.get t)` for every
position `t` in order (`indexed_flatten`). Two positions holding equal sample
values or labels therefore remain two distinct retained entries
(`indexed_equal_values_retained`).

**Not established.** Image collation into tensors, preprocessing, class
encoding, the classifier output, provenance of the evaluated checkpoint,
actual dataset bytes and any training execution. A later application step must
collate each nonempty batch, evaluate the designated classifier at that batch's
length and place each row at its retained position for the existing collector.
This variable-length composition, including the short final batch, remains
unproved here.
-/

namespace ModernEvaluationBatchCoverage

open TorchLean.Data

variable {α : Type}

/-! ### Arithmetic of the library batch count -/

/-- The library count `(size + batchSize - 1) / batchSize` of batches covers every sample. -/
theorem size_le_count_mul (size batchSize : Nat) (positive : 0 < batchSize) :
    size ≤ (size + batchSize - 1) / batchSize * batchSize := by
  have division := Nat.div_add_mod (size + batchSize - 1) batchSize
  have remainder := Nat.mod_lt (size + batchSize - 1) positive
  have commuted := Nat.mul_comm ((size + batchSize - 1) / batchSize) batchSize
  omega

/-- Every batch index below the library count starts inside a nonempty stream. -/
theorem start_lt_size (size batchSize index : Nat) (positive : 0 < batchSize)
    (nonempty : 0 < size) (below : index < (size + batchSize - 1) / batchSize) :
    index * batchSize < size := by
  have division := Nat.div_add_mod (size + batchSize - 1) batchSize
  have commuted := Nat.mul_comm ((size + batchSize - 1) / batchSize) batchSize
  have bounded : (index + 1) * batchSize ≤ (size + batchSize - 1) / batchSize * batchSize :=
    Nat.mul_le_mul_right batchSize (by omega)
  have expanded : (index + 1) * batchSize = index * batchSize + batchSize := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ### Concatenation of consecutive extracts -/

/-- Consecutive extracts with the library's bounds concatenate to the prefix of `xs` of
length `min (count * batchSize) xs.size`. -/
theorem flatten_extracts (xs : Array α) (batchSize count : Nat) :
    ((Array.range count).map fun i =>
        xs.extract (i * batchSize) (min ((i + 1) * batchSize) xs.size)).flatten =
      xs.extract 0 (min (count * batchSize) xs.size) := by
  induction count with
  | zero =>
      have empty : ((Array.range 0).map fun i =>
          xs.extract (i * batchSize) (min ((i + 1) * batchSize) xs.size)) = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        simp
      rw [empty, Array.flatten_empty]
      simp
  | succ m ih =>
      rw [Array.range_succ (n := m)]
      simp only [Array.map_append, Array.flatten_append, Array.map_singleton,
        Array.flatten_singleton, ih]
      have expanded : (m + 1) * batchSize = m * batchSize + batchSize := by
        rw [Nat.add_mul, Nat.one_mul]
      by_cases inside : m * batchSize ≤ xs.size
      · rw [Nat.min_eq_left inside, Array.extract_append_extract]
        first
          | (congr 1 <;> omega)
          | rw [Nat.zero_min,
              Nat.max_eq_right (by omega : m * batchSize ≤ min ((m + 1) * batchSize) xs.size)]
      · have past : xs.size ≤ m * batchSize := by omega
        have empty : xs.extract (m * batchSize) (min ((m + 1) * batchSize) xs.size) = #[] :=
          Array.extract_eq_empty_of_le (by omega)
        rw [Nat.min_eq_right past, empty, Array.append_empty,
          Nat.min_eq_right (by omega : xs.size ≤ (m + 1) * batchSize)]

/-! ### The library batching operation -/

/-- A positive maximum batch size and a nonempty stream reach the library's success
branch, whose value is written exactly as in the library. -/
theorem batches_eq_ok (name : String) (batchSize : Nat) (stream : SampleStream α)
    (positive : 0 < batchSize) (nonempty : 0 < stream.size) :
    SampleStream.batches name batchSize stream =
      .ok ((Array.range ((stream.size + batchSize - 1) / batchSize)).map fun i =>
        stream.toArray.extract (i * batchSize)
          (min ((i + 1) * batchSize) stream.toArray.size)) := by
  have nonzero : batchSize ≠ 0 := by omega
  have size : stream.size ≠ 0 := by omega
  have notEmpty : ¬ (stream.isEmpty = true) := by
    simp [SampleStream.isEmpty, size]
  first
    | (unfold SampleStream.batches; rw [if_neg nonzero, if_neg notEmpty]; try rfl; done)
    | (simp only [SampleStream.batches, if_neg nonzero, if_neg notEmpty]; done)
    | (simp [SampleStream.batches, nonzero, notEmpty]; done)

/-- A zero maximum batch size is rejected with the library's message, for every stream. -/
theorem batches_zero (name : String) (stream : SampleStream α) :
    SampleStream.batches name 0 stream = .error s!"{name}: batchSize must be > 0" := by
  first
    | rfl
    | (unfold SampleStream.batches; rw [if_pos rfl]; done)
    | (simp [SampleStream.batches]; done)

/-- With a positive maximum batch size, an empty stream is rejected with the library's
message. -/
theorem batches_empty (name : String) (batchSize : Nat) (stream : SampleStream α)
    (positive : 0 < batchSize) (empty : stream.size = 0) :
    SampleStream.batches name batchSize stream = .error s!"{name}: empty sample stream" := by
  have nonzero : batchSize ≠ 0 := by omega
  have emptyFlag : stream.isEmpty = true := by
    simp [SampleStream.isEmpty, empty]
  first
    | (unfold SampleStream.batches; rw [if_neg nonzero, if_pos emptyFlag]; try rfl; done)
    | (simp [SampleStream.batches, nonzero, emptyFlag]; done)

/-- The library returns batches exactly for a positive maximum size and a nonempty
stream. -/
theorem batches_success_iff (name : String) (batchSize : Nat) (stream : SampleStream α) :
    (∃ batches, SampleStream.batches name batchSize stream = .ok batches) ↔
      0 < batchSize ∧ 0 < stream.size := by
  constructor
  · rintro ⟨batches, success⟩
    rcases Nat.eq_zero_or_pos batchSize with zero | positive
    · subst zero
      rw [batches_zero] at success
      cases success
    · rcases Nat.eq_zero_or_pos stream.size with empty | nonempty
      · rw [batches_empty name batchSize stream positive empty] at success
        cases success
      · exact ⟨positive, nonempty⟩
  · rintro ⟨positive, nonempty⟩
    exact ⟨_, batches_eq_ok name batchSize stream positive nonempty⟩

/-- A successful result is the library's success-branch value, reached only with a
positive maximum size and a nonempty stream. -/
theorem batches_spec {name : String} {batchSize : Nat} {stream : SampleStream α}
    {batches : Array (Array α)}
    (success : SampleStream.batches name batchSize stream = .ok batches) :
    0 < batchSize ∧ 0 < stream.size ∧
      batches = (Array.range ((stream.size + batchSize - 1) / batchSize)).map fun i =>
        stream.toArray.extract (i * batchSize)
          (min ((i + 1) * batchSize) stream.toArray.size) := by
  obtain ⟨positive, nonempty⟩ :=
    (batches_success_iff name batchSize stream).mp ⟨batches, success⟩
  refine ⟨positive, nonempty, ?_⟩
  rw [batches_eq_ok name batchSize stream positive nonempty] at success
  exact (Except.ok.inj success).symm

/-- The emitted batches concatenate to exactly the materialized stream: the same samples,
in the same order, with the same multiplicities. -/
theorem batches_flatten {name : String} {batchSize : Nat} {stream : SampleStream α}
    {batches : Array (Array α)}
    (success : SampleStream.batches name batchSize stream = .ok batches) :
    batches.flatten = stream.toArray := by
  obtain ⟨positive, _, rfl⟩ := batches_spec success
  rw [flatten_extracts stream.toArray batchSize]
  have size : stream.toArray.size = stream.size := by
    simp [SampleStream.toArray]
  have covered :
      stream.toArray.size ≤ (stream.size + batchSize - 1) / batchSize * batchSize := by
    rw [size]
    exact size_le_count_mul stream.size batchSize positive
  rw [Nat.min_eq_right covered, Array.extract_size]

/-- The number of emitted batches is the library's ceiling count. -/
theorem batches_count {name : String} {batchSize : Nat} {stream : SampleStream α}
    {batches : Array (Array α)}
    (success : SampleStream.batches name batchSize stream = .ok batches) :
    batches.size = (stream.size + batchSize - 1) / batchSize := by
  obtain ⟨_, _, rfl⟩ := batches_spec success
  simp

/-- Every emitted batch is nonempty and has at most the maximum number of samples. -/
theorem batches_batch_size {name : String} {batchSize : Nat} {stream : SampleStream α}
    {batches : Array (Array α)}
    (success : SampleStream.batches name batchSize stream = .ok batches)
    (index : Nat) (below : index < batches.size) :
    0 < batches[index].size ∧ batches[index].size ≤ batchSize := by
  obtain ⟨positive, nonempty, rfl⟩ := batches_spec success
  have counted : index < (stream.size + batchSize - 1) / batchSize := by
    simpa using below
  have start := start_lt_size stream.size batchSize index positive nonempty counted
  have size : stream.toArray.size = stream.size := by
    simp [SampleStream.toArray]
  have expanded : (index + 1) * batchSize = index * batchSize + batchSize := by
    rw [Nat.add_mul, Nat.one_mul]
  simp only [Array.getElem_map, Array.getElem_range, Array.size_extract, size]
  constructor <;> omega

/-- Entry `j` of batch `i` is sample `i * batchSize + j` of the stream. -/
theorem batches_getElem {name : String} {batchSize : Nat} {stream : SampleStream α}
    {batches : Array (Array α)}
    (success : SampleStream.batches name batchSize stream = .ok batches)
    (index offset : Nat) (below : index < batches.size)
    (inside : offset < batches[index].size) :
    ∃ position : index * batchSize + offset < stream.size,
      batches[index][offset] = stream.get ⟨index * batchSize + offset, position⟩ := by
  obtain ⟨_, _, rfl⟩ := batches_spec success
  have size : stream.toArray.size = stream.size := by
    simp [SampleStream.toArray]
  have bound := inside
  simp only [Array.getElem_map, Array.getElem_range, Array.size_extract, size] at bound
  have position : index * batchSize + offset < stream.size := by
    omega
  refine ⟨position, ?_⟩
  simp [SampleStream.toArray]

/-! ### The epoch loader with shuffling and final-batch dropping disabled -/

/-- Inversion of a successful `Except.map`. -/
theorem map_eq_ok {ε β γ : Type} {f : β → γ} {x : Except ε β} {y : γ}
    (success : x.map f = .ok y) : ∃ value, x = .ok value ∧ f value = y := by
  cases x with
  | error _ => cases success
  | ok value => exact ⟨value, rfl, Except.ok.inj success⟩

/-- With shuffling and final-batch dropping disabled, one epoch is the library batch
sequence of the loader's original samples and the next loader is the given loader.
Every failure of `SampleStream.batches` is returned unchanged. -/
theorem nextEpoch_sequential (name : String) (loader : EpochLoader α)
    (unshuffled : loader.shuffle = false) (complete : loader.dropLast = false) :
    EpochLoader.nextEpoch name loader =
      (SampleStream.batches name loader.batchSize loader.samples).map
        fun batches => ({ nextLoader := loader, batches } : Epoch (EpochLoader α) (Array α)) := by
  rcases loader with ⟨samples, batchSize, shuffle, seed, dropLast⟩
  have unshuffled' : shuffle = false := unshuffled
  have complete' : dropLast = false := complete
  subst unshuffled' complete'
  first
    | rfl
    | (simp only [EpochLoader.nextEpoch, Bool.false_eq_true, ite_false]
       cases SampleStream.batches name batchSize samples <;> rfl)

/-- A successful library batching gives the epoch with those batches and the unchanged
loader. -/
theorem nextEpoch_sequential_ok (name : String) (loader : EpochLoader α)
    (unshuffled : loader.shuffle = false) (complete : loader.dropLast = false)
    {batches : Array (Array α)}
    (success : SampleStream.batches name loader.batchSize loader.samples = .ok batches) :
    EpochLoader.nextEpoch name loader = .ok { nextLoader := loader, batches } := by
  rw [nextEpoch_sequential name loader unshuffled complete, success] <;> rfl

/-- A library batching failure is the epoch's failure, with the same message. -/
theorem nextEpoch_sequential_error (name : String) (loader : EpochLoader α)
    (unshuffled : loader.shuffle = false) (complete : loader.dropLast = false)
    {message : String}
    (failure : SampleStream.batches name loader.batchSize loader.samples = .error message) :
    EpochLoader.nextEpoch name loader = .error message := by
  rw [nextEpoch_sequential name loader unshuffled complete, failure] <;> rfl

/-- A zero maximum batch size fails the epoch with the library's message. -/
theorem nextEpoch_zero (name : String) (loader : EpochLoader α)
    (unshuffled : loader.shuffle = false) (complete : loader.dropLast = false)
    (zero : loader.batchSize = 0) :
    EpochLoader.nextEpoch name loader = .error s!"{name}: batchSize must be > 0" :=
  nextEpoch_sequential_error name loader unshuffled complete
    (by rw [zero]; exact batches_zero name loader.samples)

/-- With a positive maximum batch size, an empty source fails the epoch with the
library's message. -/
theorem nextEpoch_empty (name : String) (loader : EpochLoader α)
    (unshuffled : loader.shuffle = false) (complete : loader.dropLast = false)
    (positive : 0 < loader.batchSize) (empty : loader.samples.size = 0) :
    EpochLoader.nextEpoch name loader = .error s!"{name}: empty sample stream" :=
  nextEpoch_sequential_error name loader unshuffled complete
    (batches_empty name loader.batchSize loader.samples positive empty)

/-- A successful evaluation epoch keeps the loader unchanged, and its batches concatenate
to the source samples in order, number the library count, and are each nonempty and at
most the maximum size. -/
theorem nextEpoch_sequential_coverage (name : String) (loader : EpochLoader α)
    (unshuffled : loader.shuffle = false) (complete : loader.dropLast = false)
    {epoch : Epoch (EpochLoader α) (Array α)}
    (success : EpochLoader.nextEpoch name loader = .ok epoch) :
    epoch.nextLoader = loader ∧ epoch.batches.flatten = loader.samples.toArray ∧
      epoch.batches.size = (loader.samples.size + loader.batchSize - 1) / loader.batchSize ∧
      ∀ (index : Nat) (below : index < epoch.batches.size),
        0 < epoch.batches[index].size ∧ epoch.batches[index].size ≤ loader.batchSize := by
  rw [nextEpoch_sequential name loader unshuffled complete] at success
  obtain ⟨batches, batched, rfl⟩ := map_eq_ok success
  exact ⟨rfl, batches_flatten batched, batches_count batched,
    fun index below => batches_batch_size batched index below⟩

/-! ### Positional identity -/

/-- Each sample paired with its own original position, built with the library
constructor `SampleStream.fromFunction`. -/
def indexed (stream : SampleStream α) : SampleStream (Fin stream.size × α) :=
  SampleStream.fromFunction stream.size fun position => (position, stream.get position)

/-- The materialized indexed stream lists every position with its sample, in order. -/
theorem indexed_toArray (stream : SampleStream α) :
    (indexed stream).toArray = Array.ofFn fun position => (position, stream.get position) :=
  rfl

/-- The concatenated batches of the indexed stream are every original position, once and
in order, each with its own sample value. -/
theorem indexed_flatten {name : String} {batchSize : Nat} {stream : SampleStream α}
    {batches : Array (Array (Fin stream.size × α))}
    (success : SampleStream.batches name batchSize (indexed stream) = .ok batches) :
    batches.flatten = Array.ofFn fun position => (position, stream.get position) :=
  (batches_flatten success).trans (indexed_toArray stream)

/-- Every original position is retained at the same position of the concatenation, with its
own sample value, whatever the values at other positions are. -/
theorem indexed_flatten_getElem? {name : String} {batchSize : Nat} {stream : SampleStream α}
    {batches : Array (Array (Fin stream.size × α))}
    (success : SampleStream.batches name batchSize (indexed stream) = .ok batches)
    (position : Fin stream.size) :
    batches.flatten[position.val]? = some (position, stream.get position) := by
  first
    | (rw [indexed_flatten success, Array.getElem?_ofFn, dif_pos position.isLt]; done)
    | (rw [indexed_flatten success, Array.getElem?_ofFn]; simp)
    | simp [indexed_flatten success, Array.getElem?_ofFn]

/-- Two different positions holding equal sample values are both retained, at their own
positions, as two distinct indexed entries. -/
theorem indexed_equal_values_retained {name : String} {batchSize : Nat}
    {stream : SampleStream α} {batches : Array (Array (Fin stream.size × α))}
    (success : SampleStream.batches name batchSize (indexed stream) = .ok batches)
    {p q : Fin stream.size} (different : p ≠ q) (equal : stream.get p = stream.get q) :
    batches.flatten[p.val]? = some (p, stream.get p) ∧
      batches.flatten[q.val]? = some (q, stream.get p) ∧
      (p, stream.get p) ≠ (q, stream.get p) := by
  refine ⟨indexed_flatten_getElem? success p, ?_, ?_⟩
  · rw [indexed_flatten_getElem? success q, equal]
  · intro same
    exact different (congrArg Prod.fst same)

/-- Entry `j` of batch `i` of the indexed stream carries position `i * batchSize + j`
and the sample at that position. -/
theorem indexed_batches_getElem {name : String} {batchSize : Nat} {stream : SampleStream α}
    {batches : Array (Array (Fin stream.size × α))}
    (success : SampleStream.batches name batchSize (indexed stream) = .ok batches)
    (index offset : Nat) (below : index < batches.size)
    (inside : offset < batches[index].size) :
    ∃ position : index * batchSize + offset < stream.size,
      batches[index][offset] =
        (⟨index * batchSize + offset, position⟩,
          stream.get ⟨index * batchSize + offset, position⟩) :=
  batches_getElem success index offset below inside

/-- The evaluation loader over the indexed stream: a successful epoch concatenates to every
original position with its sample, in order, and keeps the supplied seed. -/
theorem nextEpoch_indexed (name : String) (stream : SampleStream α) (batchSize seed : Nat)
    {epoch : Epoch (EpochLoader (Fin stream.size × α)) (Array (Fin stream.size × α))}
    (success : EpochLoader.nextEpoch name
      (EpochLoader.fromStream (indexed stream) batchSize (shuffle := false) (seed := seed)
        (dropLast := false)) = .ok epoch) :
    epoch.batches.flatten = (Array.ofFn fun position => (position, stream.get position)) ∧
      epoch.nextLoader.seed = seed := by
  obtain ⟨next, flat, _, _⟩ := nextEpoch_sequential_coverage name
    (EpochLoader.fromStream (indexed stream) batchSize (shuffle := false) (seed := seed)
      (dropLast := false)) rfl rfl success
  exact ⟨flat.trans (indexed_toArray stream), congrArg EpochLoader.seed next⟩

end ModernEvaluationBatchCoverage
