import ModernEvaluationBatchCoverage

/-!
Checks for `ModernEvaluationBatchCoverage` on a small case that does not divide
evenly: five labelled samples with maximum batch size two. The labels at
positions 0, 2 and 4 are equal.

Except for `equal_labels_check`, which checks the fixture's repeated labels,
each `decide +kernel` check evaluates the actual library functions
`SampleStream.batches` or `EpochLoader.nextEpoch` and compares one projection of
the result with the expected value: the original positions in each batch, the
labels in each batch, the concatenated position and label pairs, the next
loader's state, or a failure flag. No batch value is supplied to them as an
input.

- **Library batching.** Three batches, of lengths 2, 2 and 1, in order. The last
  position, 4, is present. The concatenation lists every position once, in
  order, with its own label. Positions 0, 2 and 4 share the label 7 and are
  still three separate entries.
- **Failures.** A zero maximum size and an empty source fail. Their exact
  library messages are instances of `batches_zero` and `batches_empty`.
- **Epoch loader.** The evaluation loader (`shuffle := false`,
  `dropLast := false`) gives the same three batches. Its next loader keeps
  seed 11, maximum size 2, both flags false and a sample count of five. Equality
  of the entire next loader is established by `nextEpoch_sequential_coverage`,
  not by this projected-state check. With
  `dropLast := true`, the setting that the fixed-size `Data.Loader.nextEpoch`
  passes to this lower-level loader before collating, position 4 is removed.
  That is the rejected evaluation convention. `Data.Loader.nextEpoch` itself,
  which also collates tensors, is not evaluated here.
-/

namespace ModernEvaluationBatchCoverageChecks

open TorchLean.Data
open ModernEvaluationBatchCoverage

/-- Five labels; positions 0, 2 and 4 carry the same label. -/
private def labels : Array Nat := #[7, 3, 7, 5, 7]

/-- The labelled source, wrapped by the library without copying. -/
private def source : SampleStream Nat := SampleStream.fromArray labels

/-- Original positions in each emitted batch, or `none` for a failure. -/
private def positions {n : Nat} {β : Type} :
    Except String (Array (Array (Fin n × β))) → Option (List (List Nat))
  | .ok batches => some (batches.toList.map fun batch => batch.toList.map fun entry => entry.1.val)
  | .error _ => none

/-- Labels in each emitted batch, or `none` for a failure. -/
private def labelsOf {n : Nat} {β : Type} :
    Except String (Array (Array (Fin n × β))) → Option (List (List β))
  | .ok batches => some (batches.toList.map fun batch => batch.toList.map Prod.snd)
  | .error _ => none

/-- The concatenated batches as position and label pairs, or `none` for a failure. -/
private def concatenated {n : Nat} {β : Type} :
    Except String (Array (Array (Fin n × β))) → Option (List (Nat × β))
  | .ok batches => some (batches.flatten.toList.map fun entry => (entry.1.val, entry.2))
  | .error _ => none

/-- Unindexed batches as lists, or `none` for a failure. -/
private def plain {β : Type} : Except String (Array (Array β)) → Option (List (List β))
  | .ok batches => some (batches.toList.map Array.toList)
  | .error _ => none

/-- Whether a result is a failure. -/
private def failed {β : Type} : Except String β → Bool
  | .error _ => true
  | .ok _ => false

/-! ### Library batching, five samples, maximum size two -/

/-- Batches of lengths 2, 2 and 1, in order; the last position is present. -/
theorem five_by_two_positions_check :
    positions (SampleStream.batches "eval" 2 (indexed source)) =
      some [[0, 1], [2, 3], [4]] := by
  decide +kernel

/-- The equal labels at positions 0, 2 and 4 remain three separate entries. -/
theorem five_by_two_labels_check :
    labelsOf (SampleStream.batches "eval" 2 (indexed source)) =
      some [[7, 3], [7, 5], [7]] := by
  decide +kernel

/-- The concatenation is every position once, in order, with its own label. -/
theorem five_by_two_concatenation_check :
    concatenated (SampleStream.batches "eval" 2 (indexed source)) =
      some [(0, 7), (1, 3), (2, 7), (3, 5), (4, 7)] := by
  decide +kernel

/-- Without positions, the same batching shows only the labels. Equal labels cannot
be told apart by value. -/
theorem five_by_two_plain_check :
    plain (SampleStream.batches "eval" 2 source) = some [[7, 3], [7, 5], [7]] := by
  decide +kernel

/-- Positions 0 and 2 of the source hold equal labels. -/
theorem equal_labels_check :
    source.get ⟨0, by decide⟩ = source.get ⟨2, by decide⟩ := by
  decide +kernel

/-! ### Failures -/

/-- A zero maximum size and an empty source fail; the five-sample case succeeds. -/
theorem failures_check :
    failed (SampleStream.batches "eval" 0 (indexed source)) = true ∧
      failed (SampleStream.batches "eval" 2
        (indexed (SampleStream.fromArray (#[] : Array Nat)))) = true ∧
      failed (SampleStream.batches "eval" 2 (indexed source)) = false := by
  decide +kernel

/-- The exact library messages, as instances of the general theorems. -/
theorem failure_messages_check (name : String) :
    SampleStream.batches name 0 (indexed source) = .error s!"{name}: batchSize must be > 0" ∧
      SampleStream.batches name 2 (indexed (SampleStream.fromArray (#[] : Array Nat))) =
        .error s!"{name}: empty sample stream" :=
  ⟨batches_zero name (indexed source),
    batches_empty name 2 (indexed (SampleStream.fromArray (#[] : Array Nat))) (by decide) rfl⟩

/-! ### The epoch loader -/

/-- Original positions in each batch of an epoch, or `none` for a failure. -/
private def epochPositions {n : Nat} {β : Type} :
    Except String (Epoch (EpochLoader (Fin n × β)) (Array (Fin n × β))) →
      Option (List (List Nat))
  | .ok epoch =>
      some (epoch.batches.toList.map fun batch => batch.toList.map fun entry => entry.1.val)
  | .error _ => none

/-- Seed, maximum size, shuffle flag, drop flag and source size of the next loader, or
`none` for a failure. -/
private def nextState {n : Nat} {β : Type} :
    Except String (Epoch (EpochLoader (Fin n × β)) (Array (Fin n × β))) →
      Option (Nat × Nat × Bool × Bool × Nat)
  | .ok epoch =>
      some (epoch.nextLoader.seed, epoch.nextLoader.batchSize, epoch.nextLoader.shuffle,
        epoch.nextLoader.dropLast, epoch.nextLoader.samples.size)
  | .error _ => none

/-- The evaluation loader over the indexed source: maximum size two, no shuffle, no
final-batch dropping, seed eleven. -/
private def evaluationLoader : EpochLoader (Fin source.size × Nat) :=
  EpochLoader.fromStream (indexed source) 2 (shuffle := false) (seed := 11) (dropLast := false)

/-- The same loader with final-batch dropping. -/
private def droppingLoader : EpochLoader (Fin source.size × Nat) :=
  EpochLoader.fromStream (indexed source) 2 (shuffle := false) (seed := 11) (dropLast := true)

/-- The evaluation route keeps all three batches, including the short final batch. -/
theorem evaluation_epoch_check :
    epochPositions (EpochLoader.nextEpoch "eval" evaluationLoader) =
      some [[0, 1], [2, 3], [4]] := by
  decide +kernel

/-- The next loader keeps seed eleven, maximum size two, both flags false and a sample
count of five. This projection does not inspect the samples themselves. -/
theorem evaluation_next_loader_check :
    nextState (EpochLoader.nextEpoch "eval" evaluationLoader) =
      some (11, 2, false, false, 5) := by
  decide +kernel

/-- The rejected convention: dropping the short final batch removes position four. -/
theorem dropping_epoch_check :
    epochPositions (EpochLoader.nextEpoch "eval" droppingLoader) = some [[0, 1], [2, 3]] := by
  decide +kernel

/-- The evaluation loader fails on a zero maximum size and on an empty source. -/
theorem epoch_failures_check :
    failed (EpochLoader.nextEpoch "eval"
        (EpochLoader.fromStream (indexed source) 0 (shuffle := false) (seed := 11)
          (dropLast := false))) = true ∧
      failed (EpochLoader.nextEpoch "eval"
        (EpochLoader.fromStream (indexed (SampleStream.fromArray (#[] : Array Nat))) 2
          (shuffle := false) (seed := 11) (dropLast := false))) = true := by
  decide +kernel

/-- The general specialization applies to the evaluation loader, with both flag premises
proved by `rfl`. -/
theorem evaluation_route_check :
    EpochLoader.nextEpoch "eval" evaluationLoader =
      (SampleStream.batches "eval" 2 (indexed source)).map
        fun batches => ({ nextLoader := evaluationLoader, batches } :
          Epoch (EpochLoader (Fin source.size × Nat)) (Array (Fin source.size × Nat))) :=
  nextEpoch_sequential "eval" evaluationLoader rfl rfl

end ModernEvaluationBatchCoverageChecks
