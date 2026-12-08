import ModernClassifierShuffle

/-!
Three synthetic original positions, including repeated image and label values.
Only finite positions, scalar generator arithmetic, batch metadata and failure
constructors are reduced. No CIFAR observations or native tensor executions are
represented by these fixtures.
-/

namespace ModernClassifierShuffleChecks

open TorchLean.Data
open ModernClassifierEvaluation (Binary32)
open ModernClassifierLabelledData
open ModernClassifierShuffle
open ModernEvaluationBatchCoverage

private def labelAt (position : Fin 3) : Fin 10 :=
  if position.val = 1 then 5 else 2

private def fixture (image : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape) :
    Dataset where
  size := 3
  entry := fun position =>
    ⟨image, labelAt position, #["original-0", "original-1", "original-2"][position]⟩

private def empty : Dataset where
  size := 0
  entry := Fin.elim0

theorem duplicate_images
    (image : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape) :
    ((fixture image).entry (0 : Fin 3)).image = ((fixture image).entry (2 : Fin 3)).image ∧
      ((fixture image).entry (0 : Fin 3)).label = ((fixture image).entry (2 : Fin 3)).label ∧
      (0 : Fin 3) ≠ 2 := ⟨rfl, rfl, by decide⟩

theorem first_positions : positions 3 0 = #[(0 : Fin 3), 2, 1] := by
  have inputs : (Array.ofFn (id : Fin 3 → Fin 3)).toList = [(0 : Fin 3), 1, 2] := by
    simp only [Array.toList_ofFn, List.ofFn_succ, List.ofFn_zero] <;> rfl
  have folded : keyed 3 0 =
      (654583775, #[(12345, (0 : Fin 3)), (1406932606, 1), (654583775, 2)]) := by
    calc
      keyed 3 0 = (Array.ofFn (id : Fin 3 → Fin 3)).toList.foldl keyStep (0, #[]) := by
        unfold keyed
        exact (Array.foldl_toList keyStep (init := (0, #[]))
          (xs := Array.ofFn (id : Fin 3 → Fin 3))).symm
      _ = [(0 : Fin 3), 1, 2].foldl keyStep (0, #[]) :=
        congrArg (fun xs : List (Fin 3) => xs.foldl keyStep (0, #[])) inputs
      _ = _ := by
        simp only [List.foldl_cons, List.foldl_nil, keyStep] <;> decide +kernel
  unfold positions
  rw [folded, ModernClassifierShufflePermutation.qsort_first_three]
  simp only [List.map_toArray, List.map_cons, List.map_nil] <;> rfl

theorem second_positions : positions 3 654583775 = #[(1 : Fin 3), 2, 0] := by
  have inputs : (Array.ofFn (id : Fin 3 → Fin 3)).toList = [(0 : Fin 3), 1, 2] := by
    simp only [Array.toList_ofFn, List.ofFn_succ, List.ofFn_zero] <;> rfl
  have folded : keyed 3 654583775 =
      (1109335178, #[(1449466924, (0 : Fin 3)), (229283573, 1), (1109335178, 2)]) := by
    calc
      keyed 3 654583775 =
          (Array.ofFn (id : Fin 3 → Fin 3)).toList.foldl keyStep (654583775, #[]) := by
        unfold keyed
        exact (Array.foldl_toList keyStep (init := (654583775, #[]))
          (xs := Array.ofFn (id : Fin 3 → Fin 3))).symm
      _ = [(0 : Fin 3), 1, 2].foldl keyStep (654583775, #[]) :=
        congrArg (fun xs : List (Fin 3) => xs.foldl keyStep (654583775, #[])) inputs
      _ = _ := by
        simp only [List.foldl_cons, List.foldl_nil, keyStep] <;> decide +kernel
  unfold positions
  rw [folded, ModernClassifierShufflePermutation.qsort_second_three]
  simp only [List.map_toArray, List.map_cons, List.map_nil] <;> rfl

theorem first_seed : Nat.iterate next 3 0 = 654583775 := by
  decide +kernel

theorem second_seed : Nat.iterate next 3 654583775 = 1109335178 := by
  decide +kernel

theorem original_positions_permuted :
    (positions 3 0).toList.Perm (List.finRange 3) := positions_perm 3 0

/-- Equal keys do not remove, merge or create original positions. -/
theorem tied_keys :
    ((#[(7, (0 : Fin 3)), (7, 1), (7, 2)] : Array (Nat × Fin 3)).qsort
      (fun x y => x.1 < y.1)).toList.Perm [(7, 0), (7, 1), (7, 2)] :=
  (qsort_perm _ _).toList

private def threeRaw (entry : Fin 3 → Example) : List (RawBatch 3) :=
  [#[(0, sample (entry 0)), (2, sample (entry 2))], #[(1, sample (entry 1))]]

private theorem three_batched (entry : Fin 3 → Example) :
    SampleStream.batches "train" 2
      (SampleStream.shuffle 0 (indexed (stream ⟨3, entry⟩))).stream =
        .ok (threeRaw entry).toArray := by
  rw [batches_eq_ok "train" 2
    (SampleStream.shuffle 0 (indexed (stream ⟨3, entry⟩))).stream
    (by decide) (by rw [shuffle_size]; change 0 < 3; decide)]
  have count :
      ((SampleStream.shuffle 0 (indexed (stream ⟨3, entry⟩))).stream.size + 2 - 1) / 2 =
        2 := by
    rw [shuffle_size]
    simpa only [indexed, stream, SampleStream.fromFunction] using
      (show (3 + 2 - 1) / 2 = 2 from by decide)
  have actual :
      (SampleStream.shuffle 0 (indexed (stream ⟨3, entry⟩))).stream.toArray =
        ([(0, sample (entry 0)), (2, sample (entry 2)), (1, sample (entry 1))] :
          List (Fin 3 × ModernClassifierMeasurement.ImageSample [10])).toArray := by
    rw [shuffle_toArray]
    change (positions 3 0).map (fun original => (original, sample (entry original))) = _
    rw [first_positions]
    simp only [List.map_toArray, List.map_cons, List.map_nil]
  rw [count]
  apply congrArg Except.ok
  rewrite [actual]
  apply Array.ext'
  simp only [Array.toList_map, Array.toList_range, List.toList_toArray,
    List.extract_toArray, List.size_toArray] <;> rfl

private theorem three_returned (entry : Fin 3 → Example) :
    ∃ result : PreparedPass ⟨3, entry⟩,
      prepare ⟨3, entry⟩ "train" 2 0 = .ok result ∧
      result.batches.map TrainingBatch.entries = threeRaw entry ∧
      result.nextLoader.seed = 654583775 := by
  obtain ⟨result, returned⟩ := (prepare_success_iff ⟨3, entry⟩ "train" 2 0).mpr
    ⟨by decide, by change 0 < 3; decide⟩
  obtain ⟨raw, batched, saved, _⟩ := prepare_spec returned
  have rawEq := Except.ok.inj (batched.symm.trans (three_batched entry))
  have seedEq := prepare_nextSeed returned
  change result.nextLoader.seed = Nat.iterate next 3 0 at seedEq
  exact ⟨result, returned, saved.trans (congrArg Array.toList rawEq),
    seedEq.trans first_seed⟩

/-- The actual concrete pass has batch lengths two and one, with the actual shuffled rows. -/
theorem three_pass
    (image : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape) :
    ∃ result : PreparedPass (fixture image),
      prepare (fixture image) "train" 2 0 = .ok result ∧
      result.data.map ModernClassifierSeededSequence.DataBatch.size = [2, 1] ∧
      (result.batches.map fun batch => batch.positions.toList.map Fin.val) =
        [[0, 2], [1]] ∧
      result.nextLoader.seed = 654583775 := by
  obtain ⟨result, returned, saved, seedEq⟩ := three_returned (fixture image).entry
  refine ⟨result, returned, ?_, ?_, seedEq⟩
  · have sizes := congrArg (List.map Array.size) saved
    simp only [fixture, PreparedPass.data, TrainingBatch.data, List.map_map,
      Function.comp_def]
    change (result.batches.map fun batch : TrainingBatch 3 => batch.entries.size) = [2, 1]
    calc
      _ = (threeRaw (fixture image).entry).map Array.size := by
        simpa only [List.map_map, Function.comp_def] using sizes
      _ = [2, 1] := by
        simp only [threeRaw, List.map_cons, List.map_nil, List.size_toArray,
          List.length_cons, List.length_nil, Nat.reduceAdd]
  · have retained := congrArg
      (List.map fun raw : RawBatch 3 => raw.toList.map fun entry => entry.1.val) saved
    simp only [fixture, TrainingBatch.positions, Array.toList_map, List.map_map,
      Function.comp_def]
    change (result.batches.map fun batch : TrainingBatch 3 =>
      batch.entries.toList.map (fun entry : Fin 3 × ModernClassifierMeasurement.ImageSample [10] =>
        entry.1.val)) = [[0, 2], [1]]
    calc
      _ = (threeRaw (fixture image).entry).map
          (fun raw : RawBatch 3 => raw.toList.map fun entry => entry.1.val) := by
        simpa only [List.map_map, Function.comp_def] using retained
      _ = [[0, 2], [1]] := rfl

/-- Both calls actually return; the second call receives the first returned seed. -/
theorem two_successive_calls
    (image : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape) :
    ∃ first second : PreparedPass (fixture image),
      prepare (fixture image) "train" 2 0 = .ok first ∧
      prepare (fixture image) "next" 2 first.nextLoader.seed = .ok second ∧
      first.nextLoader.seed = 654583775 ∧
      second.nextLoader.seed = 1109335178 ∧
      second.nextLoader.samples = indexed (stream (fixture image)) := by
  obtain ⟨first, firstReturned, _, seedEq⟩ := three_returned (fixture image).entry
  obtain ⟨second, secondReturned⟩ :=
    (prepare_success_iff (fixture image) "next" 2 first.nextLoader.seed).mpr
      ⟨by decide, by change 0 < 3; decide⟩
  refine ⟨first, second, firstReturned, secondReturned, seedEq, ?_,
    (prepare_source secondReturned).1⟩
  have threaded := prepare_nextSeed secondReturned
  rw [seedEq] at threaded
  exact threaded.trans second_seed

theorem zero_batch_size
    (image : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape) :
    prepare (fixture image) "train" 0 0 =
      .error (.batching "train: batchSize must be > 0") := prepare_zero _ _ _

theorem empty_data :
    prepare empty "train" 2 17 = .error (.batching "train: empty sample stream") :=
  prepare_empty empty "train" 2 17 (by decide) rfl

theorem empty_shuffle_seed :
    (SampleStream.shuffle 17 (indexed (stream empty))).nextSeed = 17 := by
  rw [shuffle_nextSeed]
  rfl

private def secondRaw (entry : Fin 3 → Example) : List (RawBatch 3) :=
  [#[(1, sample (entry 1)), (2, sample (entry 2))], #[(0, sample (entry 0))]]

private theorem second_batched (entry : Fin 3 → Example) :
    SampleStream.batches "next" 2
      (SampleStream.shuffle 654583775 (indexed (stream ⟨3, entry⟩))).stream =
        .ok (secondRaw entry).toArray := by
  rw [batches_eq_ok "next" 2
    (SampleStream.shuffle 654583775 (indexed (stream ⟨3, entry⟩))).stream
    (by decide) (by rw [shuffle_size]; change 0 < 3; decide)]
  have count :
      ((SampleStream.shuffle 654583775 (indexed (stream ⟨3, entry⟩))).stream.size + 2 - 1) / 2 =
        2 := by
    rw [shuffle_size]
    simpa only [indexed, stream, SampleStream.fromFunction] using
      (show (3 + 2 - 1) / 2 = 2 from by decide)
  have actual :
      (SampleStream.shuffle 654583775 (indexed (stream ⟨3, entry⟩))).stream.toArray =
        ([(1, sample (entry 1)), (2, sample (entry 2)), (0, sample (entry 0))] :
          List (Fin 3 × ModernClassifierMeasurement.ImageSample [10])).toArray := by
    rw [shuffle_toArray]
    change (positions 3 654583775).map (fun original => (original, sample (entry original))) = _
    rw [second_positions]
    simp only [List.map_toArray, List.map_cons, List.map_nil]
  rw [count]
  apply congrArg Except.ok
  rewrite [actual]
  apply Array.ext'
  simp only [Array.toList_map, Array.toList_range, List.toList_toArray,
    List.extract_toArray, List.size_toArray] <;> rfl

private theorem second_returned (entry : Fin 3 → Example) :
    ∃ result : PreparedPass ⟨3, entry⟩,
      prepare ⟨3, entry⟩ "next" 2 654583775 = .ok result ∧
      result.batches.map TrainingBatch.entries = secondRaw entry ∧
      result.nextLoader.seed = 1109335178 := by
  obtain ⟨result, returned⟩ := (prepare_success_iff ⟨3, entry⟩ "next" 2 654583775).mpr
    ⟨by decide, by change 0 < 3; decide⟩
  obtain ⟨raw, batched, saved, _⟩ := prepare_spec returned
  have rawEq := Except.ok.inj (batched.symm.trans (second_batched entry))
  have seedEq := prepare_nextSeed returned
  change result.nextLoader.seed = Nat.iterate next 3 654583775 at seedEq
  exact ⟨result, returned, saved.trans (congrArg Array.toList rawEq),
    seedEq.trans second_seed⟩

/-- The second actual return uses the first returned seed and has its own ordered batches. -/
theorem second_pass_batches
    (image : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape) :
    ∃ first second : PreparedPass (fixture image),
      prepare (fixture image) "train" 2 0 = .ok first ∧
      prepare (fixture image) "next" 2 first.nextLoader.seed = .ok second ∧
      first.nextLoader.seed = 654583775 ∧
      second.data.map ModernClassifierSeededSequence.DataBatch.size = [2, 1] ∧
      (second.batches.map fun batch => batch.positions.toList.map Fin.val) =
        [[1, 2], [0]] ∧
      second.nextLoader.seed = 1109335178 := by
  obtain ⟨first, firstReturned, _, firstSeed⟩ := three_returned (fixture image).entry
  obtain ⟨second, secondReturned, saved, secondSeed⟩ := second_returned (fixture image).entry
  refine ⟨first, second, firstReturned, ?_, firstSeed, ?_, ?_, secondSeed⟩
  · rw [firstSeed]
    exact secondReturned
  · have sizes := congrArg (List.map Array.size) saved
    simp only [fixture, PreparedPass.data, TrainingBatch.data, List.map_map,
      Function.comp_def]
    change (second.batches.map fun batch : TrainingBatch 3 => batch.entries.size) = [2, 1]
    calc
      _ = (secondRaw (fixture image).entry).map Array.size := by
        simpa only [List.map_map, Function.comp_def] using sizes
      _ = [2, 1] := by
        simp only [secondRaw, List.map_cons, List.map_nil, List.size_toArray,
          List.length_cons, List.length_nil, Nat.reduceAdd]
  · have retained := congrArg
      (List.map fun raw : RawBatch 3 => raw.toList.map fun entry => entry.1.val) saved
    simp only [fixture, TrainingBatch.positions, Array.toList_map, List.map_map,
      Function.comp_def]
    change (second.batches.map fun batch : TrainingBatch 3 =>
      batch.entries.toList.map (fun entry : Fin 3 × ModernClassifierMeasurement.ImageSample [10] =>
        entry.1.val)) = [[1, 2], [0]]
    calc
      _ = (secondRaw (fixture image).entry).map
          (fun raw : RawBatch 3 => raw.toList.map fun entry => entry.1.val) := by
        simpa only [List.map_map, Function.comp_def] using retained
      _ = [[1, 2], [0]] := rfl

private theorem batch_integer_labels (data : Dataset) (batch : TrainingBatch data.size) :
    (List.ofFn fun row => ((batch.data data).labels row).val) =
      batch.entries.toList.map (fun entry => (data.entry entry.1).label.val) := by
  have labels := congrArg (List.map fun label : Fin 10 => label.val)
    (TrainingBatch.labels_list data batch)
  simpa only [List.map_ofFn, List.map_map, Function.comp_def] using labels

/-- The actual adapter uses original-position labels, including the one-row last batch. -/
theorem first_pass_labels
    (image : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape) :
    ∃ result : PreparedPass (fixture image),
      prepare (fixture image) "train" 2 0 = .ok result ∧
      (result.data.map fun batch => List.ofFn fun row => (batch.labels row).val) =
        [[2, 2], [5]] := by
  obtain ⟨result, returned, saved, _⟩ := three_returned (fixture image).entry
  refine ⟨result, returned, ?_⟩
  have retained := congrArg
    (List.map fun raw : RawBatch 3 =>
      raw.toList.map fun entry => ((fixture image).entry entry.1).label.val) saved
  simp only [PreparedPass.data, List.map_map, Function.comp_def, batch_integer_labels]
  calc
    (result.batches.map fun batch =>
        batch.entries.toList.map fun entry => ((fixture image).entry entry.1).label.val) =
      (threeRaw (fixture image).entry).map (fun raw =>
        raw.toList.map fun entry => ((fixture image).entry entry.1).label.val) := by
          simpa only [List.map_map, Function.comp_def] using retained
    _ = [[2, 2], [5]] := rfl

private def rowFixture
    (repeatedImage singleImage : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape) :
    Dataset where
  size := 3
  entry := fun position =>
    ⟨if position.val = 1 then singleImage else repeatedImage,
      labelAt position, #["original-0", "original-1", "original-2"][position]⟩

/-- Every actual collated and objective row has the selected image and label. The last
batch has one row, whose separately supplied image and label are retained. -/
theorem first_pass_rows
    (repeatedImage singleImage : TorchLean.Tensor Binary32 ModernEvaluationCollation.imageShape) :
    ∃ (result : PreparedPass (rowFixture repeatedImage singleImage))
      (first last : TrainingBatch 3),
      prepare (rowFixture repeatedImage singleImage) "train" 2 0 = .ok result ∧
      result.batches = [first, last] ∧
      (first.data (rowFixture repeatedImage singleImage)).size = 2 ∧
      (last.data (rowFixture repeatedImage singleImage)).size = 1 ∧
      (∀ row : Fin first.entries.size,
        (first.data (rowFixture repeatedImage singleImage)).labels row = 2 ∧
        TorchLean.Tensor.unstack (first.data (rowFixture repeatedImage singleImage)).images row =
          ModernClassifierMeasurement.classifierImage repeatedImage ∧
        TorchLean.Tensor.unstack first.tensors.target row = ModernClassifierObjective.oneHotRow 2 ∧
        TorchLean.Tensor.unstack (ModernClassifierObjective.oneHotTargets
          (first.data (rowFixture repeatedImage singleImage)).labels) row =
            ModernClassifierObjective.oneHotRow 2) ∧
      (∀ row : Fin last.entries.size,
        (last.data (rowFixture repeatedImage singleImage)).labels row = 5 ∧
        TorchLean.Tensor.unstack (last.data (rowFixture repeatedImage singleImage)).images row =
          ModernClassifierMeasurement.classifierImage singleImage ∧
        TorchLean.Tensor.unstack last.tensors.target row = ModernClassifierObjective.oneHotRow 5 ∧
        TorchLean.Tensor.unstack (ModernClassifierObjective.oneHotTargets
          (last.data (rowFixture repeatedImage singleImage)).labels) row =
            ModernClassifierObjective.oneHotRow 5) := by
  let entry : Fin 3 → Example := (rowFixture repeatedImage singleImage).entry
  let data : Dataset := ⟨3, entry⟩
  obtain ⟨result, returned, saved, _⟩ := three_returned data.entry
  rcases result with ⟨nextLoader, batches⟩
  have count := prepare_count returned
  change batches.length = (3 + 2 - 1) / 2 at count
  have countTwo : batches.length = 2 :=
    count.trans (show (3 + 2 - 1) / 2 = 2 from by decide)
  obtain ⟨first, last, rfl⟩ := List.length_eq_two.mp countTwo
  change [first.entries, last.entries] =
    [#[(0, sample (data.entry (0 : Fin 3))), (2, sample (data.entry (2 : Fin 3)))],
      #[(1, sample (data.entry (1 : Fin 3)))]] at saved
  have firstEntries : first.entries =
      #[(0, sample (data.entry (0 : Fin 3))), (2, sample (data.entry (2 : Fin 3)))] :=
    (List.cons.inj saved).1
  have lastEntries : last.entries = #[(1, sample (data.entry (1 : Fin 3)))] :=
    (List.cons.inj (List.cons.inj saved).2).1
  have firstSize : first.entries.size = 2 := congrArg Array.size firstEntries
  have lastSize : last.entries.size = 1 := congrArg Array.size lastEntries
  have firstPositions : first.entries.toList.map Prod.fst = [(0 : Fin 3), 2] := by
    rw [firstEntries] <;> rfl
  have lastPositions : last.entries.toList.map Prod.fst = [(1 : Fin 3)] := by
    rw [lastEntries] <;> rfl
  refine ⟨⟨nextLoader, [first, last]⟩, first, last, returned, rfl,
    firstSize, lastSize, ?_, ?_⟩
  · intro row
    have member : first.entries[row].1 ∈ first.entries.toList.map Prod.fst :=
      List.mem_map.mpr ⟨first.entries[row], Array.getElem_mem_toList row.isLt, rfl⟩
    rw [firstPositions] at member
    have notOne : first.entries[row].1.val ≠ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with zero | two
      · rw [zero]
        change (0 : Nat) ≠ 1
        decide
      · rw [two]
        change (2 : Nat) ≠ 1
        decide
    have label : (data.entry first.entries[row].1).label = (2 : Fin 10) := by
      change (if first.entries[row].1.val = 1 then (5 : Fin 10) else 2) = 2
      exact ite_eq_right notOne
    have image : (data.entry first.entries[row].1).image = repeatedImage := by
      change (if first.entries[row].1.val = 1 then singleImage else repeatedImage) = repeatedImage
      exact ite_eq_right notOne
    obtain ⟨labels, images, targets, objectives⟩ :=
      prepare_row returned 0 (by change 0 < 2; decide) row
    exact ⟨labels.trans label,
      images.trans (congrArg ModernClassifierMeasurement.classifierImage image),
      targets.trans (congrArg ModernClassifierObjective.oneHotRow label),
      objectives.trans (congrArg ModernClassifierObjective.oneHotRow label)⟩
  · intro row
    have member : last.entries[row].1 ∈ last.entries.toList.map Prod.fst :=
      List.mem_map.mpr ⟨last.entries[row], Array.getElem_mem_toList row.isLt, rfl⟩
    rw [lastPositions] at member
    have atOne : last.entries[row].1 = (1 : Fin 3) := List.mem_singleton.mp member
    have label : (data.entry last.entries[row].1).label = (5 : Fin 10) :=
      (congrArg (fun original : Fin 3 => (data.entry original).label) atOne).trans (by rfl)
    have image : (data.entry last.entries[row].1).image = singleImage :=
      (congrArg (fun original : Fin 3 => (data.entry original).image) atOne).trans (by rfl)
    obtain ⟨labels, images, targets, objectives⟩ :=
      prepare_row returned 1 (by change 1 < 2; decide) row
    exact ⟨labels.trans label,
      images.trans (congrArg ModernClassifierMeasurement.classifierImage image),
      targets.trans (congrArg ModernClassifierObjective.oneHotRow label),
      objectives.trans (congrArg ModernClassifierObjective.oneHotRow label)⟩

#print axioms ModernClassifierShuffle.next
#print axioms ModernClassifierShuffle.keyStep
#print axioms ModernClassifierShuffle.keyed
#print axioms ModernClassifierShuffle.positions
#print axioms ModernClassifierShuffle.loader
#print axioms ModernClassifierShuffle.PreparedPass.data
#print axioms ModernClassifierShuffle.prepare
#print axioms ModernClassifierShuffle.qsort_perm
#print axioms ModernClassifierShuffle.positions_perm
#print axioms ModernClassifierShuffle.positions_size
#print axioms ModernClassifierShuffle.shuffle_eq
#print axioms ModernClassifierShuffle.shuffle_nextSeed
#print axioms ModernClassifierShuffle.shuffle_size
#print axioms ModernClassifierShuffle.shuffle_toArray
#print axioms ModernClassifierShuffle.nextEpoch_eq
#print axioms ModernClassifierShuffle.prepare_eq
#print axioms ModernClassifierShuffle.prepare_of_batches
#print axioms ModernClassifierShuffle.prepare_spec
#print axioms ModernClassifierShuffle.prepare_nextLoader
#print axioms ModernClassifierShuffle.prepare_nextSeed
#print axioms ModernClassifierShuffle.prepare_source
#print axioms ModernClassifierShuffle.prepare_coverage
#print axioms ModernClassifierShuffle.prepare_list_coverage
#print axioms ModernClassifierShuffle.prepare_positions
#print axioms ModernClassifierShuffle.prepare_count
#print axioms ModernClassifierShuffle.prepare_batch_size
#print axioms ModernClassifierShuffle.prepare_total_size
#print axioms ModernClassifierShuffle.prepare_sizes
#print axioms ModernClassifierShuffle.prepare_entry
#print axioms ModernClassifierShuffle.prepare_row
#print axioms ModernClassifierShuffle.prepare_success_iff
#print axioms ModernClassifierShuffle.prepare_batching_error
#print axioms ModernClassifierShuffle.prepare_zero
#print axioms ModernClassifierShuffle.prepare_empty
#print axioms ModernClassifierShuffle.prepare_error
#print axioms ModernClassifierShuffle.nextEpoch_returned
#print axioms ModernClassifierShuffle.two_pass_seeds
#print axioms duplicate_images
#print axioms first_positions
#print axioms second_positions
#print axioms first_seed
#print axioms second_seed
#print axioms original_positions_permuted
#print axioms tied_keys
#print axioms three_pass
#print axioms two_successive_calls
#print axioms zero_batch_size
#print axioms empty_data
#print axioms empty_shuffle_seed
#print axioms second_pass_batches
#print axioms first_pass_labels
#print axioms first_pass_rows

end ModernClassifierShuffleChecks
