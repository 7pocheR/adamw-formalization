import ModernClassifierLabelledData
import AdamW.ImagePreprocessing

/-!
Concrete preprocessing for the separately designated modern classifier.
The supplied channel-first binary32 tensors are interpreted at raw pixel scale
0–255. The type and this interpretation establish neither byte provenance nor
integer range, CIFAR membership or split association. The transformation is
total, including exceptional input values; no entries are filtered.

The six decimal rationals are each converted directly by Context.ofRat.
Normalization adds the negated converted mean and then divides by the converted
standard deviation, using the existing software-binary32 operations. Training
then reflects conditionally, pads with binary32 zero, and crops with x before y.
Validation only normalizes. These are the existing ImagePreprocessing functions,
not a historical mixed-format equivalence or an exact-real numerical model.

Augmentation has its own SeedCounter. Each request samples index zero under
keyOf seed counter and advances by one. The uniform request uses denominator
2^32 and software binary64 before the existing raw-word comparison with one-half.
Offsets use the existing modular draw with denominator upper+1. These definitions
assert no distribution law or independence. keyOf reads seed plus counter modulo
2^64, so separate fields can still select the same keys. The traversal introduces
no shuffle. It does not model mutable runtime random consumption, worker
scheduling or native execution.
-/

namespace ModernClassifierPreprocessing

open ModernClassifierEvaluation (Binary32)
open ModernClassifierRandomness (SeedCounter)
open ModernClassifierLabelledData (Dataset Example UniqueIds)
open AdamW.ImagePreprocessing

abbrev Binary64 := FloatLib.Floats.ExecFloat.Binary 11 52

/-- Exact nominal decimal constants, before the single backend conversion. -/
def meanRat : Fin 3 → Rat := ![1253 / 10, 123, 1139 / 10]

def stdRat : Fin 3 → Rat := ![63, 621 / 10, 667 / 10]

def constants : Normalization Binary32 where
  mean channel := Context.ofRat (meanRat channel)
  std channel := Context.ofRat (stdRat channel)

def arithmetic : Arithmetic Binary32 Binary32 where
  addScalar := (· + ·)
  divScalar := (· / ·)
  negateScalar := Neg.neg

/-- Read channel, row and column without a permutation or scalar conversion. -/
def toImage {height width : Nat} (input : TorchLean.Tensor Binary32 [3, height, width]) :
    Image Binary32 height width :=
  fun channel row column => input (channel, row, column, PUnit.unit)

/-- The existing tensor constructor, at those same three coordinates. -/
def toTensor {height width : Nat} (input : Image Binary32 height width) :
    TorchLean.Tensor Binary32 [3, height, width] :=
  TorchLean.Tensor.Internal.Rep.ofFn fun coordinate =>
    input coordinate.1 coordinate.2.1 coordinate.2.2.1

theorem toTensor_coordinate {height width : Nat} (input : Image Binary32 height width)
    (channel : Fin 3) (row : Fin height) (column : Fin width) :
    toTensor input (channel, row, column, PUnit.unit) = input channel row column :=
  TorchLean.Tensor.Internal.Rep.get_ofFn _ _

theorem toImage_toTensor {height width : Nat} (input : Image Binary32 height width) :
    toImage (toTensor input) = input := by
  funext channel row column
  exact toTensor_coordinate input channel row column

theorem toTensor_toImage {height width : Nat}
    (input : TorchLean.Tensor Binary32 [3, height, width]) :
    toTensor (toImage input) = input := by
  apply TorchLean.Tensor.Internal.Rep.ext
  rintro ⟨channel, row, column, tail⟩
  cases tail
  exact toTensor_coordinate (toImage input) channel row column

/-- One augmentation request, not the Shake advance-by-24 transition. -/
def nextRequest (state : SeedCounter) : SeedCounter :=
  ⟨state.seed, state.counter + 1⟩

def requestNat (denominator : Nat) (state : SeedCounter) : Nat × SeedCounter :=
  (Spec.Random.sampleNat (Spec.Random.keyOf state.seed state.counter) 0 denominator,
    nextRequest state)

theorem requestNat_bound (denominator : Nat) (positive : 0 < denominator)
    (state : SeedCounter) : (requestNat denominator state).1 < denominator :=
  Nat.mod_lt _ positive

/-- Serialize the complete software-binary64 word; no host Float is used. -/
def uniformWord (state : SeedCounter) : AdamW.BinaryFloat.Word AdamW.BinaryFloat.binary64 :=
  (FloatLib.Floats.ExecFloat.Binary.toModel
    (Spec.Random.sampleUnit (α := Binary64) (requestNat (2 ^ 32) state).1 (2 ^ 32))).toBits

def generator : Generator SeedCounter where
  uniform state := (uniformWord state, nextRequest state)
  offset upper state :=
    let request := requestNat (upper + 1) state
    (⟨request.1, requestNat_bound (upper + 1) (Nat.succ_pos upper) state⟩, request.2)

theorem generator_uniform (state : SeedCounter) :
    generator.uniform state = (uniformWord state, nextRequest state) := rfl

theorem generator_offset (upper : Nat) (state : SeedCounter) :
    (generator.offset upper state).1.val =
      Spec.Random.sampleNat (Spec.Random.keyOf state.seed state.counter) 0 (upper + 1) ∧
      (generator.offset upper state).2 = nextRequest state := ⟨rfl, rfl⟩

def trainingImage (input : TorchLean.Tensor Binary32 [3, 32, 32]) (state : SeedCounter) :
    Result Binary32 SeedCounter :=
  training arithmetic constants (0 : Binary32) generator (toImage input) state

def validationImage (input : TorchLean.Tensor Binary32 [3, 32, 32]) (state : SeedCounter) :
    Result Binary32 SeedCounter :=
  validation arithmetic constants (toImage input) state

/-- State before supplied position n, derived below from the ordered traversal. -/
def rowState (initial : SeedCounter) (n : Nat) : SeedCounter :=
  ⟨initial.seed, initial.counter + 3 * n⟩

theorem rowState_zero (initial : SeedCounter) : rowState initial 0 = initial := by
  cases initial
  rfl

theorem rowState_add (initial : SeedCounter) (m n : Nat) :
    rowState (rowState initial m) n = rowState initial (m + n) := by
  cases initial
  simp [rowState, Nat.mul_add, Nat.add_assoc]

theorem trainingImage_state (input : TorchLean.Tensor Binary32 [3, 32, 32])
    (state : SeedCounter) : (trainingImage input state).state = rowState state 1 := by
  cases state
  rfl

theorem trainingImage_nextRow (input : TorchLean.Tensor Binary32 [3, 32, 32])
    (initial : SeedCounter) (position : Nat) :
    (trainingImage input (rowState initial position)).state = rowState initial (position + 1) :=
  (trainingImage_state input (rowState initial position)).trans (rowState_add initial position 1)

theorem trainingImage_requests (input : TorchLean.Tensor Binary32 [3, 32, 32])
    (state : SeedCounter) :
    (trainingImage input state).requests = [.uniform, .integer 0 8, .integer 0 8] := rfl

theorem validationImage_state (input : TorchLean.Tensor Binary32 [3, 32, 32])
    (state : SeedCounter) :
    (validationImage input state).state = state ∧
      (validationImage input state).requests = [] := ⟨rfl, rfl⟩

private def trainingExample (entry : Example) (state : SeedCounter) : Example × SeedCounter :=
  let result := trainingImage entry.image state
  ({ entry with image := toTensor result.image }, result.state)

private theorem trainingExample_state (entry : Example) (state : SeedCounter) :
    (trainingExample entry state).2 = rowState state 1 :=
  trainingImage_state entry.image state

/-- Structural recursion visits the head, then passes its actual post-state
to the tail. The output function only selects from that traversal's results. -/
private def traverse : (n : Nat) → (Fin n → Example) → SeedCounter →
    (Fin n → Example) × SeedCounter
  | 0, _, state => (Fin.elim0, state)
  | n + 1, entries, state =>
      let headResult := trainingExample (entries 0) state
      let tailResult := traverse n (fun index => entries index.succ) headResult.2
      (Fin.cases headResult.1 tailResult.1, tailResult.2)

private theorem traverse_spec : ∀ (n : Nat) (entries : Fin n → Example) (state : SeedCounter),
    (traverse n entries state).2 = rowState state n ∧
      ∀ index : Fin n, (traverse n entries state).1 index =
        (trainingExample (entries index) (rowState state index.val)).1 := by
  intro n
  induction n with
  | zero =>
      intro entries state
      exact ⟨(rowState_zero state).symm, fun index => Fin.elim0 index⟩
  | succ n ih =>
      intro entries state
      let headResult := trainingExample (entries 0) state
      have tailResult := ih (fun index => entries index.succ) headResult.2
      constructor
      · change (traverse n (fun index => entries index.succ) headResult.2).2 = _
        rw [tailResult.1]
        change rowState (trainingExample (entries 0) state).2 n = rowState state (n + 1)
        rw [trainingExample_state, rowState_add]
        congr 1
        omega
      · intro index
        refine Fin.cases ?_ (fun rest => ?_) index
        · change (trainingExample (entries 0) state).1 =
            (trainingExample (entries 0) (rowState state 0)).1
          rw [rowState_zero]
        · change (traverse n (fun index => entries index.succ) headResult.2).1 rest =
            (trainingExample (entries rest.succ) (rowState state rest.succ.val)).1
          rw [tailResult.2 rest]
          change (trainingExample (entries rest.succ)
              (rowState (trainingExample (entries 0) state).2 rest.val)).1 = _
          rw [trainingExample_state, rowState_add]
          have same : 1 + rest.val = rest.succ.val := by
            change 1 + rest.val = rest.val + 1
            exact Nat.add_comm 1 rest.val
          rw [same]

/-- Preprocess every supplied training entry in index order, retaining the final state. -/
def trainingDataset (data : Dataset) (state : SeedCounter) : Dataset × SeedCounter :=
  let result := traverse data.size data.entry state
  (⟨data.size, result.1⟩, result.2)

private def validationData (size : Nat) (entries : Fin size → Example)
    (images : Fin size → TorchLean.Tensor Binary32 [3, 32, 32]) : Dataset :=
  ⟨size, fun index => { entries index with image := images index }⟩

private theorem validationData_size (size : Nat) (entries : Fin size → Example)
    (images : Fin size → TorchLean.Tensor Binary32 [3, 32, 32]) :
    (validationData size entries images).size = size := rfl

private theorem validationData_image (size : Nat) (entries : Fin size → Example)
    (images : Fin size → TorchLean.Tensor Binary32 [3, 32, 32]) (index : Fin size) :
    ((validationData size entries images).entry
      (Fin.cast (validationData_size size entries images).symm index)).image = images index := rfl

private theorem validationData_label (size : Nat) (entries : Fin size → Example)
    (images : Fin size → TorchLean.Tensor Binary32 [3, 32, 32]) (index : Fin size) :
    ((validationData size entries images).entry
      (Fin.cast (validationData_size size entries images).symm index)).label =
        (entries index).label := rfl

private theorem validationData_id (size : Nat) (entries : Fin size → Example)
    (images : Fin size → TorchLean.Tensor Binary32 [3, 32, 32]) (index : Fin size) :
    ((validationData size entries images).entry
      (Fin.cast (validationData_size size entries images).symm index)).exampleId =
        (entries index).exampleId := rfl

private theorem validationData_unique (size : Nat) (entries : Fin size → Example)
    (images : Fin size → TorchLean.Tensor Binary32 [3, 32, 32])
    (unique : UniqueIds ⟨size, entries⟩) : UniqueIds (validationData size entries images) := by
  dsimp only [UniqueIds, validationData]
  exact unique

private theorem validationData_evaluationSet (size : Nat) (entries : Fin size → Example)
    (images : Fin size → TorchLean.Tensor Binary32 [3, 32, 32])
    (nonempty : 0 < size) (unique : UniqueIds ⟨size, entries⟩) :
    ModernClassifierLabelledData.evaluationSet (validationData size entries images)
        (Nat.lt_of_lt_of_eq (k := (validationData size entries images).size)
          nonempty (validationData_size size entries images).symm)
        (validationData_unique size entries images unique) =
      cast (congrArg (fun n => AdamW.EvaluationSet n 10)
        (validationData_size size entries images).symm)
        (ModernClassifierLabelledData.evaluationSet ⟨size, entries⟩ nonempty unique) := rfl

private theorem validationData_stream_size (size : Nat) (entries : Fin size → Example)
    (images : Fin size → TorchLean.Tensor Binary32 [3, 32, 32]) :
    (ModernClassifierLabelledData.stream (validationData size entries images)).size = size := rfl

private theorem validationData_sample (size : Nat) (entries : Fin size → Example)
    (images : Fin size → TorchLean.Tensor Binary32 [3, 32, 32]) (index : Fin size) :
    ((ModernClassifierLabelledData.stream (validationData size entries images)).get
      (Fin.cast (validationData_stream_size size entries images).symm index)).input =
        images index ∧
      ((ModernClassifierLabelledData.stream (validationData size entries images)).get
        (Fin.cast (validationData_stream_size size entries images).symm index)).target =
          ModernClassifierObjective.oneHotRow (entries index).label := ⟨rfl, rfl⟩

/-- Validation calls the existing normalization-only operation and consumes no requests. -/
def validationDataset (data : Dataset) (state : SeedCounter) : Dataset × SeedCounter :=
  (validationData data.size data.entry
    (fun index => toTensor (validationImage (data.entry index).image state).image), state)

private theorem validationDataset_eq (data : Dataset) (state : SeedCounter) :
    validationDataset data state =
      (⟨data.size, fun index =>
        { data.entry index with image := toTensor (validationImage (data.entry index).image state).image }⟩,
        state) := rfl

theorem trainingDataset_size (data : Dataset) (state : SeedCounter) :
    (trainingDataset data state).1.size = data.size := rfl

theorem validationDataset_size (data : Dataset) (state : SeedCounter) :
    (validationDataset data state).1.size = data.size :=
  validationData_size data.size data.entry
    (fun index => toTensor (validationImage (data.entry index).image state).image)

theorem trainingDataset_state (data : Dataset) (state : SeedCounter) :
    (trainingDataset data state).2 = rowState state data.size :=
  (traverse_spec data.size data.entry state).1

theorem trainingDataset_counter (data : Dataset) (state : SeedCounter) :
    (trainingDataset data state).2.seed = state.seed ∧
      (trainingDataset data state).2.counter = state.counter + 3 * data.size := by
  rw [trainingDataset_state]
  exact ⟨rfl, rfl⟩

theorem validationDataset_state (data : Dataset) (state : SeedCounter) :
    (validationDataset data state).2 = state := rfl

theorem trainingDataset_entry (data : Dataset) (state : SeedCounter) (index : Fin data.size) :
    (trainingDataset data state).1.entry index =
      { data.entry index with
        image := toTensor (trainingImage (data.entry index).image (rowState state index.val)).image } :=
  (traverse_spec data.size data.entry state).2 index

theorem trainingDataset_image (data : Dataset) (state : SeedCounter) (index : Fin data.size) :
    toImage ((trainingDataset data state).1.entry index).image =
      (training arithmetic constants (0 : Binary32) generator
        (toImage (data.entry index).image) (rowState state index.val)).image := by
  rw [trainingDataset_entry]
  exact toImage_toTensor
    (trainingImage (data.entry index).image (rowState state index.val)).image

theorem validationDataset_image (data : Dataset) (state : SeedCounter) (index : Fin data.size) :
    toImage ((validationDataset data state).1.entry
      (Fin.cast (validationDataset_size data state).symm index)).image =
      (validation arithmetic constants (toImage (data.entry index).image) state).image := by
  exact (congrArg toImage (validationData_image data.size data.entry
    (fun position => toTensor (validationImage (data.entry position).image state).image)
    index)).trans (toImage_toTensor
      (validation arithmetic constants (toImage (data.entry index).image) state).image)

theorem trainingDataset_label (data : Dataset) (state : SeedCounter) (index : Fin data.size) :
    ((trainingDataset data state).1.entry index).label = (data.entry index).label := by
  rw [trainingDataset_entry]

theorem trainingDataset_id (data : Dataset) (state : SeedCounter) (index : Fin data.size) :
    ((trainingDataset data state).1.entry index).exampleId = (data.entry index).exampleId := by
  rw [trainingDataset_entry]

theorem validationDataset_label (data : Dataset) (state : SeedCounter) (index : Fin data.size) :
    ((validationDataset data state).1.entry
      (Fin.cast (validationDataset_size data state).symm index)).label =
        (data.entry index).label :=
  validationData_label data.size data.entry
    (fun position => toTensor (validationImage (data.entry position).image state).image) index

theorem validationDataset_id (data : Dataset) (state : SeedCounter) (index : Fin data.size) :
    ((validationDataset data state).1.entry
      (Fin.cast (validationDataset_size data state).symm index)).exampleId =
        (data.entry index).exampleId :=
  validationData_id data.size data.entry
    (fun position => toTensor (validationImage (data.entry position).image state).image) index

theorem trainingDataset_unique (data : Dataset) (state : SeedCounter) (unique : UniqueIds data) :
    UniqueIds (trainingDataset data state).1 := by
  intro left right same
  apply unique
  exact (trainingDataset_id data state left).symm.trans
    (same.trans (trainingDataset_id data state right))

theorem validationDataset_unique (data : Dataset) (state : SeedCounter) (unique : UniqueIds data) :
    UniqueIds (validationDataset data state).1 :=
  validationData_unique data.size data.entry
    (fun index => toTensor (validationImage (data.entry index).image state).image) unique

/-- The evaluator's identities and targets are exactly those of the supplied test data. -/
theorem validationDataset_evaluationSet (data : Dataset) (state : SeedCounter)
    (nonempty : 0 < data.size) (unique : UniqueIds data) :
    ModernClassifierLabelledData.evaluationSet (validationDataset data state).1
        (Nat.lt_of_lt_of_eq (k := (validationDataset data state).1.size)
          nonempty (validationDataset_size data state).symm)
        (validationDataset_unique data state unique) =
      cast (congrArg (fun n => AdamW.EvaluationSet n 10) (validationDataset_size data state).symm)
        (ModernClassifierLabelledData.evaluationSet data nonempty unique) :=
  validationData_evaluationSet data.size data.entry
    (fun index => toTensor (validationImage (data.entry index).image state).image) nonempty unique

private theorem validationDataset_stream_size (data : Dataset) (state : SeedCounter) :
    (ModernClassifierLabelledData.stream (validationDataset data state).1).size = data.size :=
  validationData_stream_size data.size data.entry
    (fun index => toTensor (validationImage (data.entry index).image state).image)

/-- The stream actually consumed by measurement contains the normalized image
and the original label's existing one-hot target at the same position. -/
theorem validationDataset_sample (data : Dataset) (state : SeedCounter) (index : Fin data.size) :
    ((ModernClassifierLabelledData.stream (validationDataset data state).1).get
      (Fin.cast (validationDataset_stream_size data state).symm index)).input =
      toTensor (validation arithmetic constants (toImage (data.entry index).image) state).image ∧
    ((ModernClassifierLabelledData.stream (validationDataset data state).1).get
      (Fin.cast (validationDataset_stream_size data state).symm index)).target =
      ModernClassifierObjective.oneHotRow (data.entry index).label :=
  validationData_sample data.size data.entry
    (fun position => toTensor (validationImage (data.entry position).image state).image) index

end ModernClassifierPreprocessing
