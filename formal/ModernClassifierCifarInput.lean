import ModernClassifierLabelledData
import Std.Data.String.ToNat
import Init.Data.ByteArray.Lemmas
import Init.Data.List.FinRange
import NN.Spec.Core.Context.Constants

/-!
Decode the CIFAR-10 binary record format into the existing labelled dataset.
Format specification: https://cave.cs.toronto.edu/kriz/cifar.html.
The supplied bytes identify contents and their order; no execution provenance or
statistical independence follows from positional example identities.
-/

namespace ModernClassifierCifarInput

open ModernClassifierLabelledData
open ModernClassifierEvaluation (Binary32)
open ModernEvaluationCollation (imageShape)
open TorchLean (Tensor)

/-- A label byte followed by three 32-by-32 channels. -/
def recordBytes : Nat := 3073

/-- File-relative record positions are reported before applying the identity offset. -/
inductive DecodeFailure where
  | length (expected actual : Nat)
  | invalidLabel (record value : Nat)
  deriving DecidableEq, Repr

/-- Offset of a channel-major, row-major pixel within one complete input file. -/
def pixelOffset (record : Nat) (channel : Fin 3) (row column : Fin 32) : Nat :=
  recordBytes * record + 1 + 1024 * channel.val + 32 * row.val + column.val

theorem labelOffset_lt {bytes : ByteArray} {count : Nat}
    (length : bytes.size = recordBytes * count) (record : Fin count) :
    recordBytes * record.val < bytes.size := by
  have := record.isLt
  dsimp [recordBytes] at length ⊢
  omega

theorem pixelOffset_lt {bytes : ByteArray} {count : Nat}
    (length : bytes.size = recordBytes * count) (record : Fin count)
    (channel : Fin 3) (row column : Fin 32) :
    pixelOffset record.val channel row column < bytes.size := by
  have := record.isLt
  have := channel.isLt
  have := row.isLt
  have := column.isLt
  dsimp [pixelOffset, recordBytes] at length ⊢
  omega

/-- No fallback byte is available: the exact-length proof supplies the bound. -/
def labelByte (bytes : ByteArray) {count : Nat}
    (length : bytes.size = recordBytes * count) (record : Fin count) : UInt8 :=
  bytes[recordBytes * record.val]'(labelOffset_lt length record)

def pixelByte (bytes : ByteArray) {count : Nat}
    (length : bytes.size = recordBytes * count) (record : Fin count)
    (channel : Fin 3) (row column : Fin 32) : UInt8 :=
  bytes[pixelOffset record.val channel row column]'(pixelOffset_lt length record channel row column)

/-- Convert the integer byte value once through the pinned software-binary32 context. -/
def pixelScalar (value : UInt8) : Binary32 :=
  Context.ofRat (value.toNat : Rat)

/-- A finite numerical obligation over sixteen adjacent unsigned integer values. -/
private def ByteConversionBlock (base : Nat) : Prop :=
  ∀ offset : Fin 16,
    FloatLib.Floats.ExecFloat.Binary.toRat?
      (Context.ofRat ((base + offset.val : Nat) : Rat) : Binary32) =
        some ((base + offset.val : Nat) : Rat)

private theorem byteConversion_0 : ByteConversionBlock 0 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_16 : ByteConversionBlock 16 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_32 : ByteConversionBlock 32 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_48 : ByteConversionBlock 48 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_64 : ByteConversionBlock 64 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_80 : ByteConversionBlock 80 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_96 : ByteConversionBlock 96 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_112 : ByteConversionBlock 112 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_128 : ByteConversionBlock 128 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_144 : ByteConversionBlock 144 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_160 : ByteConversionBlock 160 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_176 : ByteConversionBlock 176 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_192 : ByteConversionBlock 192 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_208 : ByteConversionBlock 208 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_224 : ByteConversionBlock 224 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_240 : ByteConversionBlock 240 := by
  unfold ByteConversionBlock
  decide +kernel

private theorem byteConversion_blocks (block : Fin 16) :
    ByteConversionBlock (16 * block.val) := by
  fin_cases block
  · exact byteConversion_0
  · exact byteConversion_16
  · exact byteConversion_32
  · exact byteConversion_48
  · exact byteConversion_64
  · exact byteConversion_80
  · exact byteConversion_96
  · exact byteConversion_112
  · exact byteConversion_128
  · exact byteConversion_144
  · exact byteConversion_160
  · exact byteConversion_176
  · exact byteConversion_192
  · exact byteConversion_208
  · exact byteConversion_224
  · exact byteConversion_240

/-- Software conversion preserves every byte's integer value exactly. The finite proof
covers all 256 values in sixteen bounded kernel decisions, with no numerical premise. -/
theorem pixelScalar_value (value : UInt8) :
    FloatLib.Floats.ExecFloat.Binary.toRat? (pixelScalar value) =
      some (value.toNat : Rat) := by
  have bounded : value.toNat < 256 := value.toFin.isLt
  let block : Fin 16 := ⟨value.toNat / 16, by omega⟩
  let offset : Fin 16 := ⟨value.toNat % 16, by omega⟩
  have restored : 16 * block.val + offset.val = value.toNat := by
    dsimp [block, offset]
    omega
  simpa only [pixelScalar, restored] using byteConversion_blocks block offset

theorem pixelScalar_raw_scale (value : UInt8) :
    ∃ q : Rat, FloatLib.Floats.ExecFloat.Binary.toRat? (pixelScalar value) = some q ∧
      0 ≤ q ∧ q ≤ 255 := by
  have bounded : value.toNat < 256 := value.toFin.isLt
  have upper : value.toNat ≤ 255 := by omega
  refine ⟨(value.toNat : Rat), pixelScalar_value value, Nat.cast_nonneg _, ?_⟩
  exact_mod_cast upper

/-- Coordinates are assembled by the existing tensor constructor. -/
def image (bytes : ByteArray) {count : Nat}
    (length : bytes.size = recordBytes * count) (record : Fin count) :
    Tensor Binary32 imageShape :=
  Tensor.dim fun channel : Fin 3 => Tensor.dim fun row : Fin 32 =>
    Tensor.dim fun column : Fin 32 =>
      Tensor.scalar (pixelScalar (pixelByte bytes length record channel row column))

/-- Read a coordinate by the library's leading-axis projections and scalar projection. -/
def imageCoordinate (value : Tensor Binary32 imageShape)
    (channel : Fin 3) (row column : Fin 32) : Binary32 :=
  Tensor.item (Tensor.unstack (Tensor.unstack (Tensor.unstack value channel) row) column)

theorem image_coordinate (bytes : ByteArray) {count : Nat}
    (length : bytes.size = recordBytes * count) (record : Fin count)
    (channel : Fin 3) (row column : Fin 32) :
    imageCoordinate (image bytes length record) channel row column =
      pixelScalar (pixelByte bytes length record channel row column) := by
  simp only [imageCoordinate, image, Tensor.unstack_dim, Tensor.item_scalar]

/-- The ordered finite search stops at the first label outside 0 through 9. -/
def firstInvalid {count : Nat} (labels : Fin count → Nat) : Option (Fin count) :=
  (List.finRange count).find? fun record => decide (10 ≤ labels record)

theorem firstInvalid_none_iff {count : Nat} (labels : Fin count → Nat) :
    firstInvalid labels = none ↔ ∀ record, labels record < 10 := by
  simp [firstInvalid, List.find?_eq_none, List.mem_finRange]

/-- The returned invalid position is minimal in the original record order. -/
theorem firstInvalid_some {count : Nat} {labels : Fin count → Nat} {record : Fin count}
    (found : firstInvalid labels = some record) :
    10 ≤ labels record ∧ ∀ earlier : Fin count, earlier.val < record.val → labels earlier < 10 := by
  obtain ⟨bad, preceding, suffix, ordered, before⟩ :=
    List.find?_eq_some_iff_append.mp found
  refine ⟨by simpa using bad, ?_⟩
  have precedingBound : preceding.length < (List.finRange count).length := by
    rw [ordered, List.length_append, List.length_cons]
    omega
  have selected := List.getElem_of_eq ordered (i := preceding.length) precedingBound
  rw [List.getElem_append_right (Nat.le_refl _)] at selected
  simp only [Nat.sub_self, List.getElem_cons_zero] at selected
  have position : preceding.length = record.val := by
    simpa only [List.getElem_finRange, Fin.val_cast] using congrArg Fin.val selected
  intro earlier below
  have inside : earlier.val < preceding.length := by omega
  have same := List.getElem_of_eq ordered (i := earlier.val)
    (by simpa only [List.length_finRange] using earlier.isLt)
  rw [List.getElem_append_left inside] at same
  have atEarlier : preceding[earlier.val] = earlier := by
    simpa only [List.getElem_finRange, Fin.cast_mk, Fin.eta] using same.symm
  have good := before preceding[earlier.val] (List.getElem_mem inside)
  rw [atEarlier] at good
  simpa using good

theorem firstInvalid_some_iff {count : Nat} (labels : Fin count → Nat) (record : Fin count) :
    firstInvalid labels = some record ↔
      10 ≤ labels record ∧
        ∀ earlier : Fin count, earlier.val < record.val → labels earlier < 10 := by
  constructor
  · exact firstInvalid_some
  · rintro ⟨bad, before⟩
    cases checked : firstInvalid labels with
    | none =>
        have good := (firstInvalid_none_iff labels).mp checked record
        omega
    | some actual =>
        obtain ⟨actualBad, actualBefore⟩ := firstInvalid_some checked
        have equal : actual = record := by
          apply Fin.ext
          by_contra different
          rcases lt_or_gt_of_ne different with smaller | larger
          · have := before actual smaller
            omega
          · have := actualBefore record larger
            omega
        simpa only [equal]

/-- Exact domain of valid labels, after complete length has been checked. -/
def LabelsValid (bytes : ByteArray) {count : Nat}
    (length : bytes.size = recordBytes * count) : Prop :=
  ∀ record : Fin count, (labelByte bytes length record).toNat < 10

/-- Construct the existing dataset without merging equal images or labels. -/
def contents (bytes : ByteArray) {count : Nat}
    (length : bytes.size = recordBytes * count) (valid : LabelsValid bytes length)
    (startIdentity : Nat) : Dataset where
  size := count
  entry := fun record =>
    { image := image bytes length record
      label := ⟨(labelByte bytes length record).toNat, valid record⟩
      exampleId := Nat.repr (startIdentity + record.val) }

/-- Total decoder. Length failure has priority over label inspection. -/
def decode (bytes : ByteArray) (count startIdentity : Nat) : Except DecodeFailure Dataset :=
  if length : bytes.size = recordBytes * count then
    match checked : firstInvalid (fun record => (labelByte bytes length record).toNat) with
    | some record => .error (.invalidLabel record.val (labelByte bytes length record).toNat)
    | none => .ok (contents bytes length ((firstInvalid_none_iff _).mp checked) startIdentity)
  else
    .error (.length (recordBytes * count) bytes.size)

/-- Success determines the entire dataset, not just its size or an association premise. -/
theorem decode_eq {bytes : ByteArray} {count startIdentity : Nat} {data : Dataset}
    (success : decode bytes count startIdentity = .ok data) :
    ∃ (length : bytes.size = recordBytes * count) (valid : LabelsValid bytes length),
      data = contents bytes length valid startIdentity := by
  unfold decode at success
  split at success
  · rename_i length
    split at success
    · cases success
    · rename_i checked
      cases success
      exact ⟨length, (firstInvalid_none_iff _).mp checked, rfl⟩
  · cases success

theorem decode_size {bytes : ByteArray} {count startIdentity : Nat} {data : Dataset}
    (success : decode bytes count startIdentity = .ok data) : data.size = count := by
  obtain ⟨length, valid, rfl⟩ := decode_eq success
  rfl

theorem decode_contents (bytes : ByteArray) {count : Nat}
    (length : bytes.size = recordBytes * count) (valid : LabelsValid bytes length)
    (startIdentity : Nat) :
    decode bytes count startIdentity = .ok (contents bytes length valid startIdentity) := by
  have checked := (firstInvalid_none_iff
    (fun record => (labelByte bytes length record).toNat)).mpr valid
  simp only [decode, dite_eq_left length]
  split
  · rename_i record found
    have impossible : (none : Option (Fin count)) = some record := checked.symm.trans found
    cases impossible
  · rfl

/-- Exact complete length and all label bytes in range are necessary and sufficient. -/
theorem decode_success_iff (bytes : ByteArray) (count startIdentity : Nat) :
    (∃ data, decode bytes count startIdentity = .ok data) ↔
      ∃ length : bytes.size = recordBytes * count, LabelsValid bytes length := by
  constructor
  · rintro ⟨data, success⟩
    obtain ⟨length, valid, _⟩ := decode_eq success
    exact ⟨length, valid⟩
  · rintro ⟨length, valid⟩
    exact ⟨_, decode_contents bytes length valid startIdentity⟩

theorem decode_length_error (bytes : ByteArray) (count startIdentity : Nat)
    (mismatch : bytes.size ≠ recordBytes * count) :
    decode bytes count startIdentity = .error (.length (recordBytes * count) bytes.size) := by
  simp only [decode, dite_eq_right mismatch]

theorem decode_label_error (bytes : ByteArray) {count : Nat}
    (length : bytes.size = recordBytes * count) (startIdentity : Nat) (record : Fin count)
    (bad : 10 ≤ (labelByte bytes length record).toNat)
    (before : ∀ earlier : Fin count, earlier.val < record.val →
      (labelByte bytes length earlier).toNat < 10) :
    decode bytes count startIdentity =
      .error (.invalidLabel record.val (labelByte bytes length record).toNat) := by
  have checked := (firstInvalid_some_iff
    (fun position => (labelByte bytes length position).toNat) record).mpr ⟨bad, before⟩
  simp only [decode, dite_eq_left length]
  split
  · rename_i actual found
    have equal : record = actual := Option.some.inj (checked.symm.trans found)
    cases equal
    rfl
  · rename_i found
    have impossible : some record = (none : Option (Fin count)) := checked.symm.trans found
    cases impossible

/-- Every reported failure is a real length mismatch or the first invalid original label. -/
theorem decode_error {bytes : ByteArray} {count startIdentity : Nat} {failure : DecodeFailure}
    (failed : decode bytes count startIdentity = .error failure) :
    (bytes.size ≠ recordBytes * count ∧
      failure = .length (recordBytes * count) bytes.size) ∨
    ∃ (length : bytes.size = recordBytes * count) (record : Fin count),
      failure = .invalidLabel record.val (labelByte bytes length record).toNat ∧
      10 ≤ (labelByte bytes length record).toNat ∧
      ∀ earlier : Fin count, earlier.val < record.val →
        (labelByte bytes length earlier).toNat < 10 := by
  unfold decode at failed
  split at failed
  · rename_i length
    split at failed
    · rename_i record checked
      cases failed
      exact Or.inr ⟨length, record, rfl, firstInvalid_some checked⟩
    · cases failed
  · rename_i mismatch
    cases failed
    exact Or.inl ⟨mismatch, rfl⟩

/-- Every returned label, decimal identity and pixel coordinate comes from the original
bytes. The quantification includes every position, irrespective of repeated contents. -/
theorem decode_spec {bytes : ByteArray} {count startIdentity : Nat} {data : Dataset}
    (success : decode bytes count startIdentity = .ok data) :
    ∃ (length : bytes.size = recordBytes * count) (sized : data.size = count),
      ∀ record : Fin count,
        let entry := data.entry (Fin.cast sized.symm record)
        entry.exampleId = Nat.repr (startIdentity + record.val) ∧
        entry.label.val = (labelByte bytes length record).toNat ∧
        ∀ (channel : Fin 3) (row column : Fin 32),
          imageCoordinate entry.image channel row column =
            pixelScalar (pixelByte bytes length record channel row column) := by
  obtain ⟨length, valid, rfl⟩ := decode_eq success
  refine ⟨length, rfl, ?_⟩
  intro record
  exact ⟨rfl, rfl, image_coordinate bytes length record⟩

/-- Each decoded image coordinate denotes the integer byte value on the raw 0--255 scale. -/
theorem decode_coordinate_value {bytes : ByteArray} {count startIdentity : Nat} {data : Dataset}
    (success : decode bytes count startIdentity = .ok data) :
    ∃ (length : bytes.size = recordBytes * count) (sized : data.size = count),
      ∀ (record : Fin count) (channel : Fin 3) (row column : Fin 32),
        FloatLib.Floats.ExecFloat.Binary.toRat?
          (imageCoordinate (data.entry (Fin.cast sized.symm record)).image channel row column) =
            some ((pixelByte bytes length record channel row column).toNat : Rat) := by
  obtain ⟨length, sized, associated⟩ := decode_spec success
  refine ⟨length, sized, ?_⟩
  intro record channel row column
  rw [(associated record).2.2 channel row column]
  exact pixelScalar_value _

theorem decode_identity {bytes : ByteArray} {count startIdentity : Nat} {data : Dataset}
    (success : decode bytes count startIdentity = .ok data) (position : Fin data.size) :
    (data.entry position).exampleId = Nat.repr (startIdentity + position.val) := by
  obtain ⟨length, valid, rfl⟩ := decode_eq success
  rfl

theorem decode_identity_number {bytes : ByteArray} {count startIdentity : Nat} {data : Dataset}
    (success : decode bytes count startIdentity = .ok data) (position : Fin data.size) :
    (data.entry position).exampleId.toNat? = some (startIdentity + position.val) := by
  rw [decode_identity success position, Nat.toNat?_repr]

/-- Decimal identities identify positions; injectivity makes no assertion about pixels. -/
theorem decode_unique {bytes : ByteArray} {count startIdentity : Nat} {data : Dataset}
    (success : decode bytes count startIdentity = .ok data) : UniqueIds data := by
  intro left right same
  change (data.entry left).exampleId = (data.entry right).exampleId at same
  rw [decode_identity success left, decode_identity success right] at same
  have equal := Nat.repr_injective same
  apply Fin.ext
  omega

/-- The generated sample and evaluation set consume the decoded image, label and identity.
Only nonemptiness is supplied; identity uniqueness follows from decoding. -/
theorem decode_consumer_association {bytes : ByteArray} {count startIdentity : Nat}
    {data : Dataset} (success : decode bytes count startIdentity = .ok data)
    (nonempty : 0 < data.size) :
    ∃ (length : bytes.size = recordBytes * count) (sized : data.size = count),
      ∀ record : Fin count,
        let position := Fin.cast sized.symm record
        let evaluation := evaluationSet data nonempty (decode_unique success)
        evaluation.exampleId position = Nat.repr (startIdentity + record.val) ∧
        (evaluation.target position).val = (labelByte bytes length record).toNat ∧
        ((stream data).get position).target = ModernClassifierObjective.oneHotRow
          (evaluation.target position) ∧
        ∀ (channel : Fin 3) (row column : Fin 32),
          imageCoordinate ((stream data).get position).input channel row column =
            pixelScalar (pixelByte bytes length record channel row column) := by
  obtain ⟨length, sized, associated⟩ := decode_spec success
  refine ⟨length, sized, ?_⟩
  intro record
  obtain ⟨identity, label, pixels⟩ := associated record
  exact ⟨identity, label,
    (evaluation_association data nonempty (decode_unique success)
      (Fin.cast sized.symm record)).2.2.2, pixels⟩

/-- The existing training adapter consumes all decoded integer labels in byte-record order.
The batching success is its actual return equation, not a desired label association. -/
theorem decode_trainingBatches_labels {bytes : ByteArray} {count startIdentity : Nat}
    {data : Dataset} (decoded : decode bytes count startIdentity = .ok data)
    {name : String} {batchSize : Nat} {batches : List ModernClassifierSeededSequence.DataBatch}
    (batched : trainingBatches data name batchSize = .ok batches) :
    ∃ length : bytes.size = recordBytes * count,
      (batches.map fun batch => List.ofFn fun row => (batch.labels row).val).flatten =
        List.ofFn fun record : Fin count => (labelByte bytes length record).toNat := by
  obtain ⟨length, valid, rfl⟩ := decode_eq decoded
  refine ⟨length, ?_⟩
  have labels := congrArg (List.map (fun label : Fin 10 => label.val))
    (trainingBatches_labels batched)
  simpa only [List.map_flatten, List.map_map, List.map_ofFn, Function.comp_def, contents]
    using labels

/-- The selected application supplies ordered training files 1 through 5 and one test file.
The zero-based `Fin 5` index is file number minus one. -/
structure RawInput where
  training : Fin 5 → ByteArray
  test : ByteArray

inductive InputFile where
  | training (index : Fin 5)
  | test
  deriving DecidableEq, Repr

structure FileFailure where
  file : InputFile
  reason : DecodeFailure
  deriving DecidableEq, Repr

def recordsPerFile : Nat := 10000

/-- Each individual file uses the same decoder. The size proof only transports its entry
function to the designated length; it supplies no new images or labels. -/
def decodeFile (file : InputFile) (bytes : ByteArray) (startIdentity : Nat) :
    Except FileFailure (Fin recordsPerFile → Example) :=
  match returned : decode bytes recordsPerFile startIdentity with
  | .error reason => .error ⟨file, reason⟩
  | .ok data => .ok fun record => data.entry (Fin.cast (decode_size returned).symm record)

theorem decodeFile_eq {file : InputFile} {bytes : ByteArray} {startIdentity : Nat}
    {entries : Fin recordsPerFile → Example}
    (success : decodeFile file bytes startIdentity = .ok entries) :
    ∃ (length : bytes.size = recordBytes * recordsPerFile) (valid : LabelsValid bytes length),
      entries = (contents bytes length valid startIdentity).entry := by
  unfold decodeFile at success
  split at success
  · cases success
  · rename_i data returned
    cases success
    obtain ⟨length, valid, rfl⟩ := decode_eq returned
    exact ⟨length, valid, rfl⟩

theorem decodeFile_contents (file : InputFile) (bytes : ByteArray)
    (length : bytes.size = recordBytes * recordsPerFile) (valid : LabelsValid bytes length)
    (startIdentity : Nat) :
    decodeFile file bytes startIdentity = .ok (contents bytes length valid startIdentity).entry := by
  have decoded := decode_contents bytes length valid startIdentity
  unfold decodeFile
  split
  · rename_i reason returned
    have impossible := decoded.symm.trans returned
    cases impossible
  · rename_i data returned
    have equal : data = contents bytes length valid startIdentity :=
      Except.ok.inj (returned.symm.trans decoded)
    cases equal
    rfl

theorem decodeFile_success_iff (file : InputFile) (bytes : ByteArray) (startIdentity : Nat) :
    (∃ entries, decodeFile file bytes startIdentity = .ok entries) ↔
      ∃ length : bytes.size = recordBytes * recordsPerFile, LabelsValid bytes length := by
  constructor
  · rintro ⟨entries, success⟩
    obtain ⟨length, valid, _⟩ := decodeFile_eq success
    exact ⟨length, valid⟩
  · rintro ⟨length, valid⟩
    exact ⟨_, decodeFile_contents file bytes length valid startIdentity⟩

theorem decodeFile_error_iff {file : InputFile} {bytes : ByteArray} {startIdentity : Nat}
    {failure : FileFailure} :
    decodeFile file bytes startIdentity = .error failure ↔
      ∃ reason, decode bytes recordsPerFile startIdentity = .error reason ∧
        failure = ⟨file, reason⟩ := by
  constructor
  · intro failed
    unfold decodeFile at failed
    split at failed
    · rename_i reason returned
      cases failed
      exact ⟨reason, returned, rfl⟩
    · cases failed
  · rintro ⟨reason, returned, rfl⟩
    unfold decodeFile
    split
    · rename_i actual found
      have equal : reason = actual := Except.error.inj (returned.symm.trans found)
      cases equal
      rfl
    · rename_i data found
      have impossible := returned.symm.trans found
      cases impossible

/-- Select one of the five decoded entry functions in file-number order. -/
def trainingEntries (a b c d e : Fin recordsPerFile → Example) :
    Fin 5 → Fin recordsPerFile → Example :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e Fin.elim0))))

/-- File number and record number for a position in the concatenated training contents. -/
def trainingFile (position : Fin 50000) : Fin 5 :=
  ⟨position.val / 10000, by have := position.isLt; omega⟩

def trainingRecord (position : Fin 50000) : Fin recordsPerFile :=
  ⟨position.val % 10000, by dsimp [recordsPerFile]; omega⟩

def trainingPosition (file : Fin 5) (record : Fin recordsPerFile) : Fin 50000 :=
  ⟨10000 * file.val + record.val, by
    have := file.isLt
    have inside : record.val < 10000 := record.isLt
    omega⟩

theorem trainingFile_position (file : Fin 5) (record : Fin recordsPerFile) :
    trainingFile (trainingPosition file record) = file := by
  apply Fin.ext
  have inside : record.val < 10000 := record.isLt
  dsimp [trainingFile, trainingPosition]
  omega

theorem trainingRecord_position (file : Fin 5) (record : Fin recordsPerFile) :
    trainingRecord (trainingPosition file record) = record := by
  apply Fin.ext
  have inside : record.val < 10000 := record.isLt
  dsimp [trainingRecord, trainingPosition]
  omega

theorem trainingPosition_parts (position : Fin 50000) :
    trainingPosition (trainingFile position) (trainingRecord position) = position := by
  apply Fin.ext
  dsimp [trainingPosition, trainingFile, trainingRecord]
  omega

theorem training_identity_equation (position : Fin 50000) :
    recordsPerFile * (trainingFile position).val + (trainingRecord position).val =
      position.val := by
  dsimp [recordsPerFile, trainingFile, trainingRecord]
  omega

/-- Combine decoded entries into the existing dataset type without a contents comparison. -/
def assemble (training : Fin 5 → Fin recordsPerFile → Example)
    (test : Fin recordsPerFile → Example) : Dataset × Dataset :=
  ({ size := 50000
     entry := fun position => training (trainingFile position) (trainingRecord position) },
   { size := recordsPerFile, entry := test })

/-- Decode complete training files in order, then the complete test file. The output is a
pair of existing datasets: training first, test second. IDs are positions in these contents. -/
def decodeSix (raw : RawInput) : Except FileFailure (Dataset × Dataset) := do
  let a ← decodeFile (.training 0) (raw.training 0) 0
  let b ← decodeFile (.training 1) (raw.training 1) 10000
  let c ← decodeFile (.training 2) (raw.training 2) 20000
  let d ← decodeFile (.training 3) (raw.training 3) 30000
  let e ← decodeFile (.training 4) (raw.training 4) 40000
  let t ← decodeFile .test raw.test 50000
  return assemble (trainingEntries a b c d e) t

theorem decodeSix_eq {raw : RawInput} {result : Dataset × Dataset}
    (success : decodeSix raw = .ok result) :
    ∃ a b c d e t,
      decodeFile (.training 0) (raw.training 0) 0 = .ok a ∧
      decodeFile (.training 1) (raw.training 1) 10000 = .ok b ∧
      decodeFile (.training 2) (raw.training 2) 20000 = .ok c ∧
      decodeFile (.training 3) (raw.training 3) 30000 = .ok d ∧
      decodeFile (.training 4) (raw.training 4) 40000 = .ok e ∧
      decodeFile .test raw.test 50000 = .ok t ∧
      result = assemble (trainingEntries a b c d e) t := by
  unfold decodeSix at success
  obtain ⟨a, ha, rest⟩ := ModernClassifierMeasurement.bind_eq_ok success
  obtain ⟨b, hb, rest⟩ := ModernClassifierMeasurement.bind_eq_ok rest
  obtain ⟨c, hc, rest⟩ := ModernClassifierMeasurement.bind_eq_ok rest
  obtain ⟨d, hd, rest⟩ := ModernClassifierMeasurement.bind_eq_ok rest
  obtain ⟨e, he, rest⟩ := ModernClassifierMeasurement.bind_eq_ok rest
  obtain ⟨t, ht, last⟩ := ModernClassifierMeasurement.bind_eq_ok rest
  exact ⟨a, b, c, d, e, t, ha, hb, hc, hd, he, ht, (Except.ok.inj last).symm⟩

theorem decodeSix_of_files (raw : RawInput) (a b c d e t : Fin recordsPerFile → Example)
    (ha : decodeFile (.training 0) (raw.training 0) 0 = .ok a)
    (hb : decodeFile (.training 1) (raw.training 1) 10000 = .ok b)
    (hc : decodeFile (.training 2) (raw.training 2) 20000 = .ok c)
    (hd : decodeFile (.training 3) (raw.training 3) 30000 = .ok d)
    (he : decodeFile (.training 4) (raw.training 4) 40000 = .ok e)
    (ht : decodeFile .test raw.test 50000 = .ok t) :
    decodeSix raw = .ok (assemble (trainingEntries a b c d e) t) := by
  simp only [decodeSix, ha, hb, hc, hd, he, ht]
  rfl

/-- All six files must have their exact complete lengths and valid label bytes. -/
def InputValid (raw : RawInput) : Prop :=
  (∀ file : Fin 5, ∃ length : (raw.training file).size = recordBytes * recordsPerFile,
    LabelsValid (raw.training file) length) ∧
  ∃ length : raw.test.size = recordBytes * recordsPerFile, LabelsValid raw.test length

theorem decodeSix_success_iff (raw : RawInput) :
    (∃ result, decodeSix raw = .ok result) ↔ InputValid raw := by
  constructor
  · rintro ⟨result, success⟩
    obtain ⟨a, b, c, d, e, t, ha, hb, hc, hd, he, ht, _⟩ := decodeSix_eq success
    refine ⟨?_, (decodeFile_success_iff .test raw.test 50000).mp ⟨t, ht⟩⟩
    intro file
    fin_cases file
    · exact (decodeFile_success_iff _ _ _).mp ⟨a, ha⟩
    · exact (decodeFile_success_iff _ _ _).mp ⟨b, hb⟩
    · exact (decodeFile_success_iff _ _ _).mp ⟨c, hc⟩
    · exact (decodeFile_success_iff _ _ _).mp ⟨d, hd⟩
    · exact (decodeFile_success_iff _ _ _).mp ⟨e, he⟩
  · rintro ⟨training, test⟩
    obtain ⟨a, ha⟩ := (decodeFile_success_iff (.training 0) (raw.training 0) 0).mpr (training 0)
    obtain ⟨b, hb⟩ := (decodeFile_success_iff (.training 1) (raw.training 1) 10000).mpr (training 1)
    obtain ⟨c, hc⟩ := (decodeFile_success_iff (.training 2) (raw.training 2) 20000).mpr (training 2)
    obtain ⟨d, hd⟩ := (decodeFile_success_iff (.training 3) (raw.training 3) 30000).mpr (training 3)
    obtain ⟨e, he⟩ := (decodeFile_success_iff (.training 4) (raw.training 4) 40000).mpr (training 4)
    obtain ⟨t, ht⟩ := (decodeFile_success_iff .test raw.test 50000).mpr test
    exact ⟨_, decodeSix_of_files raw a b c d e t ha hb hc hd he ht⟩

theorem decodeSix_sizes {raw : RawInput} {result : Dataset × Dataset}
    (success : decodeSix raw = .ok result) :
    result.1.size = 50000 ∧ result.2.size = 10000 := by
  obtain ⟨a, b, c, d, e, t, _, _, _, _, _, _, rfl⟩ := decodeSix_eq success
  exact ⟨rfl, rfl⟩

/-- The exact example at file/record position, derived from the actual six-file return. -/
theorem decodeSix_training_entries {raw : RawInput} {result : Dataset × Dataset}
    (success : decodeSix raw = .ok result) (file : Fin 5) :
    ∃ (length : (raw.training file).size = recordBytes * recordsPerFile)
      (valid : LabelsValid (raw.training file) length),
      ∀ record : Fin recordsPerFile,
        result.1.entry (Fin.cast (decodeSix_sizes success).1.symm (trainingPosition file record)) =
          (contents (raw.training file) length valid (recordsPerFile * file.val)).entry record := by
  obtain ⟨a, b, c, d, e, t, ha, hb, hc, hd, he, _, rfl⟩ := decodeSix_eq success
  have each : ∀ f : Fin 5,
      ∃ (length : (raw.training f).size = recordBytes * recordsPerFile)
        (valid : LabelsValid (raw.training f) length),
        trainingEntries a b c d e f =
          (contents (raw.training f) length valid (recordsPerFile * f.val)).entry := by
    intro f
    fin_cases f
    · exact decodeFile_eq ha
    · exact decodeFile_eq hb
    · exact decodeFile_eq hc
    · exact decodeFile_eq hd
    · exact decodeFile_eq he
  obtain ⟨length, valid, equal⟩ := each file
  refine ⟨length, valid, ?_⟩
  intro record
  change trainingEntries a b c d e (trainingFile (trainingPosition file record))
    (trainingRecord (trainingPosition file record)) = _
  rw [trainingFile_position, trainingRecord_position, equal]

theorem decodeSix_test_entries {raw : RawInput} {result : Dataset × Dataset}
    (success : decodeSix raw = .ok result) :
    ∃ (length : raw.test.size = recordBytes * recordsPerFile) (valid : LabelsValid raw.test length),
      ∀ record : Fin recordsPerFile,
        result.2.entry (Fin.cast (decodeSix_sizes success).2.symm record) =
          (contents raw.test length valid 50000).entry record := by
  obtain ⟨a, b, c, d, e, t, _, _, _, _, _, ht, rfl⟩ := decodeSix_eq success
  obtain ⟨length, valid, equal⟩ := decodeFile_eq ht
  exact ⟨length, valid, fun record => congrFun equal record⟩

/-- Training order is file number then record number, including every image coordinate. -/
theorem decodeSix_training_spec {raw : RawInput} {result : Dataset × Dataset}
    (success : decodeSix raw = .ok result) (file : Fin 5) :
    ∃ length : (raw.training file).size = recordBytes * recordsPerFile,
      ∀ record : Fin recordsPerFile,
        let entry := result.1.entry
          (Fin.cast (decodeSix_sizes success).1.symm (trainingPosition file record))
        entry.exampleId = Nat.repr (recordsPerFile * file.val + record.val) ∧
        entry.label.val = (labelByte (raw.training file) length record).toNat ∧
        ∀ (channel : Fin 3) (row column : Fin 32),
          imageCoordinate entry.image channel row column =
            pixelScalar (pixelByte (raw.training file) length record channel row column) := by
  obtain ⟨length, valid, entries⟩ := decodeSix_training_entries success file
  refine ⟨length, ?_⟩
  intro record
  dsimp only
  rw [entries record]
  exact ⟨rfl, rfl, image_coordinate (raw.training file) length record⟩

theorem decodeSix_test_spec {raw : RawInput} {result : Dataset × Dataset}
    (success : decodeSix raw = .ok result) :
    ∃ length : raw.test.size = recordBytes * recordsPerFile,
      ∀ record : Fin recordsPerFile,
        let entry := result.2.entry (Fin.cast (decodeSix_sizes success).2.symm record)
        entry.exampleId = Nat.repr (50000 + record.val) ∧
        entry.label.val = (labelByte raw.test length record).toNat ∧
        ∀ (channel : Fin 3) (row column : Fin 32),
          imageCoordinate entry.image channel row column =
            pixelScalar (pixelByte raw.test length record channel row column) := by
  obtain ⟨length, valid, entries⟩ := decodeSix_test_entries success
  refine ⟨length, ?_⟩
  intro record
  dsimp only
  rw [entries record]
  exact ⟨rfl, rfl, image_coordinate raw.test length record⟩

/-- Identity equations for every returned position, with no hypothesis on image inequality. -/
theorem decodeSix_identities {raw : RawInput} {result : Dataset × Dataset}
    (success : decodeSix raw = .ok result) :
    (∀ position : Fin result.1.size,
      (result.1.entry position).exampleId = Nat.repr position.val) ∧
    (∀ position : Fin result.2.size,
      (result.2.entry position).exampleId = Nat.repr (50000 + position.val)) := by
  obtain ⟨a, b, c, d, e, t, _, _, _, _, _, _, rfl⟩ := decodeSix_eq success
  constructor
  · intro position
    obtain ⟨length, associated⟩ := decodeSix_training_spec success (trainingFile position)
    have identity :
        ((assemble (trainingEntries a b c d e) t).1.entry
          (trainingPosition (trainingFile position) (trainingRecord position))).exampleId =
        Nat.repr (recordsPerFile * (trainingFile position).val + (trainingRecord position).val) :=
      (associated (trainingRecord position)).1
    rw [trainingPosition_parts position, training_identity_equation position] at identity
    exact identity
  · intro position
    obtain ⟨length, associated⟩ := decodeSix_test_spec success
    exact (associated position).1

theorem decodeSix_unique {raw : RawInput} {result : Dataset × Dataset}
    (success : decodeSix raw = .ok result) : UniqueIds result.1 ∧ UniqueIds result.2 := by
  obtain ⟨training, test⟩ := decodeSix_identities success
  constructor
  · intro left right same
    change (result.1.entry left).exampleId = (result.1.entry right).exampleId at same
    rw [training left, training right] at same
    exact Fin.ext (Nat.repr_injective same)
  · intro left right same
    change (result.2.entry left).exampleId = (result.2.entry right).exampleId at same
    rw [test left, test right] at same
    have equal := Nat.repr_injective same
    apply Fin.ext
    omega

/-- Disjoint identity ranges do not assert distinct pixel contents or independent samples. -/
theorem decodeSix_ids_disjoint {raw : RawInput} {result : Dataset × Dataset}
    (success : decodeSix raw = .ok result)
    (training : Fin result.1.size) (test : Fin result.2.size) :
    (result.1.entry training).exampleId ≠ (result.2.entry test).exampleId := by
  intro same
  obtain ⟨trainingId, testId⟩ := decodeSix_identities success
  rw [trainingId training, testId test] at same
  have equal := Nat.repr_injective same
  have below := training.isLt
  have sized := (decodeSix_sizes success).1
  omega

def fileBytes (raw : RawInput) : InputFile → ByteArray
  | .training index => raw.training index
  | .test => raw.test

def fileStart : InputFile → Nat
  | .training index => recordsPerFile * index.val
  | .test => 50000

/-- A six-file error retains an actual failed call of the generic decoder and its file.
The generic `decode_error` then supplies exact length or first-invalid-label information. -/
theorem decodeSix_error {raw : RawInput} {failure : FileFailure}
    (failed : decodeSix raw = .error failure) :
    decode (fileBytes raw failure.file) recordsPerFile (fileStart failure.file) =
      .error failure.reason := by
  unfold decodeSix at failed
  rcases ModernClassifierMeasurement.bind_eq_error failed with bad | ⟨a, _, rest⟩
  · obtain ⟨reason, returned, rfl⟩ := decodeFile_error_iff.mp bad
    exact returned
  · rcases ModernClassifierMeasurement.bind_eq_error rest with bad | ⟨b, _, rest⟩
    · obtain ⟨reason, returned, rfl⟩ := decodeFile_error_iff.mp bad
      exact returned
    · rcases ModernClassifierMeasurement.bind_eq_error rest with bad | ⟨c, _, rest⟩
      · obtain ⟨reason, returned, rfl⟩ := decodeFile_error_iff.mp bad
        exact returned
      · rcases ModernClassifierMeasurement.bind_eq_error rest with bad | ⟨d, _, rest⟩
        · obtain ⟨reason, returned, rfl⟩ := decodeFile_error_iff.mp bad
          exact returned
        · rcases ModernClassifierMeasurement.bind_eq_error rest with bad | ⟨e, _, rest⟩
          · obtain ⟨reason, returned, rfl⟩ := decodeFile_error_iff.mp bad
            exact returned
          · rcases ModernClassifierMeasurement.bind_eq_error rest with bad | ⟨t, _, last⟩
            · obtain ⟨reason, returned, rfl⟩ := decodeFile_error_iff.mp bad
              exact returned
            · cases last

/-- Both existing evaluation interfaces are available for every successful designated input.
The stream targets and the evaluation labels remain those of the returned datasets. -/
theorem decodeSix_consumers {raw : RawInput} {result : Dataset × Dataset}
    (success : decodeSix raw = .ok result) :
    ∃ (trainingPositive : 0 < result.1.size) (testPositive : 0 < result.2.size),
      (∀ position : Fin result.1.size,
        let evaluation := evaluationSet result.1 trainingPositive (decodeSix_unique success).1
        evaluation.exampleId position = Nat.repr position.val ∧
        evaluation.target position = (result.1.entry position).label ∧
        ((stream result.1).get position).input = (result.1.entry position).image ∧
        ((stream result.1).get position).target =
          ModernClassifierObjective.oneHotRow (evaluation.target position)) ∧
      (∀ position : Fin result.2.size,
        let evaluation := evaluationSet result.2 testPositive (decodeSix_unique success).2
        evaluation.exampleId position = Nat.repr (50000 + position.val) ∧
        evaluation.target position = (result.2.entry position).label ∧
        ((stream result.2).get position).input = (result.2.entry position).image ∧
        ((stream result.2).get position).target =
          ModernClassifierObjective.oneHotRow (evaluation.target position)) := by
  obtain ⟨trainingSize, testSize⟩ := decodeSix_sizes success
  have trainingPositive : 0 < result.1.size := by omega
  have testPositive : 0 < result.2.size := by omega
  refine ⟨trainingPositive, testPositive, ?_, ?_⟩
  · intro position
    exact ⟨(decodeSix_identities success).1 position, rfl, rfl,
      (evaluation_association result.1 trainingPositive (decodeSix_unique success).1 position).2.2.2⟩
  · intro position
    exact ⟨(decodeSix_identities success).2 position, rfl, rfl,
      (evaluation_association result.2 testPositive (decodeSix_unique success).2 position).2.2.2⟩

end ModernClassifierCifarInput
