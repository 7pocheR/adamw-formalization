import ModernClassifierCifarInput

/-!
Small synthetic format checks, separate from the designated six-file input. Three records
exercise labels 0 and 9, repeated complete records, nonzero identity offsets, asymmetric
coordinates and pixel endpoints. No fixture is CIFAR data or a replication observation.
The image checks rewrite library projection theorems and select individual bytes; they do
not materialize or evaluate a classifier or a 60000-image dataset.
-/

namespace ModernClassifierCifarInputChecks

open ModernClassifierCifarInput ModernClassifierLabelledData
open ModernClassifierEvaluation (Binary32)
open TorchLean (Tensor)

/-- A sparse asymmetric synthetic pattern, specified by offsets inside one record. -/
private def syntheticPixel (offset : Nat) : UInt8 :=
  if offset = 1 then 0
  else if offset = 2 then 3
  else if offset = 33 then 7
  else if offset = 1025 then 11
  else if offset = 1092 then 149
  else if offset = 1123 then 37
  else if offset = 3072 then 255
  else 21

/-- Exactly three complete synthetic records, with identical pixels and selectable labels. -/
private def synthetic (labels : Fin 3 → UInt8) : ByteArray :=
  ⟨Array.ofFn fun address : Fin (recordBytes * 3) =>
    let record : Fin 3 := ⟨address.val / recordBytes, by
      have := address.isLt
      dsimp [recordBytes] at *
      omega⟩
    let offset := address.val % recordBytes
    if offset = 0 then labels record else syntheticPixel offset⟩

private theorem synthetic_size (labels : Fin 3 → UInt8) :
    (synthetic labels).size = recordBytes * 3 := by
  simp only [synthetic, ByteArray.size, Array.size_ofFn]

private theorem synthetic_label (labels : Fin 3 → UInt8) (record : Fin 3) :
    labelByte (synthetic labels) (synthetic_size labels) record = labels record := by
  fin_cases record <;>
    simp [labelByte, synthetic, ByteArray.getElem_eq_getElem_data, recordBytes]

private theorem synthetic_pixel (labels : Fin 3 → UInt8) (record : Fin 3)
    (channel : Fin 3) (row column : Fin 32) :
    pixelByte (synthetic labels) (synthetic_size labels) record channel row column =
      syntheticPixel (1 + 1024 * channel.val + 32 * row.val + column.val) := by
  have positive : 0 < 1 + 1024 * channel.val + 32 * row.val + column.val := by omega
  have small : 1 + 1024 * channel.val + 32 * row.val + column.val < 3073 := by
    have := channel.isLt
    have := row.isLt
    have := column.isLt
    omega
  have offset : pixelOffset record.val channel row column % recordBytes =
      1 + 1024 * channel.val + 32 * row.val + column.val := by
    dsimp [pixelOffset, recordBytes]
    omega
  simp only [pixelByte, synthetic, ByteArray.getElem_eq_getElem_data,
    Array.getElem_ofFn, offset, if_neg (Nat.ne_of_gt positive)]

private def labels (record : Fin 3) : UInt8 := if record.val = 1 then 9 else 0

private def fixture : ByteArray := synthetic labels

private theorem fixture_length : fixture.size = recordBytes * 3 := synthetic_size labels

private theorem fixture_label (record : Fin 3) :
    labelByte fixture fixture_length record = labels record :=
  synthetic_label labels record

private theorem fixture_pixel (record : Fin 3) (channel : Fin 3) (row column : Fin 32) :
    pixelByte fixture fixture_length record channel row column =
      syntheticPixel (1 + 1024 * channel.val + 32 * row.val + column.val) :=
  synthetic_pixel labels record channel row column

private theorem fixture_valid : LabelsValid fixture fixture_length := by
  intro record
  rw [fixture_label]
  fin_cases record <;> decide +kernel

private def fixtureData : Dataset := contents fixture fixture_length fixture_valid 41

/-- This value is the actual successful return of the generic decoder at count three. -/
theorem fixture_decoded : decode fixture 3 41 = .ok fixtureData :=
  decode_contents fixture fixture_length fixture_valid 41

private def metadata (data : Dataset) : List (Nat × String) :=
  List.ofFn fun record => ((data.entry record).label.val, (data.entry record).exampleId)

/-- Full ordered metadata, with duplicate labels retained and a nonzero starting identity. -/
theorem labels_and_nonzero_ids :
    (decode fixture 3 41).map metadata = .ok [(0, "41"), (9, "42"), (0, "43")] := by
  rw [fixture_decoded]
  change (Except.ok (metadata fixtureData) : Except DecodeFailure (List (Nat × String))) = _
  apply congrArg Except.ok
  simp only [metadata, fixtureData, contents, List.ofFn_succ, List.ofFn_zero, fixture,
    synthetic_label] <;> rfl

private theorem fixture_coordinate (record : Fin 3)
    (channel : Fin 3) (row column : Fin 32) :
    imageCoordinate (fixtureData.entry record).image channel row column =
      pixelScalar (syntheticPixel (1 + 1024 * channel.val + 32 * row.val + column.val)) := by
  change imageCoordinate (image fixture fixture_length record) channel row column = _
  rw [image_coordinate, fixture_pixel]

/-- Distinguish channels, adjacent columns, adjacent rows and a transposed row/column pair. -/
theorem asymmetric_coordinates :
    imageCoordinate (fixtureData.entry (0 : Fin 3)).image 0 0 0 = pixelScalar 0 ∧
    imageCoordinate (fixtureData.entry (0 : Fin 3)).image 0 0 1 = pixelScalar 3 ∧
    imageCoordinate (fixtureData.entry (0 : Fin 3)).image 0 1 0 = pixelScalar 7 ∧
    imageCoordinate (fixtureData.entry (0 : Fin 3)).image 1 0 0 = pixelScalar 11 ∧
    imageCoordinate (fixtureData.entry (0 : Fin 3)).image 1 2 3 = pixelScalar 149 ∧
    imageCoordinate (fixtureData.entry (0 : Fin 3)).image 1 3 2 = pixelScalar 37 ∧
    imageCoordinate (fixtureData.entry (0 : Fin 3)).image 2 31 31 = pixelScalar 255 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [fixture_coordinate]
  all_goals rfl

/-- Endpoint values are raw integer intensities in the software-binary32 semantics. -/
theorem pixel_endpoints :
    FloatLib.Floats.ExecFloat.Binary.toRat?
      (imageCoordinate (fixtureData.entry (0 : Fin 3)).image 0 0 0) = some 0 ∧
    FloatLib.Floats.ExecFloat.Binary.toRat?
      (imageCoordinate (fixtureData.entry (0 : Fin 3)).image 2 31 31) = some 255 := by
  constructor
  · rw [asymmetric_coordinates.1, pixelScalar_value] <;> rfl
  · rw [asymmetric_coordinates.2.2.2.2.2.2, pixelScalar_value] <;> rfl

private theorem identical_images (left right : Fin 3) :
    (fixtureData.entry left).image = (fixtureData.entry right).image := by
  change image fixture fixture_length left = image fixture fixture_length right
  unfold image
  apply congrArg Tensor.dim
  funext channel
  apply congrArg Tensor.dim
  funext row
  apply congrArg Tensor.dim
  funext column
  have sameByte : pixelByte fixture fixture_length left channel row column =
      pixelByte fixture fixture_length right channel row column :=
    (fixture_pixel left channel row column).trans (fixture_pixel right channel row column).symm
  exact congrArg (fun value : UInt8 => Tensor.scalar (pixelScalar value)) sameByte

private theorem contents_label_value (bytes : ByteArray) {count : Nat}
    (length : bytes.size = recordBytes * count) (valid : LabelsValid bytes length)
    (startIdentity : Nat) (record : Fin count) :
    ((contents bytes length valid startIdentity).entry record).label.val =
      (labelByte bytes length record).toNat := rfl

private theorem fixture_label_value (record : Fin 3) :
    (fixtureData.entry record).label.val = (labels record).toNat :=
  (contents_label_value fixture fixture_length fixture_valid 41 record).trans
    (congrArg UInt8.toNat (fixture_label record))

/-- Two complete records have the same pixels and label; both original positions remain. -/
theorem repeated_record_retained :
    (fixtureData.entry (0 : Fin 3)).image = (fixtureData.entry (2 : Fin 3)).image ∧
    (fixtureData.entry (0 : Fin 3)).label = (fixtureData.entry (2 : Fin 3)).label ∧
    (fixtureData.entry (0 : Fin 3)).exampleId ≠ (fixtureData.entry (2 : Fin 3)).exampleId ∧
    fixtureData.size = 3 := by
  refine ⟨identical_images (0 : Fin 3) (2 : Fin 3), ?_, ?_, rfl⟩
  · apply Fin.ext
    exact (fixture_label_value (0 : Fin 3)).trans (fixture_label_value (2 : Fin 3)).symm
  · intro same
    have unique : Function.Injective
        (fun position : Fin 3 => (fixtureData.entry position).exampleId) :=
      decode_unique fixture_decoded
    have equal : (0 : Fin 3) = (2 : Fin 3) := unique same
    exact (by decide : (0 : Fin 3) ≠ 2) equal

/-- The existing evaluation labels and one-hot sample targets refer to these same records. -/
theorem fixture_consumers :
    (evaluationSet fixtureData (by decide) (decode_unique fixture_decoded)).target
      (1 : Fin 3) = 9 ∧
    ((stream fixtureData).get (1 : Fin 3)).target = ModernClassifierObjective.oneHotRow 9 ∧
    imageCoordinate ((stream fixtureData).get (1 : Fin 3)).input 1 2 3 = pixelScalar 149 := by
  have label : (fixtureData.entry (1 : Fin 3)).label = 9 :=
    Fin.ext (fixture_label_value (1 : Fin 3))
  have associated := evaluation_association fixtureData (by decide)
    (decode_unique fixture_decoded) (1 : Fin 3)
  have evaluationLabel := associated.2.2.1.trans label
  refine ⟨evaluationLabel, ?_, ?_⟩
  · exact associated.2.2.2.trans
      (congrArg ModernClassifierObjective.oneHotRow evaluationLabel)
  · have pixels := congrArg (fun value : ModernClassifierMeasurement.ImageSample [10] =>
        imageCoordinate value.input 1 2 3) associated.1
    exact pixels.trans (fixture_coordinate (1 : Fin 3) 1 2 3)

private def short : ByteArray := fixture.extract 0 9218
private def extra : ByteArray := fixture.push 0

private theorem short_size : short.size = 9218 := by
  simp only [short, ByteArray.size_extract, fixture_length, recordBytes] <;> rfl

private theorem extra_size : extra.size = 9220 := by
  simp only [extra, ByteArray.size_push, fixture_length, recordBytes]

theorem short_complete_length_rejected :
    decode short 3 41 = .error (.length 9219 9218) := by
  have failed := decode_length_error short 3 41 (by rw [short_size]; decide)
  simpa only [short_size, recordBytes] using failed

theorem extra_complete_length_rejected :
    decode extra 3 41 = .error (.length 9219 9220) := by
  have failed := decode_length_error extra 3 41 (by rw [extra_size]; decide)
  simpa only [extra_size, recordBytes] using failed

private def invalidLabels (record : Fin 3) : UInt8 :=
  if record.val = 1 then 17 else if record.val = 2 then 255 else 0

/-- Two invalid labels are present. Position one, value 17, is reported before position two.
The starting identity 41 does not change the file-relative failure position. -/
theorem first_invalid_label_rejected :
    decode (synthetic invalidLabels) 3 41 = .error (.invalidLabel 1 17) := by
  have bad : 10 ≤ (labelByte (synthetic invalidLabels)
      (synthetic_size invalidLabels) (1 : Fin 3)).toNat := by
    rw [synthetic_label]
    decide +kernel
  have before : ∀ earlier : Fin 3, earlier.val < 1 →
      (labelByte (synthetic invalidLabels) (synthetic_size invalidLabels) earlier).toNat < 10 := by
    intro earlier below
    have zero : earlier = 0 := by apply Fin.ext; omega
    rw [zero, synthetic_label]
    decide +kernel
  have failed := decode_label_error (synthetic invalidLabels) (synthetic_size invalidLabels)
    41 (1 : Fin 3) bad before
  have selected : (labelByte (synthetic invalidLabels)
      (synthetic_size invalidLabels) (1 : Fin 3)).toNat = 17 := by
    rw [synthetic_label] <;> rfl
  change decode (synthetic invalidLabels) 3 41 =
    .error (.invalidLabel 1 (labelByte (synthetic invalidLabels)
      (synthetic_size invalidLabels) (1 : Fin 3)).toNat) at failed
  rw [selected] at failed
  exact failed

theorem empty_count_accepts_empty :
    (decode ByteArray.empty 0 73).map Dataset.size = .ok 0 := by
  rfl

theorem empty_count_rejects_extra :
    decode (ByteArray.empty.push 0) 0 73 = .error (.length 0 1) := by
  exact decode_length_error _ _ _ (by decide +kernel)

theorem positive_count_rejects_empty :
    decode ByteArray.empty 1 0 = .error (.length 3073 0) := by
  exact decode_length_error _ _ _ (by decide +kernel)

/-- A designated caller cannot treat a generic three-record success as an official file. -/
theorem generic_fixture_not_designated_file :
    decodeFile (.training 0) fixture 0 = .error ⟨.training 0, .length 30730000 9219⟩ := by
  apply decodeFile_error_iff.mpr
  refine ⟨.length 30730000 9219, ?_, rfl⟩
  have failed := decode_length_error fixture recordsPerFile 0 (by
    rw [fixture_length]
    decide +kernel)
  simpa only [fixture_length, recordBytes, recordsPerFile] using failed

/-- Only the first empty file is inspected in this designated-input rejection check. -/
theorem designated_missing_first_file :
    decodeSix { training := fun _ => ByteArray.empty, test := ByteArray.empty } =
      .error ⟨.training 0, .length 30730000 0⟩ := by
  have first : decodeFile (.training 0) ByteArray.empty 0 =
      .error ⟨.training 0, .length 30730000 0⟩ := by
    apply decodeFile_error_iff.mpr
    exact ⟨_, decode_length_error _ _ _ (by decide +kernel), rfl⟩
  simp only [decodeSix, first] <;> rfl

/-! Axiom dependencies of the decoder and its principal correspondence results. -/
#print axioms decode_spec
#print axioms decode_success_iff
#print axioms decode_error
#print axioms pixelScalar_value
#print axioms pixelScalar_raw_scale
#print axioms decode_coordinate_value
#print axioms decode_consumer_association
#print axioms decode_trainingBatches_labels
#print axioms decodeSix_training_spec
#print axioms decodeSix_test_spec
#print axioms decodeSix_success_iff
#print axioms decodeSix_unique
#print axioms decodeSix_ids_disjoint
#print axioms decodeSix_error

end ModernClassifierCifarInputChecks
