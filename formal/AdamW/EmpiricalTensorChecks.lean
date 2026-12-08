import AdamW.EmpiricalTensor

/-! Unexecuted regression propositions. Expected values are independent literals
or arithmetic conditions, not snapshots of a host implementation's output. -/

namespace AdamW.EmpiricalTensor.Checks

theorem little_endian_orientation :
    littleEndian [1, 2, 3, 4] = 67305985 := by decide

theorem not_big_endian_orientation :
    littleEndian [1, 2, 3, 4] ≠ 16909060 := by decide

theorem int32_maximum :
    signedInteger (wordOfBytes .int32 [255, 255, 255, 127] (by decide)) =
      2147483647 := by
  norm_num [signedInteger, wordOfBytes_toNat, littleEndian, DType.bits, DType.width]

theorem int32_minimum :
    signedInteger (wordOfBytes .int32 [0, 0, 0, 128] (by decide)) =
      -2147483648 := by
  norm_num [signedInteger, wordOfBytes_toNat, littleEndian, DType.bits, DType.width]

theorem int32_minus_one :
    signedInteger (wordOfBytes .int32 [255, 255, 255, 255] (by decide)) = -1 := by
  norm_num [signedInteger, wordOfBytes_toNat, littleEndian, DType.bits, DType.width]

theorem int64_maximum :
    signedInteger (wordOfBytes .int64 [255, 255, 255, 255, 255, 255, 255, 127]
      (by decide)) = 9223372036854775807 := by
  norm_num [signedInteger, wordOfBytes_toNat, littleEndian, DType.bits, DType.width]

theorem int64_minimum :
    signedInteger (wordOfBytes .int64 [0, 0, 0, 0, 0, 0, 0, 128]
      (by decide)) = -9223372036854775808 := by
  norm_num [signedInteger, wordOfBytes_toNat, littleEndian, DType.bits, DType.width]

theorem int64_minus_one :
    signedInteger (wordOfBytes .int64 [255, 255, 255, 255, 255, 255, 255, 255]
      (by decide)) = -1 := by
  norm_num [signedInteger, wordOfBytes_toNat, littleEndian, DType.bits, DType.width]

def positiveZero32 : Element .binary32 := wordOfBytes .binary32 [0, 0, 0, 0] (by decide)
def negativeZero32 : Element .binary32 := wordOfBytes .binary32 [0, 0, 0, 128] (by decide)
def positiveZero64 : Element .binary64 :=
  wordOfBytes .binary64 [0, 0, 0, 0, 0, 0, 0, 0] (by decide)
def negativeZero64 : Element .binary64 :=
  wordOfBytes .binary64 [0, 0, 0, 0, 0, 0, 0, 128] (by decide)

theorem zero32_words :
    positiveZero32.toNat = 0 ∧ negativeZero32.toNat = 2147483648 := by
  norm_num [positiveZero32, negativeZero32, littleEndian]

theorem zero64_words :
    positiveZero64.toNat = 0 ∧ negativeZero64.toNat = 9223372036854775808 := by
  norm_num [positiveZero64, negativeZero64, littleEndian]

theorem zero32_distinct : positiveZero32 ≠ negativeZero32 := by
  intro h
  have hv := congrArg BitVec.toNat h
  rw [zero32_words.1, zero32_words.2] at hv
  norm_num at hv

theorem zero64_distinct : positiveZero64 ≠ negativeZero64 := by
  intro h
  have hv := congrArg BitVec.toNat h
  rw [zero64_words.1, zero64_words.2] at hv
  norm_num at hv

theorem positiveZero32_value : elementRat .binary32 positiveZero32 = some 0 := by
  change BinaryFloat.toRat (fmt := BinaryFloat.binary32)
    (wordOfBytes .binary32 [0, 0, 0, 0] _) = some 0
  apply (BinaryFloat.toRat_zero_iff _).mpr
  constructor
  · rw [(binary32_fields [0, 0, 0, 0] (by decide)).2.1] <;> decide
  · rw [(binary32_fields [0, 0, 0, 0] (by decide)).1] <;> decide

theorem negativeZero32_value : elementRat .binary32 negativeZero32 = some 0 := by
  change BinaryFloat.toRat (fmt := BinaryFloat.binary32)
    (wordOfBytes .binary32 [0, 0, 0, 128] _) = some 0
  apply (BinaryFloat.toRat_zero_iff _).mpr
  constructor
  · rw [(binary32_fields [0, 0, 0, 128] (by decide)).2.1] <;> decide
  · rw [(binary32_fields [0, 0, 0, 128] (by decide)).1] <;> decide

theorem positiveZero64_value : elementRat .binary64 positiveZero64 = some 0 := by
  change BinaryFloat.toRat (fmt := BinaryFloat.binary64)
    (wordOfBytes .binary64 [0, 0, 0, 0, 0, 0, 0, 0] _) = some 0
  apply (BinaryFloat.toRat_zero_iff _).mpr
  constructor
  · rw [(binary64_fields [0, 0, 0, 0, 0, 0, 0, 0] (by decide)).2.1] <;> decide
  · rw [(binary64_fields [0, 0, 0, 0, 0, 0, 0, 0] (by decide)).1] <;> decide

theorem negativeZero64_value : elementRat .binary64 negativeZero64 = some 0 := by
  change BinaryFloat.toRat (fmt := BinaryFloat.binary64)
    (wordOfBytes .binary64 [0, 0, 0, 0, 0, 0, 0, 128] _) = some 0
  apply (BinaryFloat.toRat_zero_iff _).mpr
  constructor
  · rw [(binary64_fields [0, 0, 0, 0, 0, 0, 0, 128] (by decide)).2.1] <;> decide
  · rw [(binary64_fields [0, 0, 0, 0, 0, 0, 0, 128] (by decide)).1] <;> decide

def infinity32 : Element .binary32 := wordOfBytes .binary32 [0, 0, 128, 127] (by decide)
def nan32a : Element .binary32 := wordOfBytes .binary32 [1, 0, 192, 127] (by decide)
def nan32b : Element .binary32 := wordOfBytes .binary32 [2, 0, 192, 127] (by decide)
def infinity64 : Element .binary64 :=
  wordOfBytes .binary64 [0, 0, 0, 0, 0, 0, 240, 127] (by decide)
def nan64a : Element .binary64 :=
  wordOfBytes .binary64 [1, 0, 0, 0, 0, 0, 248, 127] (by decide)
def nan64b : Element .binary64 :=
  wordOfBytes .binary64 [2, 0, 0, 0, 0, 0, 248, 127] (by decide)

theorem infinity32_nonfinite : elementRat .binary32 infinity32 = none :=
  (binary32_nonfinite_iff _ _).mpr (by decide)

theorem infinity64_nonfinite : elementRat .binary64 infinity64 = none :=
  (binary64_nonfinite_iff _ _).mpr (by decide)

theorem nan32_nonfinite :
    elementRat .binary32 nan32a = none ∧ elementRat .binary32 nan32b = none :=
  ⟨(binary32_nonfinite_iff _ _).mpr (by decide),
    (binary32_nonfinite_iff _ _).mpr (by decide)⟩

theorem nan64_nonfinite :
    elementRat .binary64 nan64a = none ∧ elementRat .binary64 nan64b = none :=
  ⟨(binary64_nonfinite_iff _ _).mpr (by decide),
    (binary64_nonfinite_iff _ _).mpr (by decide)⟩

theorem nan32_words_distinct : nan32a ≠ nan32b := by
  intro h
  have hv := congrArg BitVec.toNat h
  norm_num [nan32a, nan32b, littleEndian] at hv

theorem nan64_words_distinct : nan64a ≠ nan64b := by
  intro h
  have hv := congrArg BitVec.toNat h
  norm_num [nan64a, nan64b, littleEndian] at hv

theorem nan32_payload_bytes :
    encodeLittleEndian 4 nan32a.toNat = [1, 0, 192, 127] :=
  wordOfBytes_preserves_bytes .binary32 [1, 0, 192, 127] (by decide)

theorem nan64_payload_bytes :
    encodeLittleEndian 8 nan64b.toNat = [2, 0, 0, 0, 0, 0, 248, 127] :=
  wordOfBytes_preserves_bytes .binary64 [2, 0, 0, 0, 0, 0, 248, 127] (by decide)

/-- A finite noninteger is not rounded to an index. -/
def half32 : Element .binary32 :=
  BinaryFloat.ofFields BinaryFloat.binary32 .positive 126 0 (by decide) (by decide)

theorem half32_bytes :
    decodeElement .binary32 [0, 0, 0, 63] = some half32 := by
  decide +kernel

theorem half32_value : elementRat .binary32 half32 = some (1 / 2 : Rat) := by
  norm_num [elementRat, half32, BinaryFloat.ofFields, BinaryFloat.toRat,
    BinaryFloat.Fields.toRat, BinaryFloat.Fields.magnitude, BinaryFloat.exponentMax,
    BinaryFloat.signed, BinaryFloat.binary32, Float.Model.Format.exponentBias]

theorem half32_rejected :
    nativeIndex .binary32 10 [7] half32 = .error ⟨[7], .nonIntegral⟩ := by
  apply nativeIndex_numeric_rejection
  exact integerValue_nonintegral _ _ (1 / 2 : Rat) half32_value (by norm_num)

theorem nan32_rejected :
    nativeIndex .binary32 10 [4, 2] nan32a = .error ⟨[4, 2], .nonFinite⟩ := by
  apply nativeIndex_numeric_rejection
  exact integerValue_nonfinite _ _ nan32_nonfinite.1

theorem zero_native_rejected :
    nativeIndex .binary32 10 [2] negativeZero32 = .error ⟨[2], .nativeRange⟩ := by
  exact nativeIndex_range_rejection _ _ _ _ 0 negativeZero32_value (by decide)

theorem upper_native_bound_rejected :
    nativeIndex .int32 10 [6] (wordOfBytes .int32 [11, 0, 0, 0] (by decide)) =
      .error ⟨[6], .nativeRange⟩ := by
  apply nativeIndex_range_rejection (z := 11)
  · norm_num [elementRat, signedInteger, littleEndian, DType.bits, DType.width]
  · decide

def offsetTensor : Tensor :=
  ⟨⟨.int32, [1], [97], 2, 3⟩, [99, 0, 0, 0, 3, 0, 0, 0, 77, 0, 0, 0]⟩

theorem offset_valid : WellFormed offsetTensor := by decide
theorem offset_contiguous : Contiguous offsetTensor := by decide

theorem offset_original_storage :
    offsetTensor.storage = [99, 0, 0, 0, 3, 0, 0, 0, 77, 0, 0, 0] := rfl

theorem offset_selected_bytes :
    elementBytes offsetTensor (address offsetTensor.descriptor [0]) = [3, 0, 0, 0] := rfl

theorem offset_native_read :
    nativeRead offsetTensor 5 [0] = .ok ⟨2, by decide⟩ := by decide

theorem offset_not_prefix_read :
    nativeRead offsetTensor 100 [0] ≠ .ok ⟨98, by decide⟩ := by decide

theorem offset_validation_preserves :
    (validate offsetTensor).map CheckedTensor.raw = .ok offsetTensor := by
  rw [validate_complete offsetTensor offset_valid]
  rfl

theorem offset_indexed_logical_rejection :
    nativeRead offsetTensor 5 [1] = .error ⟨[1], .logicalBounds⟩ := by decide

theorem row_major_2_by_3 :
    logicalIndices [2, 3] = [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2]] := by
  decide

def singletonInterior : Tensor :=
  ⟨⟨.int32, [2, 1, 3], [3, 1000, 1], 1, 6⟩,
    [1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0,
      4, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0]⟩

theorem singleton_valid : WellFormed singletonInterior := by decide
theorem singleton_contiguous : Contiguous singletonInterior := by decide

def emptyView : Tensor := ⟨⟨.int64, [0, 2], [999, 7], 99, 0⟩, []⟩

theorem empty_valid : WellFormed emptyView := by
  apply wellFormed_empty_storage <;> decide

theorem empty_contiguous : Contiguous emptyView :=
  contiguous_of_numel_zero emptyView (by decide)

theorem empty_no_outcomes : scanNative emptyView 10 = [] := rfl

theorem empty_offset_past_storage :
    emptyView.descriptor.storageElements < emptyView.descriptor.storageOffset := by decide

def stridedView : Tensor :=
  ⟨⟨.int32, [2], [2], 1, 3⟩, [1, 0, 0, 0, 99, 0, 0, 0, 2, 0, 0, 0]⟩

theorem strided_valid : WellFormed stridedView := by decide
theorem strided_not_contiguous : ¬ Contiguous stridedView := by decide

theorem strided_general_access :
    readElement stridedView [1] =
      .ok (wordOfBytes .int32 [2, 0, 0, 0] (by decide)) := by decide

theorem strided_initial_rejection :
    initialRead stridedView [1] = .error ⟨[1], .unsupportedLayout⟩ :=
  initialRead_noncontiguous _ _ strided_not_contiguous

theorem strided_scan_retains_failures :
    scanNative stridedView 10 =
      [([0], .error ⟨[0], .unsupportedLayout⟩),
       ([1], .error ⟨[1], .unsupportedLayout⟩)] := by decide

def overlappingView : Tensor := ⟨⟨.int32, [2], [0], 1, 1⟩, [1, 0, 0, 0]⟩

theorem overlap_permitted_generically : WellFormed overlappingView := by decide
theorem overlap_noncontiguous : ¬ Contiguous overlappingView := by decide

def shortStorage : Tensor := ⟨⟨.int32, [1], [1], 1, 1⟩, [1, 0, 0]⟩
def outOfBounds : Tensor := ⟨⟨.int32, [1], [1], 2, 1⟩, [1, 0, 0, 0]⟩
def noRank : Tensor := ⟨⟨.int32, [], [], 1, 1⟩, [1, 0, 0, 0]⟩
def wrongStrides : Tensor := ⟨⟨.int32, [1], [], 1, 1⟩, [1, 0, 0, 0]⟩
def zeroOffset : Tensor := ⟨⟨.int32, [1], [1], 0, 1⟩, [1, 0, 0, 0]⟩

theorem bad_byte_length_rejected : validate shortStorage = .error .byteLength := rfl
theorem bad_bounds_rejected : validate outOfBounds = .error .addressedBounds := rfl
theorem empty_rank_rejected : validate noRank = .error .emptyRank := rfl
theorem stride_length_rejected : validate wrongStrides = .error .strideLength := rfl
theorem zero_offset_rejected : validate zeroOffset = .error .zeroOffset := rfl

theorem short_element_error :
    readElement shortStorage [0] = .error ⟨[0], .elementByteLength⟩ := by decide

theorem storage_bounds_error :
    readElement outOfBounds [0] = .error ⟨[0], .storageBounds⟩ := by decide

theorem missing_tensor_error :
    optionalNativeRead none 10 [1, 2] = .error ⟨[1, 2], .missingTensor⟩ := rfl

def wrongTargetRole : Tensor :=
  { offsetTensor with descriptor := { offsetTensor.descriptor with dtype := .binary32 } }

theorem wrong_role_generically_valid : WellFormed wrongTargetRole := by decide
theorem wrong_role_rejected : checkRole wrongTargetRole.descriptor (.targets 1) = false := by decide
theorem matching_target_role : checkRole offsetTensor.descriptor (.targets 1) = true := by decide

def nanScore : Tensor := ⟨⟨.binary32, [1, 1], [1, 1], 1, 1⟩, [1, 0, 192, 127]⟩

theorem nan_score_storage_valid : WellFormed nanScore := by decide
theorem nan_score_role_valid : checkRole nanScore.descriptor (.scores 1 1) = true := by decide
theorem nan_score_word_retained : readElement nanScore [0, 0] = .ok nan32a := by decide

theorem nan_score_numeric_rejection :
    nativeRead nanScore 10 [0, 0] = .error ⟨[0, 0], .nonFinite⟩ := by
  have hc : Contiguous nanScore := by decide
  have hn := nativeIndex_numeric_rejection .binary32 10 [0, 0] nan32a .nonFinite
    (integerValue_nonfinite _ _ nan32_nonfinite.1)
  unfold nativeRead
  rw [initialRead_contiguous _ _ hc, nan_score_word_retained]
  exact hn

end AdamW.EmpiricalTensor.Checks
