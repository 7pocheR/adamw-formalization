import ModernClassifierPreprocessing

/-!
Bounded scalar, coordinate and state checks of the designated preprocessing.
The finite checks use the actual binary formats and keyed generator. No
classifier training or numerical evaluation is executed by these statements.
-/

namespace ModernClassifierPreprocessingChecks

open ModernClassifierPreprocessing
open ModernClassifierEvaluation (Binary32)
open ModernClassifierRandomness (SeedCounter)
open ModernClassifierLabelledData (Dataset UniqueIds)
open AdamW.ImagePreprocessing

private def bits (value : Binary32) : Nat :=
  FloatLib.Floats.ExecFloat.Binary.toNatBits value

theorem converted_constants :
    [bits (constants.mean 0), bits (constants.mean 1), bits (constants.mean 2),
      bits (constants.std 0), bits (constants.std 1), bits (constants.std 2)] =
    [0x42fa999a, 0x42f60000, 0x42e3cccd, 0x427c0000, 0x42786666, 0x42856666] := by
  decide +kernel

/-- Different channel and spatial coordinates have different supplied values. -/
private def asymmetric : Image Binary32 32 32 := fun channel row column =>
  Context.ofRat ((64 * channel.val + 2 * row.val + column.val : Nat) : Rat)

theorem asymmetric_coordinates :
    bits (asymmetric 0 1 2) = 0x40800000 ∧
      bits (asymmetric 0 2 1) = 0x40a00000 ∧
      bits (asymmetric 1 1 2) = 0x42880000 := by
  decide +kernel

theorem asymmetric_normalization :
    bits (normalize arithmetic constants asymmetric 0 1 2) ≠
      bits (normalize arithmetic constants asymmetric 0 2 1) ∧
    bits (normalize arithmetic constants asymmetric 0 1 2) ≠
      bits (normalize arithmetic constants asymmetric 1 1 2) := by
  decide +kernel

theorem coordinate_roundtrip : toImage (toTensor asymmetric) = asymmetric :=
  toImage_toTensor asymmetric

/-- Counter 13 selects reflection, then x=8 and y=0. -/
theorem flip_and_crop_endpoints :
    AdamW.BinaryFloat.lt64 (generator.uniform ⟨0, 13⟩).1 half64 = true ∧
      (generator.offset 8 (generator.uniform ⟨0, 13⟩).2).1.val = 8 ∧
      (generator.offset 8 (generator.offset 8 (generator.uniform ⟨0, 13⟩).2).2).1.val = 0 := by
  decide +kernel

/-- Counter 14 selects no reflection, then x=0 and y=4. -/
theorem no_flip_and_zero_offset :
    AdamW.BinaryFloat.lt64 (generator.uniform ⟨0, 14⟩).1 half64 = false ∧
      (generator.offset 8 (generator.uniform ⟨0, 14⟩).2).1.val = 0 ∧
      (generator.offset 8 (generator.offset 8 (generator.uniform ⟨0, 14⟩).2).2).1.val = 4 := by
  decide +kernel

theorem reflected_crop_pixel :
    (trainingImage (toTensor asymmetric) ⟨0, 13⟩).image 2 4 0 =
      normalize arithmetic constants asymmetric 2 0 27 := by
  simp only [trainingImage, toImage_toTensor] <;> decide +kernel

theorem unreflected_crop_pixel :
    (trainingImage (toTensor asymmetric) ⟨0, 14⟩).image 1 7 9 =
      normalize arithmetic constants asymmetric 1 7 5 := by
  simp only [trainingImage, toImage_toTensor] <;> decide +kernel

theorem padded_border :
    bits ((trainingImage (toTensor asymmetric) ⟨0, 13⟩).image 2 0 0) = 0 := by
  simp only [trainingImage, toImage_toTensor] <;> decide +kernel

theorem normalization_before_padding :
    bits (pad (0 : Binary32) 4 (normalize arithmetic constants asymmetric) 0 0 0) = 0 ∧
      bits (normalize arithmetic constants (pad (0 : Binary32) 4 asymmetric) 0 0 0) ≠ 0 := by
  decide +kernel

theorem padding_normalization_differ :
    pad (0 : Binary32) 4 (normalize arithmetic constants asymmetric) ≠
      normalize arithmetic constants (pad (0 : Binary32) 4 asymmetric) := by
  intro same
  have corner := congrArg (fun image : Image Binary32 40 40 => bits (image 0 0 0)) same
  rw [normalization_before_padding.1] at corner
  exact normalization_before_padding.2 corner.symm

theorem successive_nonzero_calls :
    (trainingImage (toTensor asymmetric) ⟨0, 13⟩).state = ⟨0, 16⟩ ∧
      (trainingImage (toTensor asymmetric)
        (trainingImage (toTensor asymmetric) ⟨0, 13⟩).state).state = ⟨0, 19⟩ :=
  ⟨rfl, rfl⟩

theorem validation_no_consumption (state : SeedCounter) :
    (validationImage (toTensor asymmetric) state).state = state ∧
      (validationImage (toTensor asymmetric) state).requests = [] :=
  validationImage_state _ state

theorem validation_pixel :
    (validationImage (toTensor asymmetric) ⟨7, 19⟩).image 1 7 5 =
      normalize arithmetic constants asymmetric 1 7 5 := by
  change normalize arithmetic constants (toImage (toTensor asymmetric)) 1 7 5 = _
  rw [toImage_toTensor]

private def repeatedImages (image : TorchLean.Tensor Binary32 [3, 32, 32]) : Dataset where
  size := 3
  entry index := ⟨image, (![7, 3, 7] : Fin 3 → Fin 10) index,
    (!["first", "second", "third"] : Fin 3 → String) index⟩

theorem repeated_image_metadata (image : TorchLean.Tensor Binary32 [3, 32, 32])
    (state : SeedCounter) (index : Fin 3) :
    ((trainingDataset (repeatedImages image) state).1.entry index).label =
      ((![7, 3, 7] : Fin 3 → Fin 10) index) ∧
    ((trainingDataset (repeatedImages image) state).1.entry index).exampleId =
      ((!["first", "second", "third"] : Fin 3 → String) index) ∧
    ((validationDataset (repeatedImages image) state).1.entry index).label =
      ((![7, 3, 7] : Fin 3 → Fin 10) index) ∧
    ((validationDataset (repeatedImages image) state).1.entry index).exampleId =
      ((!["first", "second", "third"] : Fin 3 → String) index) :=
  ⟨trainingDataset_label _ _ _, trainingDataset_id _ _ _, rfl, rfl⟩

theorem repeated_image_unique (image : TorchLean.Tensor Binary32 [3, 32, 32])
    (state : SeedCounter) :
    UniqueIds (trainingDataset (repeatedImages image) state).1 ∧
      UniqueIds (validationDataset (repeatedImages image) state).1 := by
  have unique : UniqueIds (repeatedImages image) := by
    change Function.Injective (!["first", "second", "third"] : Fin 3 → String)
    decide +kernel
  exact ⟨trainingDataset_unique _ _ unique, validationDataset_unique _ _ unique⟩

/-- The second identical supplied image uses the first image's post-state,
not a reset to counter 13. The actual selected original columns are 27 and 31. -/
theorem successive_rows_use_next_state :
    bits (toImage ((trainingDataset (repeatedImages (toTensor asymmetric))
      ⟨0, 13⟩).1.entry (0 : Fin 3)).image 0 4 0) ≠
    bits (toImage ((trainingDataset (repeatedImages (toTensor asymmetric))
      ⟨0, 13⟩).1.entry (1 : Fin 3)).image 0 4 0) := by
  have first := congrArg (fun image : Image Binary32 32 32 => bits (image 0 4 0))
    (trainingDataset_image (repeatedImages (toTensor asymmetric)) ⟨0, 13⟩ (0 : Fin 3))
  have second := congrArg (fun image : Image Binary32 32 32 => bits (image 0 4 0))
    (trainingDataset_image (repeatedImages (toTensor asymmetric)) ⟨0, 13⟩ (1 : Fin 3))
  have different :
      bits ((trainingImage (toTensor asymmetric) ⟨0, 13⟩).image 0 4 0) ≠
      bits ((trainingImage (toTensor asymmetric) ⟨0, 16⟩).image 0 4 0) := by
    simp only [trainingImage, toImage_toTensor]
    decide +kernel
  intro same
  exact different (first.symm.trans (same.trans second))

theorem traversal_final_counter (image : TorchLean.Tensor Binary32 [3, 32, 32]) :
    (trainingDataset (repeatedImages image) ⟨7, 13⟩).2 = ⟨7, 22⟩ :=
  trainingDataset_state _ _

theorem exceptional_input_not_filtered :
    bits ((validationImage (toTensor (fun _ _ _ =>
      (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0x7f800000 : Binary32)))
        ⟨0, 13⟩).image 0 0 0) = 0x7f800000 := by
  simp only [validationImage, toImage_toTensor] <;> decide +kernel

end ModernClassifierPreprocessingChecks
