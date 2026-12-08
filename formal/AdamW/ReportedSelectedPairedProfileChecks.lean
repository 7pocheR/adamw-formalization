import AdamW.ReportedSelectedPairedProfile

/-! Exact admission certificates and full-support realizations. The constructed
realization establishes compatibility with reading intervals, not historical
execution or historically equal training loss. -/

namespace AdamW.ReportedSelectedPairedProfileChecks

open AdamW.ReportedSelectedPairedData AdamW.ReportedSelectedPairedProfile

noncomputable section

def nominalPoint (p : Mark) (e : ℚ) (hr : 0 ≤ p.radius)
    (he : p.errorLower ≤ e ∧ e ≤ p.errorUpper) : Point p where
  x := p.x
  y := p.y
  error := e
  x_bounds := ⟨Rat.cast_le.mpr (by dsimp [Mark.xLower]; linarith),
    Rat.cast_le.mpr (by dsimp [Mark.xUpper]; linarith)⟩
  y_bounds := ⟨Rat.cast_le.mpr (by dsimp [Mark.yLower]; linarith),
    Rat.cast_le.mpr (by dsimp [Mark.yUpper]; linarith)⟩
  error_bounds := ⟨Rat.cast_le.mpr he.1, Rat.cast_le.mpr he.2⟩

def imageNetNominalError (p : Mark) : ℚ := 30 - 15 * (p.y - 43 / 2) / 1174
def cifarNominalError (p : Mark) : ℚ := 5 - 2 * (p.y - 59 / 2) / 1175

def imageNetNominalOrdinate (y : ℝ) : ℝ := 30 - 15 * (y - 43 / 2) / 1174
def cifarNominalOrdinate (y : ℝ) : ℝ := 5 - 2 * (y - 59 / 2) / 1175

theorem imageNetNominalError_cast (p : Mark) :
    (imageNetNominalError p : ℝ) = imageNetNominalOrdinate p.y := by
  dsimp [imageNetNominalError, imageNetNominalOrdinate]
  push_cast <;> ring

theorem cifarNominalError_cast (p : Mark) :
    (cifarNominalError p : ℝ) = cifarNominalOrdinate p.y := by
  dsimp [cifarNominalError, cifarNominalOrdinate]
  push_cast <;> ring

theorem imageNet_adam_nominal_admitted :
    ∀ i : Fin 55, 0 ≤ (imageNetAdam i).radius ∧
      (imageNetAdam i).errorLower ≤ imageNetNominalError (imageNetAdam i) ∧
      imageNetNominalError (imageNetAdam i) ≤ (imageNetAdam i).errorUpper := by
  decide +kernel

theorem imageNet_adamw_nominal_admitted :
    ∀ i : Fin 40, 0 ≤ (imageNetAdamW i).radius ∧
      (imageNetAdamW i).errorLower ≤ imageNetNominalError (imageNetAdamW i) ∧
      imageNetNominalError (imageNetAdamW i) ≤ (imageNetAdamW i).errorUpper := by
  decide +kernel

theorem cifar_adam_nominal_admitted :
    ∀ i : Fin 61, 0 ≤ (cifarAdam i).radius ∧
      (cifarAdam i).errorLower ≤ cifarNominalError (cifarAdam i) ∧
      cifarNominalError (cifarAdam i) ≤ (cifarAdam i).errorUpper := by
  decide +kernel

theorem cifar_adamw_nominal_admitted :
    ∀ i : Fin 68, 0 ≤ (cifarAdamW i).radius ∧
      (cifarAdamW i).errorLower ≤ cifarNominalError (cifarAdamW i) ∧
      cifarNominalError (cifarAdamW i) ≤ (cifarAdamW i).errorUpper := by
  decide +kernel

def nominalImageNet : Realization imageNetAdam imageNetAdamW where
  b i := nominalPoint (imageNetAdam i) (imageNetNominalError (imageNetAdam i))
    (imageNet_adam_nominal_admitted i).1 (imageNet_adam_nominal_admitted i).2
  c i := nominalPoint (imageNetAdamW i) (imageNetNominalError (imageNetAdamW i))
    (imageNet_adamw_nominal_admitted i).1 (imageNet_adamw_nominal_admitted i).2
  ordinate := imageNetNominalOrdinate
  decreasing := by
    intro x y h
    dsimp [imageNetNominalOrdinate]
    linarith
  baseline_error i := imageNetNominalError_cast (imageNetAdam i)
  candidate_error i := imageNetNominalError_cast (imageNetAdamW i)

def nominalCifar : Realization cifarAdam cifarAdamW where
  b i := nominalPoint (cifarAdam i) (cifarNominalError (cifarAdam i))
    (cifar_adam_nominal_admitted i).1 (cifar_adam_nominal_admitted i).2
  c i := nominalPoint (cifarAdamW i) (cifarNominalError (cifarAdamW i))
    (cifar_adamw_nominal_admitted i).1 (cifar_adamw_nominal_admitted i).2
  ordinate := cifarNominalOrdinate
  decreasing := by
    intro x y h
    dsimp [cifarNominalOrdinate]
    linarith
  baseline_error i := cifarNominalError_cast (cifarAdam i)
  candidate_error i := cifarNominalError_cast (cifarAdamW i)

theorem imageNet_nominal_ticks : imageNetOrdinateTicks nominalImageNet.ordinate := by
  refine ⟨⟨43 / 2, ?_, ?_, ?_⟩,
    ⟨43 / 2 + 1174 / 3, ?_, ?_, ?_⟩,
    ⟨43 / 2 + 2 * 1174 / 3, ?_, ?_, ?_⟩,
    ⟨2391 / 2, ?_, ?_, ?_⟩⟩ <;>
    norm_num [nominalImageNet, imageNetNominalOrdinate]

theorem cifar_nominal_ticks : cifarOrdinateTicks nominalCifar.ordinate := by
  refine ⟨⟨59 / 2, ?_, ?_, ?_⟩,
    ⟨59 / 2 + 1175 / 4, ?_, ?_, ?_⟩,
    ⟨617, ?_, ?_, ?_⟩,
    ⟨59 / 2 + 3 * 1175 / 4, ?_, ?_, ?_⟩,
    ⟨2409 / 2, ?_, ?_, ?_⟩⟩ <;>
    norm_num [nominalCifar, cifarNominalOrdinate]

theorem imageNet_nominal_affine : affineOrdinate nominalImageNet.ordinate := by
  refine ⟨30 + 15 * (43 / 2) / 1174, 15 / 1174, by norm_num, ?_⟩
  intro y
  dsimp [nominalImageNet, imageNetNominalOrdinate]
  ring

theorem cifar_nominal_affine : affineOrdinate nominalCifar.ordinate := by
  refine ⟨5 + 2 * (59 / 2) / 1175, 2 / 1175, by norm_num, ?_⟩
  intro y
  dsimp [nominalCifar, cifarNominalOrdinate]
  ring

def nominalCifarCalibration : CifarCalibration where
  slope := 3 / 1091
  origin := 1089 / 2
  positive := by norm_num
  origin_bounds := by norm_num
  tick1 := ⟨1089 / 2 + 1091 / 3, by norm_num, by norm_num, by norm_num⟩
  tick2 := ⟨1089 / 2 + 2 * 1091 / 3, by norm_num, by norm_num, by norm_num⟩
  tick3 := ⟨1089 / 2 + 1091, by norm_num, by norm_num, by norm_num⟩

/-- The full 55-by-40 annotated support has an admitted realization failing
universal strict improvement at every nonnegative tolerance, for any allowed
positive logarithmic slope. No historical equality is inferred. -/
theorem imageNet_full_array_nonentailment (a : ImageNetCalibration) (t : ℝ)
    (ht : 0 ≤ t) :
    ∃ q : Realization imageNetAdam imageNetAdamW,
      imageNetOrdinateTicks q.ordinate ∧ affineOrdinate q.ordinate ∧
        ¬ AllImprove q a.loss t := by
  refine ⟨nominalImageNet, imageNet_nominal_ticks, imageNet_nominal_affine, ?_⟩
  have same : (nominalImageNet.c 36).x = (nominalImageNet.b 53).x := by
    have hx : (imageNetAdamW 36).x = (imageNetAdam 53).x := by
      decide +kernel
    change ((imageNetAdamW 36).x : ℝ) = ((imageNetAdam 53).x : ℝ)
    exact congrArg (fun x : ℚ => (x : ℝ)) hx
  have close : distance nominalImageNet a.loss (53, 36) ≤ t := by
    dsimp [distance]
    rw [same, sub_self, abs_zero]
    exact ht
  have margin := (imageNet_adverse_witness nominalImageNet a).1
  exact adverse_pair_excludes nominalImageNet a.loss t (53, 36) close (by linarith)

/-- A negative tolerance has no matched pair, even when both supports exist. -/
theorem negative_tolerance_no_match {n k : ℕ} {b : Fin n → Mark} {c : Fin k → Mark}
    (q : Realization b c) (loss : ℝ → ℝ) (t : ℝ) (ht : t < 0) :
    ¬ AllImprove q loss t := by
  rintro ⟨⟨p, hp⟩, _⟩
  have h := (mem_atMost _ _ _ _).mp hp
  have pos : 0 ≤ distance q loss p := abs_nonneg _
  linarith [h.2]

theorem empty_minimum : minimumValue (∅ : Finset (Fin 0)) (fun _ => (0 : ℝ)) = none := by
  exact (minimumValue_eq_none_iff _ _).mpr rfl

theorem empty_bad_set (s : Finset (Fin 2)) (f : Fin 2 → ℝ) (t : ℝ) :
    ((atMost s f t).Nonempty ∧ ∀ i ∈ atMost s f t, True) ↔
      ∃ d, minimumValue s f = some d ∧ d ≤ t := by
  simpa [minimumValue] using atMost_all_iff s f (fun _ => True) t

theorem corrected_imageNet_index :
    (imageNetAdam 33).x = 1078 ∧ (imageNetAdam 33).y = 596 ∧
      (imageNetAdam 33).radius = 4 := by
  decide +kernel

theorem full_cross_product_sizes :
    Fintype.card (Fin 61 × Fin 68) = 4148 ∧
      Fintype.card (Fin 55 × Fin 40) = 2200 := by
  norm_num

/-- Overlapping conservative error intervals need not correspond to a
non-improving pair under the common decreasing ordinate. -/
theorem cifar_independent_error_intervals_are_insufficient :
    (cifarAdam 10).errorLower ≤ (cifarAdamW 39).errorUpper ∧
      (cifarAdam 10).yUpper < (cifarAdamW 39).yLower := by
  decide +kernel

theorem cifar_adverse_y_boxes_touch :
    (cifarAdamW 40).yUpper = (cifarAdam 7).yLower := by
  decide +kernel

/-- The uncertainty family is inhabited with all 129 annotated marks and all
ordinate ticks, and the derived interval is genuinely nonempty. -/
theorem cifar_full_array_interval_witness :
    affineOrdinate nominalCifar.ordinate ∧ cifarOrdinateTicks nominalCifar.ordinate ∧
      ∃ t : ℝ, cifarU ≤ t ∧ t < cifarLowerBound ∧
        AllImprove nominalCifar nominalCifarCalibration.loss t :=
  ⟨cifar_nominal_affine, cifar_nominal_ticks,
    cifar_uniform_interval_nonempty nominalCifar nominalCifarCalibration⟩

end

end AdamW.ReportedSelectedPairedProfileChecks

