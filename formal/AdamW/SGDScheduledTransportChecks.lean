import AdamW.SGDScheduledTransport
import AdamW.SGDMomentumLimitChecks

/-!
Concrete instances for `AdamW.SGDScheduledTransport`. One coordinate, initial parameter one and,
unless stated otherwise, the zero supplied field and multiplier one. The two-point grid
`twoPoint = {1/2, 1}` is the real image of the rational grid `c1Grid` of
`AdamW.SGDMomentumLimitChecks`, and `squareAtTwo` is the criterion used there. Where supplied
vectors are said to be gradients of batch losses, this is proved with `HasGradientAt`. These
are exact synthetic instances, not empirical results or execution records.
-/

noncomputable section

namespace AdamW.SGDScheduledTransport.Checks

open AdamW.SGDArgminTransport AdamW.SGDMomentumLimit

/-- Initial parameter with its single coordinate equal to one. -/
def initialOne : Vec 1 := fun _ => 1

/-! ## The two-point grid and its criterion -/

/-- The decay coefficients `1/2` and `1`. -/
def twoPoint : Set ℝ := {1 / 2, 1}

theorem mem_twoPoint {x : ℝ} : x ∈ twoPoint ↔ x = 1 / 2 ∨ x = 1 :=
  Iff.rfl

/-- `twoPoint` is the real image of the rational grid `c1Grid`. -/
theorem twoPoint_eq_c1Grid :
    twoPoint = (fun c : ℚ => (c : ℝ)) '' ↑SGDMomentumLimit.Checks.c1Grid := by
  rw [SGDMomentumLimit.Checks.c1Grid, Finset.coe_insert, Finset.coe_singleton,
    Set.image_insert_eq, Set.image_singleton, twoPoint]
  norm_num

/-- With learning rate one every declared domain is its own matched domain. -/
theorem div_one_image (D : Set ℝ) : (fun lam : ℝ => lam / 1) '' D = D := by
  simp only [div_one, Set.image_id']

/-- The squared parameter after two updates. -/
def squareAtTwo (run : ℕ → Vec 1) : ℝ := run 2 0 ^ 2

/-- The criterion `c1L2Criterion` of `AdamW.SGDMomentumLimitChecks` is `squareAtTwo` of the
L2 parameter trajectory with the corresponding real coefficient. -/
theorem c1L2Criterion_eq (c : ℚ) :
    SGDMomentumLimit.Checks.c1L2Criterion c =
      squareAtTwo (paperL2Params 1 (1 / 2) (fun _ => 1) zeroField initialOne c) :=
  rfl

/-- The same for the decoupled criterion `c1DecayCriterion`. -/
theorem c1DecayCriterion_eq (c : ℚ) :
    SGDMomentumLimit.Checks.c1DecayCriterion c =
      squareAtTwo (paperDecayParams 1 (1 / 2) (fun _ => 1) zeroField initialOne c) :=
  rfl

/-- With learning rate and multiplier one, the L2 parameter after two updates is
`(1 - c)^2 - β c`, for every momentum factor `β`. -/
theorem squareAtTwo_l2 (β c : ℝ) :
    squareAtTwo (paperL2Params 1 β (fun _ => 1) zeroField initialOne c) =
      ((1 - c) ^ 2 - β * c) ^ 2 := by
  show (paperSGDRun 1 β c (fun _ => 1) false zeroField initialOne 2).param 0 ^ 2 = _
  rw [l2_zeroField_two]
  simp only [initialOne]
  ring

/-- The decoupled parameter after two updates is `(1 - c)^2`, for every momentum factor. -/
theorem squareAtTwo_decay (β c : ℝ) :
    squareAtTwo (paperDecayParams 1 β (fun _ => 1) zeroField initialOne c) =
      ((1 - c) ^ 2) ^ 2 := by
  show (paperSGDRun 1 β c (fun _ => 1) true zeroField initialOne 2).param 0 ^ 2 = _
  rw [wd_zeroField_two]
  simp only [initialOne]
  ring

/-- For every momentum factor the unique optimal decay coefficient on `twoPoint` is `1`. -/
theorem decay_twoPoint (β : ℝ) :
    paperDecayMinimizers squareAtTwo 1 β (fun _ => 1) zeroField initialOne twoPoint = {1} := by
  ext lam
  rw [mem_paperDecayMinimizers_iff, Set.mem_singleton_iff, mem_twoPoint]
  constructor
  · rintro ⟨hlam, hmin⟩
    have h := hmin 1 (mem_twoPoint.mpr (Or.inr rfl))
    rw [squareAtTwo_decay, squareAtTwo_decay] at h
    rcases hlam with rfl | rfl
    · norm_num at h
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, fun j hj => ?_⟩
    rw [squareAtTwo_decay, squareAtTwo_decay]
    rcases mem_twoPoint.mp hj with rfl | rfl <;> norm_num

/-! ## Momentum zero preserves the optimum; momentum factor `1/2` does not -/

/-- **Momentum zero on the same grid.** At momentum zero the optimal L2 coefficient over
`twoPoint`, which is the matched domain for learning rate one, is the transported decay
optimum `1`. The equation is obtained from `paperL2Minimizers_image_div`, not computed
separately. -/
theorem momentum_free_control :
    paperL2Minimizers squareAtTwo 1 0 (fun _ => 1) zeroField initialOne twoPoint = {1} := by
  have h := paperL2Minimizers_image_div squareAtTwo 1 one_ne_zero (fun _ => 1) zeroField
    initialOne twoPoint
  rw [div_one_image, decay_twoPoint 0, Set.image_singleton, div_one] at h
  exact h

/-- With momentum factor `1/2` the unique optimal L2 coefficient on `twoPoint` is `1/2`. -/
theorem l2_twoPoint_momentum :
    paperL2Minimizers squareAtTwo 1 (1 / 2) (fun _ => 1) zeroField initialOne twoPoint =
      {1 / 2} := by
  ext μ
  rw [mem_paperL2Minimizers_iff, Set.mem_singleton_iff, mem_twoPoint]
  constructor
  · rintro ⟨hμ, hmin⟩
    have h := hmin (1 / 2) (mem_twoPoint.mpr (Or.inl rfl))
    rw [squareAtTwo_l2, squareAtTwo_l2] at h
    rcases hμ with rfl | rfl
    · rfl
    · norm_num at h
  · rintro rfl
    refine ⟨Or.inl rfl, fun ν hν => ?_⟩
    rw [squareAtTwo_l2, squareAtTwo_l2]
    rcases mem_twoPoint.mp hν with rfl | rfl <;> norm_num

/-- **With momentum the transport equation fails** on the same grid and criterion: with
momentum factor `1/2` the optimal L2 coefficients over the matched domain are `{1/2}`, not the
image `{1}` of the optimal decay coefficients. -/
theorem momentum_transport_fails :
    paperL2Minimizers squareAtTwo 1 (1 / 2) (fun _ => 1) zeroField initialOne
        ((fun lam => lam / 1) '' twoPoint) ≠
      (fun lam => lam / 1) ''
        paperDecayMinimizers squareAtTwo 1 (1 / 2) (fun _ => 1) zeroField initialOne twoPoint := by
  rw [div_one_image, l2_twoPoint_momentum, decay_twoPoint, Set.image_singleton, div_one]
  intro h
  rw [Set.singleton_eq_singleton_iff] at h
  norm_num at h

/-! ## A momentum-adjusted coefficient map in this instance -/

/-- The coefficients `1/4` and `1/2`. -/
def quarterHalf : Set ℝ := {1 / 4, 1 / 2}

theorem mem_quarterHalf {x : ℝ} : x ∈ quarterHalf ↔ x = 1 / 4 ∨ x = 1 / 2 :=
  Iff.rfl

theorem halfImage_twoPoint : (fun lam : ℝ => lam / 2) '' twoPoint = quarterHalf := by
  rw [twoPoint, Set.image_insert_eq, Set.image_singleton, quarterHalf]
  norm_num

/-- With momentum factor `1/2` the unique optimal L2 coefficient on `quarterHalf` is `1/2`. -/
theorem l2_quarterHalf_momentum :
    paperL2Minimizers squareAtTwo 1 (1 / 2) (fun _ => 1) zeroField initialOne quarterHalf =
      {1 / 2} := by
  ext μ
  rw [mem_paperL2Minimizers_iff, Set.mem_singleton_iff, mem_quarterHalf]
  constructor
  · rintro ⟨hμ, hmin⟩
    have h := hmin (1 / 2) (mem_quarterHalf.mpr (Or.inr rfl))
    rw [squareAtTwo_l2, squareAtTwo_l2] at h
    rcases hμ with rfl | rfl
    · norm_num at h
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, fun ν hν => ?_⟩
    rw [squareAtTwo_l2, squareAtTwo_l2]
    rcases mem_quarterHalf.mp hν with rfl | rfl <;> norm_num

/-- **One instance of another coefficient map.** With momentum factor `1/2` and learning rate
one, the map `lam ↦ (1 - 1/2) * lam / 1 = lam / 2` maps the optimal decay coefficients over
`twoPoint` onto the optimal L2 coefficients over its image `quarterHalf`. Hence
`momentum_transport_fails` concerns the map `lam ↦ lam / α`; it does not exclude every
coefficient map. This is one instance, not a general statement about such maps. -/
theorem adjusted_map_instance :
    paperL2Minimizers squareAtTwo 1 (1 / 2) (fun _ => 1) zeroField initialOne
        ((fun lam => lam / 2) '' twoPoint) =
      (fun lam => lam / 2) ''
        paperDecayMinimizers squareAtTwo 1 (1 / 2) (fun _ => 1) zeroField initialOne twoPoint := by
  rw [halfImage_twoPoint, l2_quarterHalf_momentum, decay_twoPoint, Set.image_singleton]

/-! ## TeX line 249 with a schedule, at momentum zero -/

/-- With the zero field the decoupled parameter after two updates depends on the multiplier,
but not on the learning rate or the momentum factor. -/
theorem squareAtTwo_decay_schedule (α β : ℝ) (η : ℕ → ℝ) (c : ℝ) :
    squareAtTwo (paperDecayParams α β η zeroField initialOne c) =
      ((1 - η 1 * c) * (1 - η 0 * c)) ^ 2 := by
  show (paperSGDRun α β c η true zeroField initialOne 2).param 0 ^ 2 = _
  rw [wd_zeroField_two]
  simp only [initialOne]
  ring

/-- With the multiplier `1/(k+1)` at update `k + 1` and the zero field, the unique optimal
decay coefficient on `twoPoint` is `1` for every learning rate and momentum factor. -/
theorem scheduled_decay_twoPoint (α β : ℝ) :
    paperDecayMinimizers squareAtTwo α β (fun k => 1 / ((k : ℝ) + 1)) zeroField initialOne
      twoPoint = {1} := by
  ext lam
  rw [mem_paperDecayMinimizers_iff, Set.mem_singleton_iff, mem_twoPoint]
  constructor
  · rintro ⟨hlam, hmin⟩
    have h := hmin 1 (mem_twoPoint.mpr (Or.inr rfl))
    rw [squareAtTwo_decay_schedule, squareAtTwo_decay_schedule] at h
    rcases hlam with rfl | rfl
    · norm_num at h
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, fun j hj => ?_⟩
    rw [squareAtTwo_decay_schedule, squareAtTwo_decay_schedule]
    rcases mem_twoPoint.mp hj with rfl | rfl <;> norm_num

/-- **TeX line 249 when its premise holds, with a schedule.** With the multiplier `1/(k+1)` and
the zero field the optimal decay coefficient over `twoPoint` is `1` at the learning rates `1`
and `2`, so both hypotheses of `unique_paperL2_optimum_of_rate_independent` hold. At momentum
zero it gives the optimal L2 coefficients `1 / 1` and `1 / 2` over the respective matched
domains, and they differ. -/
theorem scheduled_coupled_l2_optimum :
    paperL2Minimizers squareAtTwo 1 0 (fun k => 1 / ((k : ℝ) + 1)) zeroField initialOne
        ((fun lam => lam / 1) '' twoPoint) = {1 / 1} ∧
      paperL2Minimizers squareAtTwo 2 0 (fun k => 1 / ((k : ℝ) + 1)) zeroField initialOne
        ((fun lam => lam / 2) '' twoPoint) = {1 / 2} ∧
      (1 : ℝ) / 1 ≠ 1 / 2 := by
  have h := unique_paperL2_optimum_of_rate_independent squareAtTwo
    (fun k => 1 / ((k : ℝ) + 1)) zeroField initialOne twoPoint {1, 2} 1
    (fun α hα => by
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hα
      rcases hα with rfl | rfl <;> norm_num)
    (fun α _ => scheduled_decay_twoPoint α 0)
  exact ⟨h.1 1 (by simp), h.1 2 (by simp),
    h.2 one_ne_zero 1 (by simp) 2 (by simp) (by norm_num)⟩

/-! ## Ties, nonattainment and empty domains -/

/-- Squared distance of the parameter after one update from `1/2`. -/
def halfAtOne (run : ℕ → Vec 1) : ℝ := (run 1 0 - 1 / 2) ^ 2

theorem halfAtOne_decay (α β : ℝ) (η : ℕ → ℝ) (lam : ℝ) :
    halfAtOne (paperDecayParams α β η zeroField initialOne lam) = (1 / 2 - η 0 * lam) ^ 2 := by
  show ((paperSGDRun α β lam η true zeroField initialOne 1).param 0 - 1 / 2) ^ 2 = _
  rw [wd_zeroField_one]
  simp only [initialOne]
  ring

/-- Both declared decay coefficients `1/4` and `3/4` are optimal for `halfAtOne`. -/
theorem halfAtOne_decay_tie :
    paperDecayMinimizers halfAtOne 2 0 (fun _ => 1) zeroField initialOne {1 / 4, 3 / 4} =
      {1 / 4, 3 / 4} := by
  ext lam
  rw [mem_paperDecayMinimizers_iff]
  constructor
  · exact fun h => h.1
  · intro hlam
    refine ⟨hlam, fun j hj => ?_⟩
    rw [halfAtOne_decay, halfAtOne_decay]
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hlam
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hlam with rfl | rfl <;> rcases hj with rfl | rfl <;> norm_num

/-- **Ties are transported.** With learning rate `2` the two tied decay coefficients give the
two tied L2 coefficients `1/8` and `3/8` over the matched domain. -/
theorem tie_transport :
    paperL2Minimizers halfAtOne 2 0 (fun _ => 1) zeroField initialOne
        ((fun lam => lam / 2) '' {1 / 4, 3 / 4}) = {1 / 8, 3 / 8} ∧
      (paperL2Minimizers halfAtOne 2 0 (fun _ => 1) zeroField initialOne
        ((fun lam => lam / 2) '' {1 / 4, 3 / 4})).encard = 2 := by
  constructor
  · rw [paperL2Minimizers_image_div halfAtOne 2 two_ne_zero (fun _ => 1) zeroField initialOne,
      halfAtOne_decay_tie, Set.image_pair]
    norm_num
  · rw [paperL2Minimizers_encard halfAtOne 2 two_ne_zero (fun _ => 1) zeroField initialOne,
      halfAtOne_decay_tie, Set.encard_pair (x := (1 / 4 : ℝ)) (y := 3 / 4) (by norm_num)]

/-- Squared distance of the parameter after one update from one. -/
def distanceAtOne (run : ℕ → Vec 1) : ℝ := (run 1 0 - 1) ^ 2

theorem distanceAtOne_decay (α β : ℝ) (η : ℕ → ℝ) (lam : ℝ) :
    distanceAtOne (paperDecayParams α β η zeroField initialOne lam) = (η 0 * lam) ^ 2 := by
  show ((paperSGDRun α β lam η true zeroField initialOne 1).param 0 - 1) ^ 2 = _
  rw [wd_zeroField_one]
  simp only [initialOne]
  ring

/-- **Nonattainment.** At momentum zero with learning rate `2` and multiplier one, no positive
decay coefficient minimizes `distanceAtOne`, whose infimum `0` over them is not attained, and
correspondingly no L2 coefficient in the matched domain does. -/
theorem positive_nonattainment :
    paperDecayMinimizers distanceAtOne 2 0 (fun _ => 1) zeroField initialOne (Set.Ioi 0) = ∅ ∧
      paperL2Minimizers distanceAtOne 2 0 (fun _ => 1) zeroField initialOne
        ((fun lam => lam / 2) '' Set.Ioi 0) = ∅ := by
  have hD : paperDecayMinimizers distanceAtOne 2 0 (fun _ => 1) zeroField initialOne
      (Set.Ioi 0) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro lam hlam
    obtain ⟨hpos, hmin⟩ := mem_paperDecayMinimizers_iff.mp hlam
    have hpos' : 0 < lam := Set.mem_Ioi.mp hpos
    have h := hmin (lam / 2) (Set.mem_Ioi.mpr (half_pos hpos'))
    rw [distanceAtOne_decay, distanceAtOne_decay] at h
    nlinarith [mul_pos hpos' hpos']
  exact ⟨hD, (paperL2Minimizers_eq_empty_iff distanceAtOne 2 two_ne_zero (fun _ => 1) zeroField
    initialOne (Set.Ioi 0)).mpr hD⟩

/-- Empty declared domains have no optimal coefficient, for every momentum factor. -/
theorem empty_domain (criterion : (ℕ → Vec 1) → ℝ) (β : ℝ) :
    paperDecayMinimizers criterion 1 β (fun _ => 1) zeroField initialOne ∅ = ∅ ∧
      paperL2Minimizers criterion 1 β (fun _ => 1) zeroField initialOne ∅ = ∅ :=
  ⟨paperDecayMinimizers_empty criterion 1 β _ zeroField initialOne,
    paperL2Minimizers_empty criterion 1 β _ zeroField initialOne⟩

/-! ## Learning rate zero: the hypothesis `α ≠ 0` is needed -/

/-- At learning rate zero, momentum zero and multiplier one, no positive decay coefficient
minimizes `distanceAtOne`. -/
theorem zero_rate_decay_empty :
    paperDecayMinimizers distanceAtOne 0 0 (fun _ => 1) zeroField initialOne (Set.Ioi 0) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro lam hlam
  obtain ⟨hpos, hmin⟩ := mem_paperDecayMinimizers_iff.mp hlam
  have hpos' : 0 < lam := Set.mem_Ioi.mp hpos
  have h := hmin (lam / 2) (Set.mem_Ioi.mpr (half_pos hpos'))
  rw [distanceAtOne_decay, distanceAtOne_decay] at h
  nlinarith [mul_pos hpos' hpos']

/-- At learning rate zero the image `(fun lam => lam / 0) '' Set.Ioi 0` is `{0}`, because
division by zero is zero for real numbers in Lean, so `0` is an optimal L2 coefficient over it. -/
theorem zero_rate_l2_mem :
    (0 : ℝ) ∈ paperL2Minimizers distanceAtOne 0 0 (fun _ => 1) zeroField initialOne
      ((fun lam => lam / 0) '' Set.Ioi 0) := by
  refine mem_paperL2Minimizers_iff.mpr ⟨⟨1, Set.mem_Ioi.mpr one_pos, by simp⟩, ?_⟩
  rintro ν ⟨lam, -, rfl⟩
  simp

/-- **The transport equation fails at learning rate zero.** With `α = 0`, momentum zero,
multiplier one, the zero field and the criterion `distanceAtOne`, the equation of
`paperL2Minimizers_image_div` is false on the positive decay coefficients: the left side
contains `0` and the right side is empty. -/
theorem zero_rate_transport_fails :
    paperL2Minimizers distanceAtOne 0 0 (fun _ => 1) zeroField initialOne
        ((fun lam => lam / 0) '' Set.Ioi 0) ≠
      (fun lam => lam / 0) ''
        paperDecayMinimizers distanceAtOne 0 0 (fun _ => 1) zeroField initialOne (Set.Ioi 0) := by
  rw [zero_rate_decay_empty, Set.image_empty]
  intro h
  have hz := zero_rate_l2_mem
  rw [h] at hz
  simp at hz

/-- Hence the hypothesis `α ≠ 0` cannot be omitted from `paperL2Minimizers_image_div`: the
transport equation does not hold for every learning rate and every declared domain. -/
theorem transport_needs_nonzero_rate :
    ¬ ∀ (α : ℝ) (D : Set ℝ),
      paperL2Minimizers distanceAtOne α 0 (fun _ => 1) zeroField initialOne
          ((fun lam => lam / α) '' D) =
        (fun lam => lam / α) ''
          paperDecayMinimizers distanceAtOne α 0 (fun _ => 1) zeroField initialOne D :=
  fun h => zero_rate_transport_fails (h 0 (Set.Ioi 0))

/-! ## A declared finite grid with an exact rational criterion -/

/-- The rational criterion `0` when the parameter after one update is below `1/2`, else `1`. -/
def belowHalfAtOne (run : ℕ → Vec 1) : ℚ := if run 1 0 < 1 / 2 then 0 else 1

theorem belowHalfAtOne_decay (lam : ℝ) :
    belowHalfAtOne (paperDecayParams 2 0 (fun _ => 1) zeroField initialOne lam) =
      if 1 - lam < 1 / 2 then 0 else 1 := by
  show (if (paperSGDRun 2 0 lam (fun _ => 1) true zeroField initialOne 1).param 0 < 1 / 2
    then (0 : ℚ) else 1) = _
  rw [wd_zeroField_one]
  simp only [initialOne, one_mul, mul_one]

/-- The declared finite decay grid `{1/4, 3/4}`. -/
def decayPair : Finset ℝ := {1 / 4, 3 / 4}

/-- On `decayPair` the unique optimal decay coefficient for `belowHalfAtOne` is `3/4`, with
the existing `ExperimentComparisons.minimizers`. -/
theorem belowHalfAtOne_decay_minimizers :
    ExperimentComparisons.minimizers decayPair
        (fun lam => belowHalfAtOne (paperDecayParams 2 0 (fun _ => 1) zeroField initialOne lam)) =
      {3 / 4} := by
  ext lam
  rw [ExperimentComparisons.mem_minimizers_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hlam, hmin⟩
    have h := hmin (3 / 4) (by simp [decayPair])
    simp only [decayPair, Finset.mem_insert, Finset.mem_singleton] at hlam
    rcases hlam with rfl | rfl
    · simp only [belowHalfAtOne_decay] at h
      norm_num at h
    · rfl
  · rintro rfl
    refine ⟨by simp [decayPair], fun j hj => ?_⟩
    simp only [decayPair, Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [belowHalfAtOne_decay]
    rcases hj with rfl | rfl <;> norm_num

/-- **Finite grid, rational criterion.** At momentum zero, learning rate `2` and multiplier
one, the optimal L2 coefficients over the matched grid `decayPair.image (· / 2)` are `{3/8}`, the
image of the optimal decay coefficients, by `paper_minimizers_image_div`. -/
theorem belowHalfAtOne_transport :
    ExperimentComparisons.minimizers (decayPair.image fun lam => lam / 2)
        (fun μ => belowHalfAtOne (paperL2Params 2 0 (fun _ => 1) zeroField initialOne μ)) =
      {3 / 8} := by
  rw [paper_minimizers_image_div belowHalfAtOne 2 two_ne_zero (fun _ => 1) zeroField
    initialOne decayPair, belowHalfAtOne_decay_minimizers, Finset.image_singleton]
  norm_num

/-! ## Gradients of batch losses -/

/-- The supplied field `x ↦ x`. -/
def identityField : ℕ → Vec 1 → Vec 1 := fun _ x => x

/-- `identityField` is the gradient field of the batch loss `quadraticPotential (fun _ => 1)`. -/
theorem identityField_hasGradientAt (t : ℕ) (x : Vec 1) :
    HasGradientAt (quadraticPotential fun _ => 1) (identityField t x) x := by
  have h := quadraticPotential_hasFDerivAt (fun _ : Fin 1 => (1 : ℝ)) x
  have hx : identityField t x = fun i => (fun _ : Fin 1 => (1 : ℝ)) i * x i := by
    funext i
    simp [identityField]
  rw [hx]
  exact h

/-- **Proposition 1 with a nonconstant schedule, an instance.** For the batch losses
`quadraticPotential (fun _ => 1)` with gradient field `identityField`, learning rate `2`, decay
`1/2` and multiplier `1/(k+1)` at update `k + 1`: the supplied vectors of the L2 coefficient
`(1/2)/2` are gradients of the regularized batch losses, and the run on them without L2 term or
decay has the parameter trajectory of the decoupled run. -/
theorem identity_scheduled_proposition1 (θ : Vec 1) :
    (∀ t x, HasGradientAt
        (fun y => quadraticPotential (fun _ => 1) y + quadraticPotential (fun _ => 1 / 2 / 2) y)
        (identityField t x + fun i => (1 / 2 / 2) * x i) x) ∧
      ∀ t, (paperSGDRun 2 0 0 (fun k => 1 / ((k : ℝ) + 1)) false
          (fun k x => identityField k x + fun i => (1 / 2 / 2) * x i) θ t).param =
        (paperSGDRun 2 0 (1 / 2) (fun k => 1 / ((k : ℝ) + 1)) true identityField θ t).param :=
  scheduled_proposition1 (f := fun _ => quadraticPotential fun _ => 1)
    identityField_hasGradientAt 2 (1 / 2) two_ne_zero _ θ

/-- **Gradients of batch losses with momentum, an instance.** With `α = η = 1`, momentum
factor `1/2` and decay `1/2`, no L2 coefficient reproduces every decoupled parameter trajectory
on the fields whose vectors are gradients of the batch losses. -/
theorem c1_gradient_no_universal_coefficient :
    ¬ ∃ μ : ℝ, ∀ (θ : Vec 1) (f : ℕ → Vec 1 → ℝ) (G : ℕ → Vec 1 → Vec 1),
      (∀ t x, HasGradientAt (f t) (G t x) x) → ∀ t : ℕ,
        (paperSGDRun 1 (1 / 2) μ (fun _ => 1) false G θ t).param =
          (paperSGDRun 1 (1 / 2) (1 / 2) (fun _ => 1) true G θ t).param :=
  no_universal_l2_coefficient_gradient (by norm_num) 1 (1 / 2) (1 / 2) (fun _ => 1)
    (by norm_num) (by norm_num)

/-- **Gradients of batch losses with momentum and a nonconstant schedule, an instance.** With
learning rate `2`, momentum factor `1/2`, decay `1/2` and multiplier `1/(k+1)` at update
`k + 1`, no L2 coefficient reproduces every decoupled parameter trajectory on the fields whose
vectors are gradients of the batch losses. -/
theorem scheduled_gradient_no_universal_coefficient :
    ¬ ∃ μ : ℝ, ∀ (θ : Vec 1) (f : ℕ → Vec 1 → ℝ) (G : ℕ → Vec 1 → Vec 1),
      (∀ t x, HasGradientAt (f t) (G t x) x) → ∀ t : ℕ,
        (paperSGDRun 2 (1 / 2) μ (fun k => 1 / ((k : ℝ) + 1)) false G θ t).param =
          (paperSGDRun 2 (1 / 2) (1 / 2) (fun k => 1 / ((k : ℝ) + 1)) true G θ t).param :=
  no_universal_l2_coefficient_gradient (by norm_num) 2 (1 / 2) (1 / 2) _
    (by norm_num) (by norm_num)

/-- **Gradients of batch losses at learning rate zero, an instance**, with momentum factor
zero. -/
theorem zero_rate_gradient_no_universal_coefficient :
    ¬ ∃ μ : ℝ, ∀ (θ : Vec 1) (f : ℕ → Vec 1 → ℝ) (G : ℕ → Vec 1 → Vec 1),
      (∀ t x, HasGradientAt (f t) (G t x) x) → ∀ t : ℕ,
        (paperSGDRun 0 0 μ (fun _ => 1) false G θ t).param =
          (paperSGDRun 0 0 (1 / 2) (fun _ => 1) true G θ t).param :=
  no_universal_l2_coefficient_gradient_of_zero_rate (by norm_num) 0 (1 / 2) (fun _ => 1)
    (by norm_num)

/-- **Gradients of batch losses at momentum zero.** With learning rate one a single
coefficient exists, by `universal_l2_coefficient_gradient_iff`. -/
theorem zero_momentum_gradient_coefficient_exists :
    ∃ μ : ℝ, ∀ (θ : Vec 1) (f : ℕ → Vec 1 → ℝ) (G : ℕ → Vec 1 → Vec 1),
      (∀ t x, HasGradientAt (f t) (G t x) x) → ∀ t : ℕ,
        (paperSGDRun 1 0 μ (fun _ => 1) false G θ t).param =
          (paperSGDRun 1 0 (1 / 2) (fun _ => 1) true G θ t).param :=
  (universal_l2_coefficient_gradient_iff 1 0 (1 / 2) 1).mpr (Or.inr (Or.inr ⟨rfl, one_ne_zero⟩))

end AdamW.SGDScheduledTransport.Checks
