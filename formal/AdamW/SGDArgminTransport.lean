import AdamW.Algebra
import AdamW.ExperimentComparisons
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Extr

/-!
# Transport of optimal L2 coefficients for standard SGD

Source: Loshchilov and Hutter, arXiv:1711.05101v3, original TeX `iclr2019_crc.tex` inside the
pinned `arXiv-1711.05101v3.tar.gz`. Eq. (1) is TeX line 237 and Proposition 1 is TeX lines
243-245. TeX lines 248-250 add: "if there is an overall best weight decay value λ, the best
value of λ' is tightly coupled with the learning rate α". Section 4.2 (TeX lines 532-545)
tests that hypothesis on the Figure 2 grids.

For standard SGD without momentum, with one fixed nonzero learning rate `α` at every step,
this module derives that the coefficient map `λ ↦ λ / α` carries the set of all decay
coefficients minimizing a criterion of their own Eq. (1) run onto the set of all L2
coefficients minimizing the same criterion of their own L2 run, over corresponding domains.
The equality of scores is derived from `sgd_trajectory_equiv`; it is not a premise.

Exact scope.
* Runs are the exact-real recurrences `sgdL2` and `sgdWD` of `AdamW.Algebra` iterated by
  `trajectory` on `Vec n = Fin n → ℝ`, for every dimension `n`.
* The supplied vectors `field k θ` are arbitrary and may depend on the step and the state.
  They are batch gradients only under the separate `HasGradientAt` hypotheses of the final
  section.
* A criterion is any function of the whole run, for example of its value at one horizon,
  with values in any type carrying `≤`. It may not depend on the coefficient label.
* Coefficient domains are arbitrary sets of reals: finite grids, intervals, negative values,
  all reals or the empty set. The learning rate may have either sign; the transport uses
  only `α ≠ 0`. A sign of `α` is assumed only in `image_div_Ici_zero`,
  `l2Minimizers_nonneg` (`0 < α`, the paper's nonnegative coefficients are then matched with
  themselves) and `image_div_Ici_zero_of_neg` (`α < 0`, where they are not).
* Every minimizer is retained. Ties, nonattainment and empty domains are transported.

Not covered: Algorithm 1 with momentum or schedule multipliers, Adam or AdamW, floating-point
or released Torch execution, and the measured Figure 2 surfaces. No statement here asserts
that an optimal decay value is independent of `α`; that appears only as an explicit
hypothesis in `l2Minimizers_of_rate_independent` and `unique_l2_optimum_of_rate_independent`.
The checks module proves it only for the zero field, whose run does not depend on `α`, and
exhibits a field for which it fails.
-/

noncomputable section

namespace AdamW.SGDArgminTransport

/-! ## Minimizer sets on declared domains -/

section MinimizerSet

/-- Every minimizer of `score` on the declared domain `D`: membership in `D` together with
comparison against every declared alternative. All ties are retained. The set is empty when
`D` is empty and when no element of `D` attains a lower bound of the scores on `D`. -/
def minimizerSet {ι β : Type*} [LE β] (D : Set ι) (score : ι → β) : Set ι :=
  {i | i ∈ D ∧ ∀ j ∈ D, score i ≤ score j}

theorem mem_minimizerSet_iff {ι β : Type*} [LE β] {D : Set ι} {score : ι → β} {i : ι} :
    i ∈ minimizerSet D score ↔ i ∈ D ∧ ∀ j ∈ D, score i ≤ score j :=
  Iff.rfl

theorem minimizerSet_subset {ι β : Type*} [LE β] (D : Set ι) (score : ι → β) :
    minimizerSet D score ⊆ D :=
  fun _ hi => (mem_minimizerSet_iff.mp hi).1

theorem minimizerSet_empty {ι β : Type*} [LE β] (score : ι → β) :
    minimizerSet (∅ : Set ι) score = ∅ :=
  Set.subset_empty_iff.mp (minimizerSet_subset ∅ score)

/-- A constant score makes every declared alternative a minimizer. -/
theorem minimizerSet_const {ι β : Type*} [Preorder β] (D : Set ι) (b : β) :
    minimizerSet D (fun _ => b) = D := by
  ext i
  rw [mem_minimizerSet_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => le_rfl⟩⟩

/-- Agreement with Mathlib's `IsMinOn`, which does not itself include membership. -/
theorem mem_minimizerSet_iff_isMinOn {ι β : Type*} [Preorder β] {D : Set ι}
    {score : ι → β} {i : ι} :
    i ∈ minimizerSet D score ↔ i ∈ D ∧ IsMinOn score D i := by
  rw [mem_minimizerSet_iff, isMinOn_iff]

/-- On a declared finite grid with exact rational scores, membership is the existing
`IsMinimizer` predicate of `AdamW.Evidence`. -/
theorem mem_minimizerSet_coe_iff {ι : Type*} (eligible : Finset ι) (score : ι → ℚ) (i : ι) :
    i ∈ minimizerSet (↑eligible : Set ι) score ↔ IsMinimizer eligible score i :=
  Iff.rfl

/-- On a declared finite grid with exact rational scores, the set is the existing
tie-retaining finset `ExperimentComparisons.minimizers`. -/
theorem coe_minimizers {ι : Type*} (eligible : Finset ι) (score : ι → ℚ) :
    (↑(ExperimentComparisons.minimizers eligible score) : Set ι) =
      minimizerSet (↑eligible : Set ι) score := by
  ext i
  rw [Finset.mem_coe, ExperimentComparisons.mem_minimizers_iff]
  exact (mem_minimizerSet_coe_iff eligible score i).symm

end MinimizerSet

/-! ## Transport along a coefficient map -/

section Transport

variable {ι κ β : Type*} [LE β] {f : ι → κ} {D : Set ι} {E : Set κ}
  {source : ι → β} {target : κ → β}

/-- If every source score equals the target score of the mapped coefficient, the image of the
source domain has exactly the image of the source minimizer set as its minimizer set.
Injectivity is not needed for this set equality. -/
theorem minimizerSet_image (hscore : ∀ i, source i = target (f i)) :
    minimizerSet (f '' D) target = f '' minimizerSet D source := by
  ext k
  rw [mem_minimizerSet_iff]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hmin⟩
    refine ⟨i, mem_minimizerSet_iff.mpr ⟨hi, fun j hj => ?_⟩, rfl⟩
    rw [hscore i, hscore j]
    exact hmin (f j) (Set.mem_image_of_mem f hj)
  · rintro ⟨i, hmem, rfl⟩
    obtain ⟨hi, hmin⟩ := mem_minimizerSet_iff.mp hmem
    refine ⟨Set.mem_image_of_mem f hi, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    rw [← hscore i, ← hscore j]
    exact hmin j hj

/-- With an injective coefficient map, a coefficient is a source minimizer exactly when its
image is a target minimizer over the image domain. -/
theorem image_mem_minimizerSet_iff (hf : Function.Injective f)
    (hscore : ∀ i, source i = target (f i)) (i : ι) :
    f i ∈ minimizerSet (f '' D) target ↔ i ∈ minimizerSet D source := by
  rw [minimizerSet_image hscore]
  exact hf.mem_set_image

/-- Forward transfer to a separately declared target domain `E`: a source minimizer whose
image is declared is a target minimizer when every declared target alternative has a
declared source preimage, `E ⊆ f '' D`. Membership of the mapped candidate alone does not
suffice; see `SGDArgminTransportChecks`. -/
theorem image_mem_minimizerSet_of_subset_image (hscore : ∀ i, source i = target (f i))
    {i : ι} (hi : i ∈ minimizerSet D source) (hfi : f i ∈ E) (hE : E ⊆ f '' D) :
    f i ∈ minimizerSet E target := by
  obtain ⟨-, hmin⟩ := mem_minimizerSet_iff.mp hi
  refine mem_minimizerSet_iff.mpr ⟨hfi, fun k hk => ?_⟩
  obtain ⟨j, hj, rfl⟩ := hE hk
  rw [← hscore i, ← hscore j]
  exact hmin j hj

/-- Backward transfer from a separately declared target domain `E`: a declared coefficient
whose image is a target minimizer is a source minimizer when every declared source
alternative has a declared target image, `f '' D ⊆ E`. -/
theorem mem_minimizerSet_of_image_subset (hscore : ∀ i, source i = target (f i))
    {i : ι} (hfi : f i ∈ minimizerSet E target) (hi : i ∈ D) (hD : f '' D ⊆ E) :
    i ∈ minimizerSet D source := by
  obtain ⟨-, hmin⟩ := mem_minimizerSet_iff.mp hfi
  refine mem_minimizerSet_iff.mpr ⟨hi, fun j hj => ?_⟩
  rw [hscore i, hscore j]
  exact hmin (f j) (hD (Set.mem_image_of_mem f hj))

/-- For a constant score the transported statement is the domain equation itself, so a
statement that holds for every score forces `E = f '' D`. -/
theorem image_eq_of_minimizerSet_const {γ : Type*} [Preorder γ] (b : γ)
    (h : minimizerSet E (fun _ => b) = f '' minimizerSet D (fun _ => b)) : E = f '' D := by
  rwa [minimizerSet_const, minimizerSet_const] at h

end Transport

/-! ## Coefficient domains under `λ ↦ λ / α` -/

section Domains

theorem div_coefficient_injective {α : ℝ} (hα : α ≠ 0) :
    Function.Injective fun lam : ℝ => lam / α :=
  fun _ _ h => (div_left_inj' hα).mp h

theorem div_coefficient_surjective {α : ℝ} (hα : α ≠ 0) :
    Function.Surjective fun lam : ℝ => lam / α :=
  fun μ => ⟨α * μ, mul_div_cancel_left₀ μ hα⟩

/-- Because `lam ↦ lam / α` is bijective, the image condition on the L2 domain and the
preimage condition on the decay domain are one and the same correspondence. -/
theorem image_div_eq_iff_preimage {α : ℝ} (hα : α ≠ 0) (D E : Set ℝ) :
    E = (fun lam => lam / α) '' D ↔ D = (fun lam => lam / α) ⁻¹' E := by
  constructor
  · rintro rfl
    exact (Set.preimage_image_eq D (div_coefficient_injective hα)).symm
  · rintro rfl
    exact (Set.image_preimage_eq E (div_coefficient_surjective hα)).symm

/-- Preimage form of the matched domain. -/
theorem mem_image_div_iff {α : ℝ} (hα : α ≠ 0) (D : Set ℝ) (μ : ℝ) :
    μ ∈ (fun lam => lam / α) '' D ↔ α * μ ∈ D := by
  constructor
  · rintro ⟨lam, hlam, rfl⟩
    show α * (lam / α) ∈ D
    rwa [mul_div_cancel₀ lam hα]
  · intro h
    exact ⟨α * μ, h, mul_div_cancel_left₀ μ hα⟩

/-- All real coefficients form a matched domain for every nonzero learning rate. -/
theorem image_div_univ {α : ℝ} (hα : α ≠ 0) :
    (fun lam : ℝ => lam / α) '' Set.univ = Set.univ := by
  ext μ
  rw [mem_image_div_iff hα]
  exact ⟨fun _ => Set.mem_univ μ, fun _ => Set.mem_univ (α * μ)⟩

/-- For a positive learning rate the nonnegative coefficients are matched with themselves.
The positivity assumption is needed: see `image_div_Ici_zero_of_neg`. -/
theorem image_div_Ici_zero {α : ℝ} (hα : 0 < α) :
    (fun lam : ℝ => lam / α) '' Set.Ici 0 = Set.Ici 0 := by
  ext μ
  rw [mem_image_div_iff hα.ne' (Set.Ici 0) μ, Set.mem_Ici, Set.mem_Ici]
  constructor
  · intro h
    have h' := div_nonneg h hα.le
    rwa [mul_div_cancel_left₀ μ hα.ne'] at h'
  · intro h
    exact mul_nonneg hα.le h

/-- For a negative learning rate the nonnegative decay coefficients correspond to the
nonpositive L2 coefficients, so the nonnegative domain is not matched with itself. -/
theorem image_div_Ici_zero_of_neg {α : ℝ} (hα : α < 0) :
    (fun lam : ℝ => lam / α) '' Set.Ici 0 = Set.Iic 0 := by
  ext μ
  rw [mem_image_div_iff hα.ne (Set.Ici 0) μ, Set.mem_Ici, Set.mem_Iic]
  constructor
  · intro h
    nlinarith
  · intro h
    exact mul_nonneg_of_nonpos_of_nonpos hα.le h

/-- A nonzero common optimal decay value gives different L2 values at different learning
rates. -/
theorem div_ne_div_of_ne {lamStar α₁ α₂ : ℝ} (hlam : lamStar ≠ 0) (hne : α₁ ≠ α₂) :
    lamStar / α₁ ≠ lamStar / α₂ := by
  intro h
  apply hne
  rw [div_eq_mul_inv, div_eq_mul_inv] at h
  exact inv_inj.mp (mul_left_cancel₀ hlam h)

end Domains

/-! ## Standard SGD runs at one fixed learning rate -/

section SGD

variable {n : ℕ}

/-- Standard SGD without momentum, learning rate `α` at every step and L2 coefficient `μ`:
`θ ↦ θ - α (v + μ θ)` with the vector `v = field k θ` supplied at step `k`. -/
def l2Run (α μ : ℝ) (field : ℕ → Vec n → Vec n) (initial : Vec n) : ℕ → Vec n :=
  trajectory (fun k θ => sgdL2 α μ θ (field k θ)) initial

/-- Eq. (1) without momentum, learning rate `α` at every step and per-step decay rate `lam`:
`θ ↦ (1 - lam) θ - α v` with the same supplied vector `v = field k θ`. -/
def decayRun (α lam : ℝ) (field : ℕ → Vec n → Vec n) (initial : Vec n) : ℕ → Vec n :=
  trajectory (fun k θ => sgdWD α lam θ (field k θ)) initial

theorem l2Run_zero (α μ : ℝ) (field : ℕ → Vec n → Vec n) (initial : Vec n) :
    l2Run α μ field initial 0 = initial :=
  rfl

theorem decayRun_zero (α lam : ℝ) (field : ℕ → Vec n → Vec n) (initial : Vec n) :
    decayRun α lam field initial 0 = initial :=
  rfl

theorem l2Run_succ (α μ : ℝ) (field : ℕ → Vec n → Vec n) (initial : Vec n) (t : ℕ) :
    l2Run α μ field initial (t + 1) =
      sgdL2 α μ (l2Run α μ field initial t) (field t (l2Run α μ field initial t)) :=
  rfl

theorem decayRun_succ (α lam : ℝ) (field : ℕ → Vec n → Vec n) (initial : Vec n) (t : ℕ) :
    decayRun α lam field initial (t + 1) =
      sgdWD α lam (decayRun α lam field initial t) (field t (decayRun α lam field initial t)) :=
  rfl

/-- `sgd_trajectory_equiv` as an equality of whole runs. -/
theorem l2Run_div_eq_decayRun (α lam : ℝ) (hα : α ≠ 0) (field : ℕ → Vec n → Vec n)
    (initial : Vec n) : l2Run α (lam / α) field initial = decayRun α lam field initial := by
  funext t
  exact sgd_trajectory_equiv α lam hα field initial t

/-- The same run equality read through the inverse map `μ ↦ α μ`. -/
theorem l2Run_eq_decayRun_mul (α μ : ℝ) (hα : α ≠ 0) (field : ℕ → Vec n → Vec n)
    (initial : Vec n) : l2Run α μ field initial = decayRun α (α * μ) field initial := by
  rw [← l2Run_div_eq_decayRun α (α * μ) hα field initial, mul_div_cancel_left₀ μ hα]

/-- A criterion evaluated on equal runs has equal values. -/
theorem decay_criterion_eq {γ : Type*} (criterion : (ℕ → Vec n) → γ) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (lam : ℝ) :
    criterion (decayRun α lam field initial) = criterion (l2Run α (lam / α) field initial) := by
  rw [l2Run_div_eq_decayRun α lam hα field initial]

variable {β : Type*} [LE β]

/-- All L2 coefficients in the declared domain `E` whose own L2 run minimizes `criterion`. -/
def l2Minimizers (criterion : (ℕ → Vec n) → β) (α : ℝ) (field : ℕ → Vec n → Vec n)
    (initial : Vec n) (E : Set ℝ) : Set ℝ :=
  minimizerSet E fun μ => criterion (l2Run α μ field initial)

/-- All decay coefficients in the declared domain `D` whose own Eq. (1) run minimizes
`criterion`. -/
def decayMinimizers (criterion : (ℕ → Vec n) → β) (α : ℝ) (field : ℕ → Vec n → Vec n)
    (initial : Vec n) (D : Set ℝ) : Set ℝ :=
  minimizerSet D fun lam => criterion (decayRun α lam field initial)

theorem mem_l2Minimizers_iff {criterion : (ℕ → Vec n) → β} {α : ℝ}
    {field : ℕ → Vec n → Vec n} {initial : Vec n} {E : Set ℝ} {μ : ℝ} :
    μ ∈ l2Minimizers criterion α field initial E ↔
      μ ∈ E ∧ ∀ ν ∈ E, criterion (l2Run α μ field initial) ≤
        criterion (l2Run α ν field initial) :=
  Iff.rfl

theorem mem_decayMinimizers_iff {criterion : (ℕ → Vec n) → β} {α : ℝ}
    {field : ℕ → Vec n → Vec n} {initial : Vec n} {D : Set ℝ} {lam : ℝ} :
    lam ∈ decayMinimizers criterion α field initial D ↔
      lam ∈ D ∧ ∀ j ∈ D, criterion (decayRun α lam field initial) ≤
        criterion (decayRun α j field initial) :=
  Iff.rfl

/-- **Transport of all optimal coefficients.** For one fixed nonzero learning rate, the L2
coefficients minimizing a criterion of their own run over the matched domain
`(fun lam => lam / α) '' D` are exactly the images `lam / α` of the decay coefficients
minimizing the same criterion of their own Eq. (1) run over `D`. -/
theorem l2Minimizers_image_div (criterion : (ℕ → Vec n) → β) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (D : Set ℝ) :
    l2Minimizers criterion α field initial ((fun lam => lam / α) '' D) =
      (fun lam => lam / α) '' decayMinimizers criterion α field initial D := by
  unfold l2Minimizers decayMinimizers
  apply minimizerSet_image
  intro lam
  exact decay_criterion_eq criterion α hα field initial lam

/-- The same transport read from the L2 side through `μ ↦ α μ`. -/
theorem decayMinimizers_image_mul (criterion : (ℕ → Vec n) → β) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (E : Set ℝ) :
    decayMinimizers criterion α field initial ((fun μ => α * μ) '' E) =
      (fun μ => α * μ) '' l2Minimizers criterion α field initial E := by
  unfold l2Minimizers decayMinimizers
  apply minimizerSet_image
  intro μ
  show criterion (l2Run α μ field initial) = criterion (decayRun α (α * μ) field initial)
  rw [l2Run_eq_decayRun_mul α μ hα field initial]

/-- Pointwise form over matched domains. -/
theorem div_mem_l2Minimizers_iff (criterion : (ℕ → Vec n) → β) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (D : Set ℝ) (lam : ℝ) :
    lam / α ∈ l2Minimizers criterion α field initial ((fun lam => lam / α) '' D) ↔
      lam ∈ decayMinimizers criterion α field initial D := by
  rw [l2Minimizers_image_div criterion α hα field initial D]
  exact (div_coefficient_injective hα).mem_set_image

/-- Pointwise form read from the L2 side. -/
theorem mul_mem_decayMinimizers_iff (criterion : (ℕ → Vec n) → β) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (E : Set ℝ) (μ : ℝ) :
    α * μ ∈ decayMinimizers criterion α field initial ((fun μ => α * μ) '' E) ↔
      μ ∈ l2Minimizers criterion α field initial E := by
  rw [decayMinimizers_image_mul criterion α hα field initial E]
  exact (mul_right_injective₀ hα).mem_set_image

/-- The criterion evaluated at one horizon `T`: the final-point special case. -/
theorem horizon_minimizers_image_div (φ : Vec n → β) (T : ℕ) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (D : Set ℝ) :
    minimizerSet ((fun lam => lam / α) '' D) (fun μ => φ (l2Run α μ field initial T)) =
      (fun lam => lam / α) ''
        minimizerSet D (fun lam => φ (decayRun α lam field initial T)) :=
  l2Minimizers_image_div (fun run => φ (run T)) α hα field initial D

/-- All real coefficients on both sides. -/
theorem l2Minimizers_univ (criterion : (ℕ → Vec n) → β) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) :
    l2Minimizers criterion α field initial Set.univ =
      (fun lam => lam / α) '' decayMinimizers criterion α field initial Set.univ := by
  have h := l2Minimizers_image_div criterion α hα field initial Set.univ
  rwa [image_div_univ hα] at h

/-- Nonnegative coefficients on both sides, for a positive learning rate. -/
theorem l2Minimizers_nonneg (criterion : (ℕ → Vec n) → β) (α : ℝ) (hα : 0 < α)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) :
    l2Minimizers criterion α field initial (Set.Ici 0) =
      (fun lam => lam / α) '' decayMinimizers criterion α field initial (Set.Ici 0) := by
  have h := l2Minimizers_image_div criterion α hα.ne' field initial (Set.Ici 0)
  rwa [image_div_Ici_zero hα] at h

/-! ### Ties, nonattainment and empty domains -/

/-- An empty declared domain has no minimizer, on either side. -/
theorem decayMinimizers_empty (criterion : (ℕ → Vec n) → β) (α : ℝ)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) :
    decayMinimizers criterion α field initial ∅ = ∅ :=
  minimizerSet_empty _

theorem l2Minimizers_image_empty (criterion : (ℕ → Vec n) → β) (α : ℝ)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) :
    l2Minimizers criterion α field initial ((fun lam => lam / α) '' ∅) = ∅ := by
  rw [Set.image_empty]
  exact minimizerSet_empty _

/-- No minimizer exists on one side exactly when none exists on the other. -/
theorem l2Minimizers_eq_empty_iff (criterion : (ℕ → Vec n) → β) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (D : Set ℝ) :
    l2Minimizers criterion α field initial ((fun lam => lam / α) '' D) = ∅ ↔
      decayMinimizers criterion α field initial D = ∅ := by
  rw [l2Minimizers_image_div criterion α hα field initial D, Set.image_eq_empty]

/-- The number of tied minimizers, possibly infinite, is the same on both sides. -/
theorem l2Minimizers_encard (criterion : (ℕ → Vec n) → β) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (D : Set ℝ) :
    (l2Minimizers criterion α field initial ((fun lam => lam / α) '' D)).encard =
      (decayMinimizers criterion α field initial D).encard := by
  rw [l2Minimizers_image_div criterion α hα field initial D]
  exact (div_coefficient_injective hα).encard_image _

/-- A unique optimal decay value corresponds exactly to a unique optimal L2 value. -/
theorem l2Minimizers_eq_singleton_iff (criterion : (ℕ → Vec n) → β) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (D : Set ℝ) (lamStar : ℝ) :
    l2Minimizers criterion α field initial ((fun lam => lam / α) '' D) = {lamStar / α} ↔
      decayMinimizers criterion α field initial D = {lamStar} := by
  rw [l2Minimizers_image_div criterion α hα field initial D]
  constructor
  · intro h
    apply (div_coefficient_injective hα).image_injective
    rw [h, Set.image_singleton]
  · intro h
    rw [h, Set.image_singleton]

/-! ### Separately declared domains -/

/-- Separately declared domains with an explicit correspondence hypothesis. -/
theorem l2Minimizers_of_domain_eq (criterion : (ℕ → Vec n) → β) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) {D E : Set ℝ}
    (hDE : E = (fun lam => lam / α) '' D) :
    l2Minimizers criterion α field initial E =
      (fun lam => lam / α) '' decayMinimizers criterion α field initial D := by
  rw [hDE]
  exact l2Minimizers_image_div criterion α hα field initial D

/-- Forward transfer with a separately declared L2 domain `E`. Besides membership of
`lam / α`, every declared L2 alternative must have its decay counterpart declared. -/
theorem div_mem_l2Minimizers_of_subset (criterion : (ℕ → Vec n) → β) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) {D E : Set ℝ} {lam : ℝ}
    (hlam : lam ∈ decayMinimizers criterion α field initial D) (hmem : lam / α ∈ E)
    (hE : E ⊆ (fun lam => lam / α) '' D) :
    lam / α ∈ l2Minimizers criterion α field initial E := by
  obtain ⟨-, hmin⟩ := mem_decayMinimizers_iff.mp hlam
  refine mem_l2Minimizers_iff.mpr ⟨hmem, fun ν hν => ?_⟩
  obtain ⟨j, hj, rfl⟩ := hE hν
  show criterion (l2Run α (lam / α) field initial) ≤ criterion (l2Run α (j / α) field initial)
  rw [l2Run_div_eq_decayRun α lam hα field initial, l2Run_div_eq_decayRun α j hα field initial]
  exact hmin j hj

/-- Backward transfer with a separately declared L2 domain `E`. Besides membership of
`lam`, every declared decay alternative must have its L2 counterpart declared. -/
theorem mem_decayMinimizers_of_subset (criterion : (ℕ → Vec n) → β) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) {D E : Set ℝ} {lam : ℝ}
    (hlam : lam / α ∈ l2Minimizers criterion α field initial E) (hmem : lam ∈ D)
    (hD : (fun lam => lam / α) '' D ⊆ E) :
    lam ∈ decayMinimizers criterion α field initial D := by
  obtain ⟨-, hmin⟩ := mem_l2Minimizers_iff.mp hlam
  refine mem_decayMinimizers_iff.mpr ⟨hmem, fun j hj => ?_⟩
  have hj' := hmin (j / α) (hD (Set.mem_image_of_mem (fun lam => lam / α) hj))
  rwa [l2Run_div_eq_decayRun α lam hα field initial,
    l2Run_div_eq_decayRun α j hα field initial] at hj'

/-- Criterion-independent pointwise transport holds exactly for corresponding domains. The
direction to the domain equation uses only the constant criteria. -/
theorem forall_criteria_transport_iff (α : ℝ) (hα : α ≠ 0) (field : ℕ → Vec n → Vec n)
    (initial : Vec n) (D E : Set ℝ) :
    (∀ (criterion : (ℕ → Vec n) → ℝ) (lam : ℝ),
        lam / α ∈ l2Minimizers criterion α field initial E ↔
          lam ∈ decayMinimizers criterion α field initial D) ↔
      E = (fun lam => lam / α) '' D := by
  constructor
  · intro h
    ext μ
    rw [mem_image_div_iff hα D μ]
    have hμ := h (fun _ => 0) (α * μ)
    rw [mul_div_cancel_left₀ μ hα, mem_l2Minimizers_iff, mem_decayMinimizers_iff] at hμ
    constructor
    · intro hE
      exact (hμ.mp ⟨hE, fun _ _ => le_rfl⟩).1
    · intro hD
      exact (hμ.mpr ⟨hD, fun _ _ => le_rfl⟩).1
  · rintro rfl criterion lam
    exact div_mem_l2Minimizers_iff criterion α hα field initial D lam

/-! ### Declared finite grids -/

/-- Finite grids: the matched L2 grid is `G.image (fun lam => lam / α)`. -/
theorem l2Minimizers_finset_image (criterion : (ℕ → Vec n) → β) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (G : Finset ℝ) :
    l2Minimizers criterion α field initial ↑(G.image fun lam => lam / α) =
      (fun lam => lam / α) '' decayMinimizers criterion α field initial ↑G := by
  rw [Finset.coe_image]
  exact l2Minimizers_image_div criterion α hα field initial ↑G

/-- Two separately declared finite grids with an explicit correspondence hypothesis. -/
theorem l2Minimizers_of_finset_eq (criterion : (ℕ → Vec n) → β) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) {G H : Finset ℝ}
    (hGH : H = G.image fun lam => lam / α) :
    l2Minimizers criterion α field initial ↑H =
      (fun lam => lam / α) '' decayMinimizers criterion α field initial ↑G := by
  rw [hGH]
  exact l2Minimizers_finset_image criterion α hα field initial G

/-- For two declared finite grids, criterion-independent pointwise transport holds exactly
when the L2 grid is the image of the decay grid. -/
theorem finset_transport_iff (α : ℝ) (hα : α ≠ 0) (field : ℕ → Vec n → Vec n)
    (initial : Vec n) (G H : Finset ℝ) :
    (∀ (criterion : (ℕ → Vec n) → ℝ) (lam : ℝ),
        lam / α ∈ l2Minimizers criterion α field initial ↑H ↔
          lam ∈ decayMinimizers criterion α field initial ↑G) ↔
      H = G.image fun lam => lam / α := by
  rw [forall_criteria_transport_iff α hα field initial ↑G ↑H, ← Finset.coe_image,
    Finset.coe_inj]

/-! ### The conditional reading of TeX line 249 -/

/-- TeX line 249 read as a conditional. If, at every learning rate in `rates`, the decay
minimizer set over the common declared domain `D` is the same set `S` (an explicit hypothesis
about the decay runs, not derived here), then at each such learning rate the L2 minimizer set
over the matched domain is `S` divided by that learning rate. -/
theorem l2Minimizers_of_rate_independent (criterion : (ℕ → Vec n) → β)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (D S rates : Set ℝ)
    (hrates : ∀ α ∈ rates, α ≠ 0)
    (hcommon : ∀ α ∈ rates, decayMinimizers criterion α field initial D = S) :
    ∀ α ∈ rates, l2Minimizers criterion α field initial ((fun lam => lam / α) '' D) =
      (fun lam => lam / α) '' S := by
  intro α hα
  rw [l2Minimizers_image_div criterion α (hrates α hα) field initial D, hcommon α hα]

/-- Unique-optimum form of the conditional reading of TeX line 249. If `lamStar` is the unique
optimal decay value over `D` at every learning rate in `rates` (an explicit hypothesis), then
at each such rate the unique optimal L2 value over the matched domain is `lamStar / α`, and
for `lamStar ≠ 0` these values differ between different rates. -/
theorem unique_l2_optimum_of_rate_independent (criterion : (ℕ → Vec n) → β)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (D rates : Set ℝ) (lamStar : ℝ)
    (hrates : ∀ α ∈ rates, α ≠ 0)
    (hcommon : ∀ α ∈ rates, decayMinimizers criterion α field initial D = {lamStar}) :
    (∀ α ∈ rates, l2Minimizers criterion α field initial ((fun lam => lam / α) '' D) =
        {lamStar / α}) ∧
      (lamStar ≠ 0 → ∀ α₁ ∈ rates, ∀ α₂ ∈ rates, α₁ ≠ α₂ → lamStar / α₁ ≠ lamStar / α₂) := by
  refine ⟨fun α hα => ?_, fun hlam α₁ _ α₂ _ hne => div_ne_div_of_ne hlam hne⟩
  exact (l2Minimizers_eq_singleton_iff criterion α (hrates α hα) field initial D lamStar).mpr
    (hcommon α hα)

end SGD

/-! ## Finite grids with exact rational criteria -/

section RationalGrid

/-- Finite-grid transport stated with the existing `ExperimentComparisons.minimizers`. -/
theorem minimizers_image {ι κ : Type*} [DecidableEq κ] {f : ι → κ} {G : Finset ι}
    {source : ι → ℚ} {target : κ → ℚ} (hscore : ∀ i, source i = target (f i)) :
    ExperimentComparisons.minimizers (G.image f) target =
      (ExperimentComparisons.minimizers G source).image f := by
  rw [← Finset.coe_inj, coe_minimizers, Finset.coe_image, minimizerSet_image hscore,
    ← coe_minimizers, ← Finset.coe_image]

variable {n : ℕ}

/-- SGD instance with an exact rational criterion of the run, for example an error rate of
the parameters reached at a horizon. -/
theorem minimizers_image_div (criterion : (ℕ → Vec n) → ℚ) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (G : Finset ℝ) :
    ExperimentComparisons.minimizers (G.image fun lam => lam / α)
        (fun μ => criterion (l2Run α μ field initial)) =
      (ExperimentComparisons.minimizers G
        fun lam => criterion (decayRun α lam field initial)).image fun lam => lam / α := by
  apply minimizers_image
  intro lam
  exact decay_criterion_eq criterion α hα field initial lam

/-- Pointwise form with the existing `IsMinimizer` predicate. -/
theorem isMinimizer_image_div_iff (criterion : (ℕ → Vec n) → ℚ) (α : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (G : Finset ℝ) (lam : ℝ) :
    IsMinimizer (G.image fun lam => lam / α) (fun μ => criterion (l2Run α μ field initial))
        (lam / α) ↔
      IsMinimizer G (fun lam => criterion (decayRun α lam field initial)) lam := by
  rw [← mem_minimizerSet_coe_iff, ← mem_minimizerSet_coe_iff, Finset.coe_image]
  exact div_mem_l2Minimizers_iff criterion α hα field initial ↑G lam

end RationalGrid

/-! ## Differentiation connection (Proposition 1 for batch losses) -/

section Gradient

variable {n : ℕ}

/-- If the supplied vector at the current point of the decay run is a gradient of that
step's batch loss, the next point is a plain SGD step along a gradient of the batch loss
regularized with coefficient `lam / α`. -/
theorem decayRun_step_regularized_gradient {f : ℕ → Vec n → ℝ} (α lam : ℝ) (hα : α ≠ 0)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (t : ℕ)
    (hgrad : HasGradientAt (f t) (field t (decayRun α lam field initial t))
      (decayRun α lam field initial t)) :
    HasGradientAt (fun x => f t x + quadraticPotential (fun _ => lam / α) x)
        (field t (decayRun α lam field initial t) +
          fun i => (lam / α) * decayRun α lam field initial t i)
        (decayRun α lam field initial t) ∧
      decayRun α lam field initial (t + 1) =
        fun i => decayRun α lam field initial t i - α *
          (field t (decayRun α lam field initial t) +
            fun j => (lam / α) * decayRun α lam field initial t j) i := by
  obtain ⟨hreg, hstep⟩ := sgd_regularized_vector_loss hgrad α lam hα
  exact ⟨hreg, (decayRun_succ α lam field initial t).trans hstep.symm⟩

/-- The L2 run is literally plain SGD on the regularized batch loss when the supplied vector
is a gradient of the unregularized batch loss. -/
theorem l2Run_step_regularized_gradient {f : ℕ → Vec n → ℝ} (α μ : ℝ)
    (field : ℕ → Vec n → Vec n) (initial : Vec n) (t : ℕ)
    (hgrad : HasGradientAt (f t) (field t (l2Run α μ field initial t))
      (l2Run α μ field initial t)) :
    HasGradientAt (fun x => f t x + quadraticPotential (fun _ => μ) x)
        (field t (l2Run α μ field initial t) + fun i => μ * l2Run α μ field initial t i)
        (l2Run α μ field initial t) ∧
      l2Run α μ field initial (t + 1) =
        fun i => l2Run α μ field initial t i - α *
          (field t (l2Run α μ field initial t) + fun j => μ * l2Run α μ field initial t j) i :=
  ⟨regularized_hasGradientAt hgrad (fun _ => μ), rfl⟩

end Gradient

end AdamW.SGDArgminTransport
