import AdamW.SGDArgminTransport

/-!
Concrete instances for `AdamW.SGDArgminTransport`. One coordinate, initial value one,
criteria of the value reached at horizon one. The supplied fields are the zero field and the
field `θ ↦ θ`; the latter is called a gradient field only after `identityField_hasGradientAt`.
These are exact synthetic instances, not empirical results or execution records.
-/

noncomputable section

namespace AdamW.SGDArgminTransport.Checks

/-- Initial parameter vector with its single coordinate equal to one. -/
def initialOne : Vec 1 := fun _ => 1

/-- The zero supplied field. -/
def zeroField : ℕ → Vec 1 → Vec 1 := fun _ _ => 0

/-- The supplied field `θ ↦ θ`. -/
def identityField : ℕ → Vec 1 → Vec 1 := fun _ θ => θ

/-- Squared distance of the horizon-one value from one; favors little decay. -/
def toOne (run : ℕ → Vec 1) : ℝ := (run 1 0 - 1) ^ 2

/-- Squared horizon-one value; favors more decay. -/
def toZero (run : ℕ → Vec 1) : ℝ := run 1 0 ^ 2

/-- Squared distance of the horizon-one value from `1/2`. -/
def toHalf (run : ℕ → Vec 1) : ℝ := (run 1 0 - 1 / 2) ^ 2

/-- Squared distance of the horizon-one value from `1/4`. -/
def toQuarter (run : ℕ → Vec 1) : ℝ := (run 1 0 - 1 / 4) ^ 2

/-- One declared grid used for both methods, as on a shared table axis. -/
def sharedGrid : Set ℝ := {1 / 4, 1 / 2, 1}

theorem mem_sharedGrid {x : ℝ} : x ∈ sharedGrid ↔ x = 1 / 4 ∨ x = 1 / 2 ∨ x = 1 :=
  Iff.rfl

/-! ## Horizon-one values -/

theorem zero_decay_one (α lam : ℝ) : decayRun α lam zeroField initialOne 1 0 = 1 - lam := by
  have h : decayRun α lam zeroField initialOne 1 =
      sgdWD α lam initialOne (zeroField 0 initialOne) := rfl
  rw [h]
  simp [sgdWD, initialOne, zeroField]

theorem zero_l2_one (α μ : ℝ) : l2Run α μ zeroField initialOne 1 0 = 1 - α * μ := by
  have h : l2Run α μ zeroField initialOne 1 =
      sgdL2 α μ initialOne (zeroField 0 initialOne) := rfl
  rw [h]
  simp [sgdL2, initialOne, zeroField]

theorem identity_decay_one (α lam : ℝ) :
    decayRun α lam identityField initialOne 1 0 = 1 - lam - α := by
  have h : decayRun α lam identityField initialOne 1 =
      sgdWD α lam initialOne (identityField 0 initialOne) := rfl
  rw [h]
  simp only [sgdWD, initialOne, identityField]
  ring

theorem toOne_decay (α lam : ℝ) : toOne (decayRun α lam zeroField initialOne) = lam ^ 2 := by
  rw [toOne, zero_decay_one]
  ring

theorem toOne_l2 (α μ : ℝ) : toOne (l2Run α μ zeroField initialOne) = (α * μ) ^ 2 := by
  rw [toOne, zero_l2_one]
  ring

theorem toZero_decay (α lam : ℝ) :
    toZero (decayRun α lam zeroField initialOne) = (1 - lam) ^ 2 := by
  rw [toZero, zero_decay_one]

theorem toZero_l2 (α μ : ℝ) : toZero (l2Run α μ zeroField initialOne) = (1 - α * μ) ^ 2 := by
  rw [toZero, zero_l2_one]

theorem toHalf_decay (α lam : ℝ) :
    toHalf (decayRun α lam zeroField initialOne) = (1 / 2 - lam) ^ 2 := by
  rw [toHalf, zero_decay_one]
  ring

theorem toQuarter_identity_decay (α lam : ℝ) :
    toQuarter (decayRun α lam identityField initialOne) = (3 / 4 - lam - α) ^ 2 := by
  rw [toQuarter, identity_decay_one]
  ring

/-! ## Unmatched grids: inclusion of the mapped candidate is not enough -/

/-- With the zero field the unique optimal decay value over the shared grid is `1/4` at every
learning rate. -/
theorem toOne_decayMinimizers_shared (α : ℝ) :
    decayMinimizers toOne α zeroField initialOne sharedGrid = {1 / 4} := by
  ext lam
  rw [mem_decayMinimizers_iff, Set.mem_singleton_iff, mem_sharedGrid]
  constructor
  · rintro ⟨hlam, hmin⟩
    have h := hmin (1 / 4) (mem_sharedGrid.mpr (Or.inl rfl))
    rw [toOne_decay, toOne_decay] at h
    rcases hlam with rfl | rfl | rfl
    · rfl
    · norm_num at h
    · norm_num at h
  · rintro rfl
    refine ⟨Or.inl rfl, fun j hj => ?_⟩
    rw [toOne_decay, toOne_decay]
    rcases mem_sharedGrid.mp hj with rfl | rfl | rfl <;> norm_num

/-- Over the same shared grid, read as L2 coefficients at `α = 1/2`, the unique optimal L2
value is `1/4`. -/
theorem toOne_l2Minimizers_shared :
    l2Minimizers toOne (1 / 2) zeroField initialOne sharedGrid = {1 / 4} := by
  ext μ
  rw [mem_l2Minimizers_iff, Set.mem_singleton_iff, mem_sharedGrid]
  constructor
  · rintro ⟨hμ, hmin⟩
    have h := hmin (1 / 4) (mem_sharedGrid.mpr (Or.inl rfl))
    rw [toOne_l2, toOne_l2] at h
    rcases hμ with rfl | rfl | rfl
    · rfl
    · norm_num at h
    · norm_num at h
  · rintro rfl
    refine ⟨Or.inl rfl, fun ν hν => ?_⟩
    rw [toOne_l2, toOne_l2]
    rcases mem_sharedGrid.mp hν with rfl | rfl | rfl <;> norm_num

/-- **Unmatched grid, forward direction.** The unique optimal decay value `1/4` has image
`(1/4)/(1/2) = 1/2`, which is declared in the shared grid, yet it is not an optimal L2 value
there. The declared L2 value `1/4` has decay counterpart `1/8`, which is not declared on the
decay side, and it is strictly better. -/
theorem mapped_candidate_declared_not_minimizer :
    decayMinimizers toOne (1 / 2) zeroField initialOne sharedGrid = {1 / 4} ∧
      (1 / 4 : ℝ) / (1 / 2) ∈ sharedGrid ∧
      l2Minimizers toOne (1 / 2) zeroField initialOne sharedGrid = {1 / 4} ∧
      (1 / 4 : ℝ) / (1 / 2) ∉ l2Minimizers toOne (1 / 2) zeroField initialOne sharedGrid := by
  refine ⟨toOne_decayMinimizers_shared (1 / 2), ?_, toOne_l2Minimizers_shared, ?_⟩
  · rw [mem_sharedGrid]
    norm_num
  · rw [toOne_l2Minimizers_shared, Set.mem_singleton_iff]
    norm_num

/-- Hence the pointwise iff fails on the shared grid. -/
theorem shared_grid_iff_fails :
    ¬ ∀ lam : ℝ, (lam / (1 / 2) ∈ l2Minimizers toOne (1 / 2) zeroField initialOne sharedGrid ↔
      lam ∈ decayMinimizers toOne (1 / 2) zeroField initialOne sharedGrid) := by
  intro h
  have hdecay : (1 / 4 : ℝ) ∈ decayMinimizers toOne (1 / 2) zeroField initialOne sharedGrid := by
    rw [toOne_decayMinimizers_shared]
    exact Set.mem_singleton _
  exact mapped_candidate_declared_not_minimizer.2.2.2 ((h (1 / 4)).mpr hdecay)

theorem toZero_decayMinimizers_shared (α : ℝ) :
    decayMinimizers toZero α zeroField initialOne sharedGrid = {1} := by
  ext lam
  rw [mem_decayMinimizers_iff, Set.mem_singleton_iff, mem_sharedGrid]
  constructor
  · rintro ⟨hlam, hmin⟩
    have h := hmin 1 (mem_sharedGrid.mpr (Or.inr (Or.inr rfl)))
    rw [toZero_decay, toZero_decay] at h
    rcases hlam with rfl | rfl | rfl
    · norm_num at h
    · norm_num at h
    · rfl
  · rintro rfl
    refine ⟨Or.inr (Or.inr rfl), fun j hj => ?_⟩
    rw [toZero_decay, toZero_decay]
    rcases mem_sharedGrid.mp hj with rfl | rfl | rfl <;> norm_num

theorem toZero_l2Minimizers_shared :
    l2Minimizers toZero (1 / 2) zeroField initialOne sharedGrid = {1} := by
  ext μ
  rw [mem_l2Minimizers_iff, Set.mem_singleton_iff, mem_sharedGrid]
  constructor
  · rintro ⟨hμ, hmin⟩
    have h := hmin 1 (mem_sharedGrid.mpr (Or.inr (Or.inr rfl)))
    rw [toZero_l2, toZero_l2] at h
    rcases hμ with rfl | rfl | rfl
    · norm_num at h
    · norm_num at h
    · rfl
  · rintro rfl
    refine ⟨Or.inr (Or.inr rfl), fun ν hν => ?_⟩
    rw [toZero_l2, toZero_l2]
    rcases mem_sharedGrid.mp hν with rfl | rfl | rfl <;> norm_num

/-- **Unmatched grid, backward direction.** The unique optimal L2 value `1` has decay
counterpart `(1/2) * 1 = 1/2`, which is declared, yet it is not an optimal decay value. The
declared decay value `1`, whose L2 counterpart `2` is not declared, is strictly better. -/
theorem preimage_candidate_declared_not_minimizer :
    l2Minimizers toZero (1 / 2) zeroField initialOne sharedGrid = {1} ∧
      (1 / 2 : ℝ) * 1 ∈ sharedGrid ∧
      decayMinimizers toZero (1 / 2) zeroField initialOne sharedGrid = {1} ∧
      (1 / 2 : ℝ) * 1 ∉ decayMinimizers toZero (1 / 2) zeroField initialOne sharedGrid := by
  refine ⟨toZero_l2Minimizers_shared, ?_, toZero_decayMinimizers_shared (1 / 2), ?_⟩
  · rw [mem_sharedGrid]
    norm_num
  · rw [toZero_decayMinimizers_shared, Set.mem_singleton_iff]
    norm_num

/-- The shared grid violates both domain inclusions of the one-sided transfer theorems. -/
theorem sharedGrid_unmatched :
    (1 / 4 : ℝ) ∈ sharedGrid ∧ (1 / 4 : ℝ) ∉ (fun lam => lam / (1 / 2)) '' sharedGrid ∧
      (1 : ℝ) ∈ sharedGrid ∧ (1 : ℝ) / (1 / 2) ∉ sharedGrid := by
  refine ⟨mem_sharedGrid.mpr (Or.inl rfl), ?_, mem_sharedGrid.mpr (Or.inr (Or.inr rfl)), ?_⟩
  · rw [mem_image_div_iff (α := 1 / 2) (by norm_num) sharedGrid (1 / 4), mem_sharedGrid]
    norm_num
  · rw [mem_sharedGrid]
    norm_num

/-! ## Matched grids, ties, nonattainment and empty domains -/

/-- **Matched grid.** Over the image grid the unique optimal L2 value is the image `1/2` of
the unique optimal decay value `1/4`. -/
theorem matched_grid_transport :
    l2Minimizers toOne (1 / 2) zeroField initialOne ((fun lam => lam / (1 / 2)) '' sharedGrid) =
      {1 / 2} := by
  rw [l2Minimizers_image_div toOne (1 / 2) (by norm_num) zeroField initialOne,
    toOne_decayMinimizers_shared, Set.image_singleton]
  norm_num

theorem toHalf_decayMinimizers_tie (α : ℝ) :
    decayMinimizers toHalf α zeroField initialOne {1 / 4, 3 / 4} = {1 / 4, 3 / 4} := by
  ext lam
  rw [mem_decayMinimizers_iff]
  constructor
  · exact fun h => h.1
  · intro hlam
    refine ⟨hlam, fun j hj => ?_⟩
    rw [toHalf_decay, toHalf_decay]
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hlam
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hlam with rfl | rfl <;> rcases hj with rfl | rfl <;> norm_num

/-- **Ties are retained.** Both declared decay values tie, and both transported L2 values tie. -/
theorem tie_transport :
    l2Minimizers toHalf (1 / 2) zeroField initialOne
        ((fun lam => lam / (1 / 2)) '' {1 / 4, 3 / 4}) = {1 / 2, 3 / 2} := by
  rw [l2Minimizers_image_div toHalf (1 / 2) (by norm_num) zeroField initialOne,
    toHalf_decayMinimizers_tie, Set.image_pair]
  norm_num

theorem tie_count :
    (l2Minimizers toHalf (1 / 2) zeroField initialOne
        ((fun lam => lam / (1 / 2)) '' {1 / 4, 3 / 4})).encard = 2 := by
  rw [l2Minimizers_encard toHalf (1 / 2) (by norm_num) zeroField initialOne,
    toHalf_decayMinimizers_tie, Set.encard_pair (x := (1 / 4 : ℝ)) (y := 3 / 4) (by norm_num)]

/-- **Nonattainment.** Over the positive decay values the infimum `0` of `toOne` is not
attained, so no optimal decay value exists; the transported L2 set is empty as well. -/
theorem toOne_positive_nonattainment :
    decayMinimizers toOne (1 / 2) zeroField initialOne (Set.Ioi 0) = ∅ ∧
      l2Minimizers toOne (1 / 2) zeroField initialOne
        ((fun lam => lam / (1 / 2)) '' Set.Ioi 0) = ∅ := by
  have hD : decayMinimizers toOne (1 / 2) zeroField initialOne (Set.Ioi 0) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro lam hlam
    obtain ⟨hpos, hmin⟩ := mem_decayMinimizers_iff.mp hlam
    have hpos' : 0 < lam := Set.mem_Ioi.mp hpos
    have h := hmin (lam / 2) (Set.mem_Ioi.mpr (half_pos hpos'))
    rw [toOne_decay, toOne_decay] at h
    nlinarith [mul_pos hpos' hpos']
  exact ⟨hD, (l2Minimizers_eq_empty_iff toOne (1 / 2) (by norm_num) zeroField initialOne
    (Set.Ioi 0)).mpr hD⟩

theorem empty_domain (criterion : (ℕ → Vec 1) → ℝ) :
    decayMinimizers criterion (1 / 2) zeroField initialOne ∅ = ∅ ∧
      l2Minimizers criterion (1 / 2) zeroField initialOne ((fun lam => lam / (1 / 2)) '' ∅) =
        ∅ :=
  ⟨decayMinimizers_empty criterion (1 / 2) zeroField initialOne,
    l2Minimizers_image_empty criterion (1 / 2) zeroField initialOne⟩

/-! ## Dependence on the learning rate (TeX line 249) -/

/-- **The decay optimum can depend on the learning rate.** With the supplied field `θ ↦ θ`,
the value `1/4` is an optimal decay value over all reals at `α = 1/2` but not at `α = 1/4`,
where `1/2` is optimal. An `α`-independent optimal decay value is therefore a property of
particular run families, not a consequence of Proposition 1. -/
theorem decay_optimum_depends_on_rate :
    (1 / 4 : ℝ) ∈ decayMinimizers toQuarter (1 / 2) identityField initialOne Set.univ ∧
      (1 / 4 : ℝ) ∉ decayMinimizers toQuarter (1 / 4) identityField initialOne Set.univ ∧
      (1 / 2 : ℝ) ∈ decayMinimizers toQuarter (1 / 4) identityField initialOne Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_decayMinimizers_iff]
    refine ⟨Set.mem_univ _, fun j _ => ?_⟩
    rw [toQuarter_identity_decay, toQuarter_identity_decay]
    nlinarith [sq_nonneg (3 / 4 - j - 1 / 2)]
  · rw [mem_decayMinimizers_iff]
    rintro ⟨-, hmin⟩
    have h := hmin (1 / 2) (Set.mem_univ _)
    rw [toQuarter_identity_decay, toQuarter_identity_decay] at h
    norm_num at h
  · rw [mem_decayMinimizers_iff]
    refine ⟨Set.mem_univ _, fun j _ => ?_⟩
    rw [toQuarter_identity_decay, toQuarter_identity_decay]
    nlinarith [sq_nonneg (3 / 4 - j - 1 / 4)]

/-- With the zero field the Eq. (1) run itself does not depend on the learning rate, so the
premise of TeX line 249 can hold for this run family without being assumed. -/
theorem zero_decayRun_rate_free (α α' lam : ℝ) (initial : Vec 1) :
    decayRun α lam zeroField initial = decayRun α' lam zeroField initial := by
  funext t
  unfold decayRun
  apply trajectory_congr
  intro k θ
  funext i
  simp [sgdWD, zeroField]

/-- **TeX line 249 when its premise holds.** With the zero field the decay optimum over the
shared grid is `{1/4}` at every learning rate. The conditional transport gives the L2 optima
`{(1/4)/(1/2)}` and `{(1/4)/(1/4)}` over the respective matched grids, and they differ. -/
theorem coupled_l2_optimum :
    l2Minimizers toOne (1 / 2) zeroField initialOne ((fun lam => lam / (1 / 2)) '' sharedGrid) =
        {(1 / 4) / (1 / 2)} ∧
      l2Minimizers toOne (1 / 4) zeroField initialOne
          ((fun lam => lam / (1 / 4)) '' sharedGrid) = {(1 / 4) / (1 / 4)} ∧
      (1 / 4 : ℝ) / (1 / 2) ≠ (1 / 4) / (1 / 4) := by
  have h := l2Minimizers_of_rate_independent toOne zeroField initialOne sharedGrid {1 / 4}
    {1 / 2, 1 / 4}
    (fun α hα => by
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hα
      rcases hα with rfl | rfl <;> norm_num)
    (fun α _ => toOne_decayMinimizers_shared α)
  refine ⟨?_, ?_, div_ne_div_of_ne (by norm_num) (by norm_num)⟩
  · rw [h (1 / 2) (by simp), Set.image_singleton]
  · rw [h (1 / 4) (by simp), Set.image_singleton]

/-! ## Differentiation connection -/

/-- The supplied field `θ ↦ θ` is the gradient field of the batch loss
`quadraticPotential (fun _ => 1)`. -/
theorem identityField_hasGradientAt (t : ℕ) (θ : Vec 1) :
    HasGradientAt (quadraticPotential fun _ => 1) (identityField t θ) θ := by
  have h := quadraticPotential_hasFDerivAt (fun _ : Fin 1 => (1 : ℝ)) θ
  have hθ : identityField t θ = fun i => (fun _ : Fin 1 => (1 : ℝ)) i * θ i := by
    funext i
    simp [identityField]
  rw [hθ]
  exact h

/-- Proposition 1 with its differentiation connection along the identity-field decay run:
each step is plain SGD along a gradient of the batch loss regularized by `lam / α`. -/
theorem identity_run_regularized_gradient (α lam : ℝ) (hα : α ≠ 0) (t : ℕ) :
    HasGradientAt
        (fun x => quadraticPotential (fun _ => 1) x + quadraticPotential (fun _ => lam / α) x)
        (identityField t (decayRun α lam identityField initialOne t) +
          fun i => (lam / α) * decayRun α lam identityField initialOne t i)
        (decayRun α lam identityField initialOne t) :=
  (decayRun_step_regularized_gradient (f := fun _ => quadraticPotential fun _ => 1) α lam hα
    identityField initialOne t (identityField_hasGradientAt t _)).1

end AdamW.SGDArgminTransport.Checks
