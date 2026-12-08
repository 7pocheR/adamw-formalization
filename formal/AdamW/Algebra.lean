import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Real update algebra. A supplied vector is not assumed to be a gradient. -/

noncomputable section

namespace AdamW

variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ

def sgdL2 (α μ : ℝ) (θ g : Vec n) : Vec n :=
  fun i => θ i - α * (g i + μ * θ i)

def sgdWD (α lam : ℝ) (θ g : Vec n) : Vec n :=
  fun i => (1 - lam) * θ i - α * g i

theorem sgd_equiv_of_scale (α μ lam : ℝ) (h : α * μ = lam) (θ g : Vec n) :
    sgdL2 α μ θ g = sgdWD α lam θ g := by
  funext i
  simp only [sgdL2, sgdWD]
  rw [← h]
  ring

theorem sgd_l2_equiv (α lam : ℝ) (hα : α ≠ 0) (θ g : Vec n) :
    sgdL2 α (lam / α) θ g = sgdWD α lam θ g := by
  apply sgd_equiv_of_scale
  field_simp

/-- A coordinate slice of a quadratic penalty has the stated derivative. -/
theorem quadratic_hasDerivAt (c x : ℝ) :
    HasDerivAt (fun z : ℝ => c / 2 * z ^ 2) (c * x) x := by
  convert! (hasDerivAt_pow 2 x).const_mul (c / 2) using 1
  norm_num
  ring

theorem regularized_hasDerivAt {f : ℝ → ℝ} {g x : ℝ}
    (hf : HasDerivAt f g x) (c : ℝ) :
    HasDerivAt (fun z => f z + c / 2 * z ^ 2) (g + c * x) x :=
  hf.add (quadratic_hasDerivAt c x)

/-- SGD equality connected to differentiation, for a differentiable scalar loss. -/
theorem sgd_regularized_loss {f : ℝ → ℝ} {g x : ℝ}
    (hf : HasDerivAt f g x) (α lam : ℝ) (hα : α ≠ 0) :
    x - α * deriv (fun z => f z + (lam / α) / 2 * z ^ 2) x =
      (1 - lam) * x - α * g := by
  rw [(regularized_hasDerivAt hf (lam / α)).deriv]
  field_simp
  ring

def preconditionedL2 (α μ : ℝ) (p θ g : Vec n) : Vec n :=
  fun i => θ i - α * p i * (g i + μ * θ i)

def preconditionedWD (α lam : ℝ) (p θ g : Vec n) : Vec n :=
  fun i => (1 - lam) * θ i - α * p i * g i

/-- Universal update equality, not equality along one particular trajectory. -/
theorem preconditioned_equiv_iff (α μ lam : ℝ) (p : Vec n) :
    (∀ θ g, preconditionedL2 α μ p θ g = preconditionedWD α lam p θ g) ↔
      ∀ i, α * μ * p i = lam := by
  constructor
  · intro h i
    have hi := congrFun (h (fun _ => 1) (fun _ => 0)) i
    simp only [preconditionedL2, preconditionedWD] at hi
    nlinarith
  · intro h θ g
    funext i
    simp only [preconditionedL2, preconditionedWD]
    have hi := h i
    calc
      θ i - α * p i * (g i + μ * θ i) =
          (1 - α * μ * p i) * θ i - α * p i * g i := by ring
      _ = (1 - lam) * θ i - α * p i * g i := by rw [hi]

/-- No scalar L2 coefficient reproduces all states of a nonconstant diagonal
preconditioner at nonzero decay. A trajectory may still coincide accidentally. -/
theorem adaptive_inequivalence (α lam : ℝ) (hlam : lam ≠ 0) (p : Vec n)
    (hnonconstant : ∃ i j, p i ≠ p j) :
    ¬ ∃ μ, ∀ θ g, preconditionedL2 α μ p θ g = preconditionedWD α lam p θ g := by
  rintro ⟨μ, h⟩
  have he := (preconditioned_equiv_iff α μ lam p).mp h
  obtain ⟨i, j, hij⟩ := hnonconstant
  have hprod : α * μ ≠ 0 := by
    intro hz
    apply hlam
    have hi := he i
    rw [hz, zero_mul] at hi
    exact hi.symm
  apply hij
  exact mul_left_cancel₀ hprod ((he i).trans (he j).symm)

/-- Degenerate trajectories do not witness all-state inequivalence. -/
theorem zero_state_coincides (α μ lam : ℝ) (p g : Vec n) :
    preconditionedL2 α μ p (fun _ => 0) g =
      preconditionedWD α lam p (fun _ => 0) g := by
  funext i
  simp [preconditionedL2, preconditionedWD]

def fixedScaledL2 (α c : ℝ) (s θ g : Vec n) : Vec n :=
  fun i => θ i - α * (g i + c * s i * θ i) / s i

/-- Appendix A's fixed-preconditioner formula, with c = lambda / alpha. -/
theorem fixed_preconditioner_equiv (α lam : ℝ) (hα : α ≠ 0)
    (s θ g : Vec n) (hs : ∀ i, s i ≠ 0) :
    fixedScaledL2 α (lam / α) s θ g =
      preconditionedWD α lam (fun i => (s i)⁻¹) θ g := by
  funext i
  simp only [fixedScaledL2, preconditionedWD]
  field_simp [hα, hs i]
  ring

theorem weighted_quadratic_hasDerivAt (c s x : ℝ) :
    HasDerivAt (fun z : ℝ => c / 2 * s * z ^ 2) (c * s * x) x := by
  convert! quadratic_hasDerivAt (c * s) x using 1
  funext z
  ring

theorem sqrt_weighted_square (s x : ℝ) (hs : 0 ≤ s) :
    (x * Real.sqrt s) ^ 2 = s * x ^ 2 := by
  rw [mul_pow, Real.sq_sqrt hs]
  ring

/-- Taking Eq. (2)'s extra factor literally disagrees with weight decay. -/
theorem printed_proposition3_counterexample :
    fixedScaledL2 2 ((1 / 2 : ℝ) / 2) (fun _ : Fin 1 => 1)
        (fun _ => 1) (fun _ => 0) ≠
      preconditionedWD 2 1 (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  intro h
  have hi := congrFun h 0
  norm_num [fixedScaledL2, preconditionedWD] at hi

def trajectory {S : Type*} (step : ℕ → S → S) (initial : S) : ℕ → S
  | 0 => initial
  | t + 1 => step t (trajectory step initial t)

theorem trajectory_congr {S : Type*} (a b : ℕ → S → S)
    (h : ∀ t s, a t s = b t s) (initial : S) (t : ℕ) :
    trajectory a initial t = trajectory b initial t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [trajectory, ih, h]

theorem sgd_trajectory_equiv (α lam : ℝ) (hα : α ≠ 0)
    (g : ℕ → Vec n → Vec n) (initial : Vec n) (t : ℕ) :
    trajectory (fun k θ => sgdL2 α (lam / α) θ (g k θ)) initial t =
      trajectory (fun k θ => sgdWD α lam θ (g k θ)) initial t := by
  apply trajectory_congr
  intro k θ
  exact sgd_l2_equiv α lam hα θ (g k θ)

/-- A general linear preconditioner, without a diagonal restriction. -/
def linearL2 (α μ : ℝ) (M : Vec n →ₗ[ℝ] Vec n) (θ g : Vec n) : Vec n :=
  θ - α • M (g + μ • θ)

def linearWD (α lam : ℝ) (M : Vec n →ₗ[ℝ] Vec n) (θ g : Vec n) : Vec n :=
  (1 - lam) • θ - α • M g

/-- The quantifiers in Appendix A require equality at every parameter vector.
The same preconditioner is held fixed in both update maps. -/
theorem general_preconditioner_inequivalence (hn : 0 < n) (α lam : ℝ)
    (hlam : lam ≠ 0) (M : Vec n →ₗ[ℝ] Vec n)
    (hM : ¬ ∃ k : ℝ, M = k • LinearMap.id) :
    ¬ ∃ μ, ∀ θ g, linearL2 α μ M θ g = linearWD α lam M θ g := by
  rintro ⟨μ, h⟩
  have he (θ : Vec n) (i : Fin n) : (α * μ) * M θ i = lam * θ i := by
    have hi := congrFun (h θ 0) i
    simp [linearL2, linearWD, map_smul, smul_eq_mul] at hi
    nlinarith
  have hprod : α * μ ≠ 0 := by
    intro hz
    have hi := he (fun _ => 1) ⟨0, hn⟩
    rw [hz, zero_mul, mul_one] at hi
    exact hlam hi.symm
  apply hM
  refine ⟨lam / (α * μ), ?_⟩
  apply LinearMap.ext
  intro θ
  funext i
  change M θ i = (lam / (α * μ)) * θ i
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hprod).mpr
  nlinarith [he θ i]

open scoped BigOperators

/-- The Euclidean dot product, represented as a continuous linear functional. -/
def dotFunctional (g : Vec n) : Vec n →L[ℝ] ℝ :=
  ∑ i : Fin n, g i • ContinuousLinearMap.proj i

def quadraticPotential (c θ : Vec n) : ℝ :=
  ∑ i : Fin n, c i / 2 * (θ i) ^ 2

/-- A full finite-dimensional Fréchet derivative, not just scalar slices. -/
theorem quadraticPotential_hasFDerivAt (c θ : Vec n) :
    HasFDerivAt (quadraticPotential c)
      (dotFunctional (fun i => c i * θ i)) θ := by
  have hi (i : Fin n) :
      HasFDerivAt (fun x : Vec n => c i / 2 * (x i) ^ 2)
        ((c i * θ i) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) θ := by
    convert! ((hasFDerivAt_apply (𝕜 := ℝ) i θ).pow 2).const_mul (c i / 2) using 1
    ext x
    simp
    ring
  exact HasFDerivAt.fun_sum (fun i _ => hi i)

/-- Gradient coordinates denote the Fréchet derivative through the dot product. -/
def HasGradientAt (f : Vec n → ℝ) (g θ : Vec n) : Prop :=
  HasFDerivAt f (dotFunctional g) θ

theorem dotFunctional_add (a b : Vec n) :
    dotFunctional (a + b) = dotFunctional a + dotFunctional b := by
  simp [dotFunctional, add_smul, Finset.sum_add_distrib]

theorem regularized_hasGradientAt {f : Vec n → ℝ} {g θ : Vec n}
    (hf : HasGradientAt f g θ) (c : Vec n) :
    HasGradientAt (fun x => f x + quadraticPotential c x)
      (g + fun i => c i * θ i) θ := by
  unfold HasGradientAt
  rw [dotFunctional_add]
  exact hf.add (quadraticPotential_hasFDerivAt c θ)

theorem sgd_regularized_vector_loss {f : Vec n → ℝ} {g θ : Vec n}
    (hf : HasGradientAt f g θ) (α lam : ℝ) (hα : α ≠ 0) :
    HasGradientAt (fun x => f x + quadraticPotential (fun _ => lam / α) x)
      (g + fun i => (lam / α) * θ i) θ ∧
    (fun i => θ i - α * (g + fun j => (lam / α) * θ j) i) =
      sgdWD α lam θ g := by
  exact ⟨regularized_hasGradientAt hf _, sgd_l2_equiv α lam hα θ g⟩

end AdamW
