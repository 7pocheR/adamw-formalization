import AdamW.Optimizer

/-! Source-derived real SGD recurrence. No Lua/Torch execution theorem is assumed.
The numeric/vector domain does not decode raw Lua values or model heap aliasing.
Unverified proof-source candidate: kernel acceptance remains pending. -/

noncomputable section

namespace AdamW

variable {n : ℕ}

structure SourceSGDConfig (n : ℕ) where
  learningRate : ℝ
  learningRateDecay : ℝ
  weightDecay : ℝ
  momentum : ℝ
  dampening : ℝ
  decayCurrent : ℝ
  kind : ℝ
  nesterov : Bool
  learningRates : Option (Vec n)
  weightDecays : Option (Vec n)

structure SourceSGDState (n : ℕ) where
  step : ℕ
  param : Vec n
  momentumBuffer : Option (Vec n)

def initialSourceSGDState (θ : Vec n) : SourceSGDState n := ⟨0, θ, none⟩

def sourceSGDInput (c : SourceSGDConfig n) (s : SourceSGDState n) (g : Vec n) :
    Vec n :=
  if c.kind = 0 then
    if c.weightDecay ≠ 0 then fun i => g i + c.weightDecay * s.param i
    else match c.weightDecays with
      | none => g
      | some w => fun i => g i + w i * s.param i
  else g

def sourceSGDBuffer (c : SourceSGDConfig n) (s : SourceSGDState n) (g : Vec n) :
    Option (Vec n) :=
  if c.momentum = 0 then s.momentumBuffer
  else some (match s.momentumBuffer with
    | none => sourceSGDInput c s g
    | some b => fun i => c.momentum * b i + (1 - c.dampening) * sourceSGDInput c s g i)

def sourceSGDDirection (c : SourceSGDConfig n) (s : SourceSGDState n) (g : Vec n) :
    Vec n :=
  if c.momentum = 0 then sourceSGDInput c s g
  else
    let b := (sourceSGDBuffer c s g).getD (fun _ => 0)
    if c.nesterov then fun i => sourceSGDInput c s g i + c.momentum * b i else b

def sourceSGDEffectiveRate (c : SourceSGDConfig n) (s : SourceSGDState n) : ℝ :=
  c.learningRate / (1 + (s.step : ℝ) * c.learningRateDecay)

/-- Successful arithmetic, separated from the assertion in `sourceSGDStep`. -/
def sourceSGDUpdate (c : SourceSGDConfig n) (s : SourceSGDState n) (g : Vec n) :
    SourceSGDState n :=
  let v := sourceSGDDirection c s g
  let z := match c.learningRates with
    | none => v
    | some r => fun i => r i * v i
  ⟨s.step + 1, fun i => s.param i - sourceSGDEffectiveRate c s * z i -
    (if c.kind = 1 then c.decayCurrent * s.param i else 0), sourceSGDBuffer c s g⟩

/-- `none` records invalid Nesterov, not rollback of a native execution. -/
def sourceSGDStep (c : SourceSGDConfig n) (s : SourceSGDState n) (g : Vec n) :
    Option (SourceSGDState n) :=
  if c.nesterov = true ∧ ¬ (0 < c.momentum ∧ c.dampening = 0) then none
  else some (sourceSGDUpdate c s g)

/-- An absent buffer represents initial zero paper momentum. -/
def sourceSGDToPaper (a : ℝ) (s : SourceSGDState n) : MomentumState n :=
  ⟨s.param, fun i => a * s.momentumBuffer.getD (fun _ => 0) i⟩

theorem sourceSGD_initial_paper (a : ℝ) (θ : Vec n) :
    sourceSGDToPaper a (initialSourceSGDState θ) = ⟨θ, fun _ => 0⟩ := by
  simp [sourceSGDToPaper, initialSourceSGDState]

theorem sourceSGD_initial_buffer (c : SourceSGDConfig n) (θ g : Vec n)
    (hμ : c.momentum ≠ 0) :
    sourceSGDBuffer c (initialSourceSGDState θ) g =
      some (sourceSGDInput c (initialSourceSGDState θ) g) := by
  simp [sourceSGDBuffer, initialSourceSGDState, hμ]

theorem sourceSGD_unused_buffer (c : SourceSGDConfig n) (s : SourceSGDState n)
    (g : Vec n) (hμ : c.momentum = 0) :
    (sourceSGDUpdate c s g).momentumBuffer = s.momentumBuffer := by
  simp [sourceSGDUpdate, sourceSGDBuffer, hμ]

theorem sourceSGD_step_of_not_nesterov (c : SourceSGDConfig n) (s : SourceSGDState n)
    (g : Vec n) (h : c.nesterov = false) :
    sourceSGDStep c s g = some (sourceSGDUpdate c s g) := by
  simp [sourceSGDStep, h]

theorem sourceSGD_failure_iff (c : SourceSGDConfig n) (s : SourceSGDState n) (g : Vec n) :
    sourceSGDStep c s g = none ↔
      c.nesterov = true ∧ ¬ (0 < c.momentum ∧ c.dampening = 0) := by
  simp [sourceSGDStep]

theorem sourceSGD_counter (c : SourceSGDConfig n) (s : SourceSGDState n) (g : Vec n) :
    (sourceSGDUpdate c s g).step = s.step + 1 := rfl

theorem sourceSGD_denominator_pos (c : SourceSGDConfig n) (s : SourceSGDState n)
    (h : 0 ≤ c.learningRateDecay) : 0 < 1 + (s.step : ℝ) * c.learningRateDecay := by
  positivity

theorem sourceSGD_effective_rate_pos (c : SourceSGDConfig n) (s : SourceSGDState n)
    (hlr : 0 < c.learningRate) (hlrd : 0 ≤ c.learningRateDecay) :
    0 < sourceSGDEffectiveRate c s :=
  div_pos hlr (sourceSGD_denominator_pos c s hlrd)

theorem sourceSGD_input_scalar (c : SourceSGDConfig n) (s : SourceSGDState n)
    (g : Vec n) (hk : c.kind = 0) (hv : c.weightDecays = none) :
    sourceSGDInput c s g = fun i => g i + c.weightDecay * s.param i := by
  by_cases h : c.weightDecay = 0 <;> simp [sourceSGDInput, hk, hv, h]

theorem sourceSGD_input_other (c : SourceSGDConfig n) (s : SourceSGDState n)
    (g : Vec n) (hk : c.kind ≠ 0) : sourceSGDInput c s g = g := by
  simp [sourceSGDInput, hk]

theorem sourceSGD_scaled_buffer (c : SourceSGDConfig n) (s : SourceSGDState n)
    (g : Vec n) (a : ℝ) (hμ : c.momentum ≠ 0) (hd : c.dampening = 0) (i : Fin n) :
    a * (sourceSGDBuffer c s g).getD (fun _ => 0) i =
      c.momentum * (a * s.momentumBuffer.getD (fun _ => 0) i) +
        a * sourceSGDInput c s g i := by
  cases hb : s.momentumBuffer <;> simp [sourceSGDBuffer, hμ, hb, hd] <;> ring

private theorem sourceSGD_momentumState_ext {s t : MomentumState n}
    (hparam : s.param = t.param) (hmomentum : s.momentum = t.momentum) : s = t := by
  cases s
  cases t
  cases hparam
  cases hmomentum
  rfl

/-- Common parameter/input and both coefficient matches are explicit hypotheses. -/
theorem sourceSGD_constant_rate_paper
    (c : SourceSGDConfig n) (s : SourceSGDState n) (p : MomentumState n)
    (g gp : Vec n) (a α lam η : ℝ) (decoupled : Bool)
    (hμ : c.momentum ≠ 0) (hd : c.dampening = 0) (hn : c.nesterov = false)
    (hv : c.learningRates = none) (ha : sourceSGDEffectiveRate c s = a)
    (hp : η * α = a) (hθ : s.param = p.param)
    (hu : sourceSGDInput c s g =
      if decoupled then gp else fun i => gp i + lam * p.param i)
    (hdec : (if c.kind = 1 then c.decayCurrent else 0) =
      if decoupled then η * lam else 0)
    (hm : p.momentum = (sourceSGDToPaper a s).momentum) :
    sourceSGDStep c s g = some (sourceSGDUpdate c s g) ∧
    sourceSGDToPaper a (sourceSGDUpdate c s g) =
      paperMomentumStep α c.momentum lam η decoupled p gp := by
  refine ⟨sourceSGD_step_of_not_nesterov c s g hn, ?_⟩
  have hb (i : Fin n) := sourceSGD_scaled_buffer c s g a hμ hd i
  have hmi (i : Fin n) :
      a * (sourceSGDBuffer c s g).getD (fun _ => 0) i =
      (paperMomentumStep α c.momentum lam η decoupled p gp).momentum i := by
    rw [hb]
    simp only [paperMomentumStep, hp, hm, sourceSGDToPaper, hu]
  have hdi (i : Fin n) :
      (if c.kind = 1 then c.decayCurrent * s.param i else 0) =
      (if decoupled then η * lam * p.param i else 0) := by
    have hx := congrArg (fun r : ℝ => r * p.param i) hdec
    simpa only [ite_mul, zero_mul, hθ] using hx
  have hparam : (sourceSGDUpdate c s g).param =
      (paperMomentumStep α c.momentum lam η decoupled p gp).param := by
    funext i
    calc
      (sourceSGDUpdate c s g).param i =
          s.param i - a * (sourceSGDBuffer c s g).getD (fun _ => 0) i -
            (if c.kind = 1 then c.decayCurrent * s.param i else 0) := by
        simp only [sourceSGDUpdate, hv, sourceSGDDirection, if_neg hμ, hn,
          Bool.false_eq_true, ↓reduceIte, ha]
      _ = p.param i -
          (paperMomentumStep α c.momentum lam η decoupled p gp).momentum i -
            (if decoupled then η * lam * p.param i else 0) :=
        congrArg₂ (fun x y : ℝ => x - y)
          (congrArg₂ (fun x y : ℝ => x - y) (congrFun hθ i) (hmi i))
          (hdi i)
      _ = (paperMomentumStep α c.momentum lam η decoupled p gp).param i := rfl
  apply sourceSGD_momentumState_ext
  · change (sourceSGDUpdate c s g).param =
      (paperMomentumStep α c.momentum lam η decoupled p gp).param
    exact hparam
  · funext i
    change a * (sourceSGDBuffer c s g).getD (fun _ => 0) i =
      (paperMomentumStep α c.momentum lam η decoupled p gp).momentum i
    exact hmi i

/-- Exact discrepancy, including prior discrepancy and potentially unequal inputs. -/
theorem sourceSGD_rate_discrepancy (μ aPrev a : ℝ) (b m u v : Vec n) (i : Fin n) :
    a * (μ * b i + u i) - (μ * m i + a * v i) =
      μ * (aPrev * b i - m i) + μ * (a - aPrev) * b i + a * (u i - v i) := by
  ring

theorem sourceSGD_common_input_discrepancy (μ aPrev a : ℝ) (b m u : Vec n) (i : Fin n) :
    a * (μ * b i + u i) - (μ * m i + a * u i) =
      μ * (aPrev * b i - m i) + μ * (a - aPrev) * b i := by
  ring

/-! Finite iteration uses the existing arithmetic update and Option-valued step.
The total arithmetic states have an explicit success theorem, not a success premise. -/

def sourceSGDStates (c : ℕ → SourceSGDConfig n) (G : ℕ → Vec n → Vec n)
    (θ : Vec n) : ℕ → SourceSGDState n :=
  trajectory (fun t s => sourceSGDUpdate (c t) s (G t s.param))
    (initialSourceSGDState θ)

def sourceSGDRun (c : ℕ → SourceSGDConfig n) (G : ℕ → Vec n → Vec n)
    (θ : Vec n) : ℕ → Option (SourceSGDState n) :=
  trajectory (fun t os => os.bind (fun s => sourceSGDStep (c t) s (G t s.param)))
    (some (initialSourceSGDState θ))

def paperSGDRun (α μ lam : ℝ) (η : ℕ → ℝ) (decoupled : Bool)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) : ℕ → MomentumState n :=
  trajectory (fun t p => paperMomentumStep α μ lam (η t) decoupled p (G t p.param))
    ⟨θ, fun _ => 0⟩

theorem sourceSGDStates_zero (c : ℕ → SourceSGDConfig n) (G : ℕ → Vec n → Vec n)
    (θ : Vec n) : sourceSGDStates c G θ 0 = initialSourceSGDState θ := rfl

theorem sourceSGDStates_succ (c : ℕ → SourceSGDConfig n) (G : ℕ → Vec n → Vec n)
    (θ : Vec n) (t : ℕ) : sourceSGDStates c G θ (t + 1) =
      sourceSGDUpdate (c t) (sourceSGDStates c G θ t)
        (G t (sourceSGDStates c G θ t).param) := rfl

theorem paperSGDRun_succ (α μ lam : ℝ) (η : ℕ → ℝ) (decoupled : Bool)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (t : ℕ) :
    paperSGDRun α μ lam η decoupled G θ (t + 1) =
      paperMomentumStep α μ lam (η t) decoupled
        (paperSGDRun α μ lam η decoupled G θ t)
        (G t (paperSGDRun α μ lam η decoupled G θ t).param) := rfl

theorem sourceSGDStates_counter (c : ℕ → SourceSGDConfig n)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (t : ℕ) :
    (sourceSGDStates c G θ t).step = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [sourceSGDStates_succ, sourceSGD_counter, ih]

theorem sourceSGDRun_success (c : ℕ → SourceSGDConfig n) (G : ℕ → Vec n → Vec n)
    (θ : Vec n) (hn : ∀ t, (c t).nesterov = false) (t : ℕ) :
    sourceSGDRun c G θ t = some (sourceSGDStates c G θ t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (sourceSGDRun c G θ t).bind
      (fun s => sourceSGDStep (c t) s (G t s.param)) = _
    rw [ih]
    exact sourceSGD_step_of_not_nesterov (c t) _ _ (hn t)

/-- Explicit scalar configuration, not a decoder or a source-default constructor. -/
def sourceSGDScalarConfig (a μ w δ : ℝ) (decoupled : Bool) : SourceSGDConfig n :=
  ⟨a, 0, w, μ, 0, δ, if decoupled then 1 else 0, false, none, none⟩

theorem sourceSGDScalarConfig_rate (a μ w δ : ℝ) (d : Bool) (s : SourceSGDState n) :
    sourceSGDEffectiveRate (sourceSGDScalarConfig a μ w δ d) s = a := by
  simp [sourceSGDEffectiveRate, sourceSGDScalarConfig]

theorem sourceSGD_input_from_config (c : SourceSGDConfig n) (s : SourceSGDState n)
    (g : Vec n) (lam : ℝ) (d : Bool)
    (hk : c.kind = if d then 1 else 0) (hw : c.weightDecay = lam)
    (hv : c.weightDecays = none) :
    sourceSGDInput c s g = if d then g else fun i => g i + lam * s.param i := by
  cases d with
  | false =>
    have hk0 : c.kind = 0 := by simpa using hk
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sourceSGD_input_scalar c s g hk0 hv, hw]
  | true =>
    have hk1 : c.kind = 1 := by simpa using hk
    simp [sourceSGDInput, hk1]

/-- Kind one ignores both scalar and individual penalty fields. -/
theorem sourceSGD_input_from_branch_config (c : SourceSGDConfig n)
    (s : SourceSGDState n) (g : Vec n) (lam : ℝ) (d : Bool)
    (hk : c.kind = if d then 1 else 0)
    (hw : d = false → c.weightDecay = lam)
    (hv : d = false → c.weightDecays = none) :
    sourceSGDInput c s g = if d then g else fun i => g i + lam * s.param i := by
  cases d with
  | false =>
    exact sourceSGD_input_from_config c s g lam false hk (hw rfl) (hv rfl)
  | true =>
    have hk1 : c.kind = 1 := by simpa using hk
    simp [sourceSGDInput, hk1]

/-- The configuration hypotheses, rather than intermediate state equalities,
derive the finite invariant from an absent buffer and zero paper momentum.
Penalty fields are restricted only in the coupled branch. -/
theorem sourceSGD_finite_constant_effective_rate_of_config
    (c : ℕ → SourceSGDConfig n) (G : ℕ → Vec n → Vec n) (θ : Vec n)
    (a α μ lam : ℝ) (η : ℕ → ℝ) (d : Bool)
    (hμ : μ ≠ 0) (hm : ∀ t, (c t).momentum = μ)
    (hd : ∀ t, (c t).dampening = 0) (hn : ∀ t, (c t).nesterov = false)
    (hr : ∀ t, (c t).learningRates = none)
    (hwv : ∀ t, d = false → (c t).weightDecays = none)
    (hk : ∀ t, (c t).kind = if d then 1 else 0)
    (hw : ∀ t, d = false → (c t).weightDecay = lam)
    (hc : ∀ t, d = true → (c t).decayCurrent = η t * lam)
    (ha : ∀ t, (c t).learningRate / (1 + (t : ℝ) * (c t).learningRateDecay) = a)
    (hp : ∀ t, η t * α = a) (t : ℕ) :
    sourceSGDRun c G θ t = some (sourceSGDStates c G θ t) ∧
    sourceSGDToPaper a (sourceSGDStates c G θ t) = paperSGDRun α μ lam η d G θ t := by
  refine ⟨sourceSGDRun_success c G θ hn t, ?_⟩
  induction t with
  | zero => exact sourceSGD_initial_paper a θ
  | succ t ih =>
    let s := sourceSGDStates c G θ t
    let p := paperSGDRun α μ lam η d G θ t
    have hθ : s.param = p.param := congrArg MomentumState.param ih
    have hmomentum : p.momentum = (sourceSGDToPaper a s).momentum :=
      (congrArg MomentumState.momentum ih).symm
    have hrate : sourceSGDEffectiveRate (c t) s = a := by
      simpa only [sourceSGDEffectiveRate, s, sourceSGDStates_counter] using ha t
    have hinput : sourceSGDInput (c t) s (G t s.param) =
        if d then G t p.param else fun i => G t p.param i + lam * p.param i := by
      rw [sourceSGD_input_from_branch_config (c t) s _ lam d (hk t) (hw t) (hwv t), hθ]
    have hdecay : (if (c t).kind = 1 then (c t).decayCurrent else 0) =
        if d then η t * lam else 0 := by
      cases d with
      | false => simp [hk t]
      | true => simp [hk t, hc t rfl]
    have hstep := (sourceSGD_constant_rate_paper (c t) s p
      (G t s.param) (G t p.param) a α lam (η t) d
      (by simpa only [hm t] using hμ) (hd t) (hn t) (hr t) hrate (hp t)
      hθ hinput hdecay hmomentum).2
    simpa only [sourceSGDStates_succ, paperSGDRun_succ, hm t, s, p] using hstep

/-- The original stronger configuration contract remains a corollary. -/
theorem sourceSGD_finite_constant_effective_rate
    (c : ℕ → SourceSGDConfig n) (G : ℕ → Vec n → Vec n) (θ : Vec n)
    (a α μ lam : ℝ) (η : ℕ → ℝ) (d : Bool)
    (hμ : μ ≠ 0) (hm : ∀ t, (c t).momentum = μ)
    (hd : ∀ t, (c t).dampening = 0) (hn : ∀ t, (c t).nesterov = false)
    (hr : ∀ t, (c t).learningRates = none) (hwv : ∀ t, (c t).weightDecays = none)
    (hk : ∀ t, (c t).kind = if d then 1 else 0)
    (hw : ∀ t, (c t).weightDecay = lam)
    (hc : ∀ t, d = true → (c t).decayCurrent = η t * lam)
    (ha : ∀ t, (c t).learningRate / (1 + (t : ℝ) * (c t).learningRateDecay) = a)
    (hp : ∀ t, η t * α = a) (t : ℕ) :
    sourceSGDRun c G θ t = some (sourceSGDStates c G θ t) ∧
    sourceSGDToPaper a (sourceSGDStates c G θ t) = paperSGDRun α μ lam η d G θ t := by
  exact sourceSGD_finite_constant_effective_rate_of_config c G θ a α μ lam η d
    hμ hm hd hn hr (fun k _ => hwv k) hk (fun k _ => hw k) hc ha hp t

theorem sourceSGD_finite_scalar_constant_rate (a α μ lam : ℝ) (η : ℕ → ℝ)
    (d : Bool) (G : ℕ → Vec n → Vec n) (θ : Vec n)
    (hμ : μ ≠ 0) (hp : ∀ t, η t * α = a) (t : ℕ) :
    let c := fun k => sourceSGDScalarConfig (n := n) a μ lam (η k * lam) d
    sourceSGDRun c G θ t = some (sourceSGDStates c G θ t) ∧
    sourceSGDToPaper a (sourceSGDStates c G θ t) = paperSGDRun α μ lam η d G θ t := by
  dsimp only
  apply sourceSGD_finite_constant_effective_rate
    (hμ := hμ) (hp := hp)
  all_goals simp [sourceSGDScalarConfig]

/-! Zero momentum uses parameter equality, not a false buffer invariant. -/

theorem sourceSGD_zero_momentum_l2 (c : SourceSGDConfig n) (s : SourceSGDState n)
    (g : Vec n) (hμ : c.momentum = 0) (hk : c.kind = 0)
    (hr : c.learningRates = none) (hw : c.weightDecays = none) :
    (sourceSGDUpdate c s g).param = sgdL2 (sourceSGDEffectiveRate c s) c.weightDecay s.param g ∧
    (sourceSGDUpdate c s g).momentumBuffer = s.momentumBuffer := by
  refine ⟨?_, sourceSGD_unused_buffer c s g hμ⟩
  funext i
  simp [sourceSGDUpdate, sourceSGDDirection, hμ, hr, hk,
    sourceSGD_input_scalar c s g hk hw, sgdL2]

theorem sourceSGD_zero_momentum_wd (c : SourceSGDConfig n) (s : SourceSGDState n)
    (g : Vec n) (hμ : c.momentum = 0) (hk : c.kind = 1)
    (hr : c.learningRates = none) :
    (sourceSGDUpdate c s g).param = sgdWD (sourceSGDEffectiveRate c s) c.decayCurrent s.param g ∧
    (sourceSGDUpdate c s g).momentumBuffer = s.momentumBuffer := by
  refine ⟨?_, sourceSGD_unused_buffer c s g hμ⟩
  funext i
  simp only [sourceSGDUpdate, hr, sourceSGDDirection, hμ, if_pos rfl,
    sourceSGDInput, hk, one_ne_zero, ↓reduceIte, sgdWD]
  ring

theorem sourceSGD_zero_momentum_paper_sgd (c : SourceSGDConfig n)
    (s : SourceSGDState n) (p : MomentumState n) (g : Vec n) (α lam η : ℝ)
    (hμ : c.momentum = 0) (hk : c.kind = 0) (hr : c.learningRates = none)
    (hwv : c.weightDecays = none) (hw : c.weightDecay = lam)
    (ha : sourceSGDEffectiveRate c s = η * α) (hθ : s.param = p.param) :
    (sourceSGDUpdate c s g).param = (paperSGDStep α 0 lam η p g).param ∧
    (sourceSGDUpdate c s g).momentumBuffer = s.momentumBuffer := by
  obtain ⟨h, hb⟩ := sourceSGD_zero_momentum_l2 c s g hμ hk hr hwv
  refine ⟨?_, hb⟩
  rw [h, ha, hw, hθ, paper_sgd_no_momentum]

theorem sourceSGD_zero_momentum_paper_sgdw (c : SourceSGDConfig n)
    (s : SourceSGDState n) (p : MomentumState n) (g : Vec n) (α lam η : ℝ)
    (hμ : c.momentum = 0) (hk : c.kind = 1) (hr : c.learningRates = none)
    (hc : c.decayCurrent = η * lam)
    (ha : sourceSGDEffectiveRate c s = η * α) (hθ : s.param = p.param) :
    (sourceSGDUpdate c s g).param = (paperSGDWStep α 0 lam η p g).param ∧
    (sourceSGDUpdate c s g).momentumBuffer = s.momentumBuffer := by
  obtain ⟨h, hb⟩ := sourceSGD_zero_momentum_wd c s g hμ hk hr
  refine ⟨?_, hb⟩
  rw [h, ha, hc, hθ, paper_sgdw_no_momentum]

theorem sourceSGD_zero_momentum_scaled_decay (a w δ : ℝ)
    (s : SourceSGDState n) (g : Vec n) (h : a * w = δ) :
    (sourceSGDUpdate (sourceSGDScalarConfig a 0 w 0 false) s g).param =
      (sourceSGDUpdate (sourceSGDScalarConfig a 0 w δ true) s g).param := by
  calc
    (sourceSGDUpdate (sourceSGDScalarConfig a 0 w 0 false) s g).param =
        sgdL2 (sourceSGDEffectiveRate (sourceSGDScalarConfig a 0 w 0 false) s)
          w s.param g :=
      (sourceSGD_zero_momentum_l2
        (sourceSGDScalarConfig (n := n) a 0 w 0 false) s g rfl rfl rfl rfl).1
    _ = sgdL2 a w s.param g := by
      rw [sourceSGDScalarConfig_rate a 0 w 0 false s]
    _ = sgdWD a δ s.param g := sgd_equiv_of_scale a w δ h s.param g
    _ = sgdWD (sourceSGDEffectiveRate (sourceSGDScalarConfig a 0 w δ true) s)
        δ s.param g := by
      rw [sourceSGDScalarConfig_rate a 0 w δ true s]
    _ = (sourceSGDUpdate (sourceSGDScalarConfig a 0 w δ true) s g).param :=
      (sourceSGD_zero_momentum_wd
        (sourceSGDScalarConfig (n := n) a 0 w δ true) s g rfl rfl rfl).1.symm

/-! Changing-rate comparison of actual finite states with matched fixed momentum
coefficients. The two evaluations of G remain separate after their parameter
arguments differ. -/

def sourceSGDBufferValue (s : SourceSGDState n) : Vec n :=
  s.momentumBuffer.getD (fun _ => 0)

def sourceSGDDecay (c : SourceSGDConfig n) : ℝ :=
  if c.kind = 1 then c.decayCurrent else 0

def sourceSGDPreviousRate (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => a t

def sourceSGDMomentumDiscrepancy (c : ℕ → SourceSGDConfig n)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (a : ℕ → ℝ)
    (α μ lam : ℝ) (η : ℕ → ℝ) (d : Bool) (t : ℕ) : Vec n :=
  fun i => sourceSGDPreviousRate a t * sourceSGDBufferValue (sourceSGDStates c G θ t) i -
    (paperSGDRun α μ lam η d G θ t).momentum i

def sourceSGDParameterDiscrepancy (c : ℕ → SourceSGDConfig n)
    (G : ℕ → Vec n → Vec n) (θ : Vec n)
    (α μ lam : ℝ) (η : ℕ → ℝ) (d : Bool) (t : ℕ) : Vec n :=
  fun i => (sourceSGDStates c G θ t).param i - (paperSGDRun α μ lam η d G θ t).param i

/-- Rate-change and input-difference terms; neither is discarded. -/
def sourceSGDMomentumForcing (c : ℕ → SourceSGDConfig n)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (a : ℕ → ℝ)
    (α μ lam : ℝ) (η : ℕ → ℝ) (d : Bool) (t : ℕ) : Vec n :=
  let s := sourceSGDStates c G θ t
  let p := paperSGDRun α μ lam η d G θ t
  let u := sourceSGDInput (c t) s (G t s.param)
  let v := if d then G t p.param else fun i => G t p.param i + lam * p.param i
  fun i => μ * (a t - sourceSGDPreviousRate a t) * sourceSGDBufferValue s i +
    a t * (u i - v i)

/-- Includes unequal separate-decay coefficients evaluated on the old paper parameter. -/
def sourceSGDParameterForcing (c : ℕ → SourceSGDConfig n)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (a : ℕ → ℝ)
    (α μ lam : ℝ) (η : ℕ → ℝ) (d : Bool) (t : ℕ) : Vec n :=
  fun i => -sourceSGDMomentumDiscrepancy c G θ a α μ lam η d (t + 1) i +
    ((if d then η t * lam else 0) - sourceSGDDecay (c t)) *
      (paperSGDRun α μ lam η d G θ t).param i

theorem sourceSGD_buffer_recurrence (c : SourceSGDConfig n) (s : SourceSGDState n)
    (g : Vec n) (hμ : c.momentum ≠ 0) (hd : c.dampening = 0) (i : Fin n) :
    sourceSGDBufferValue (sourceSGDUpdate c s g) i =
      c.momentum * sourceSGDBufferValue s i + sourceSGDInput c s g i := by
  simpa only [sourceSGDBufferValue, sourceSGDUpdate, one_mul] using
    sourceSGD_scaled_buffer c s g 1 hμ hd i

theorem sourceSGD_parameter_recurrence (c : SourceSGDConfig n) (s : SourceSGDState n)
    (g : Vec n) (hμ : c.momentum ≠ 0) (hn : c.nesterov = false)
    (hr : c.learningRates = none) (i : Fin n) :
    (sourceSGDUpdate c s g).param i =
      (1 - sourceSGDDecay c) * s.param i -
        sourceSGDEffectiveRate c s * sourceSGDBufferValue (sourceSGDUpdate c s g) i := by
  simp only [sourceSGDUpdate, hr, sourceSGDDirection, if_neg hμ, hn,
    Bool.false_eq_true, ↓reduceIte, sourceSGDBufferValue, sourceSGDDecay]
  split_ifs <;> ring

theorem sourceSGD_iterated_momentum_discrepancy
    (c : ℕ → SourceSGDConfig n) (G : ℕ → Vec n → Vec n) (θ : Vec n)
    (a : ℕ → ℝ) (α μ lam : ℝ) (η : ℕ → ℝ) (d : Bool)
    (hμ : μ ≠ 0) (hm : ∀ t, (c t).momentum = μ)
    (hd : ∀ t, (c t).dampening = 0) (hp : ∀ t, η t * α = a t)
    (t : ℕ) (i : Fin n) :
    sourceSGDMomentumDiscrepancy c G θ a α μ lam η d (t + 1) i =
      μ * sourceSGDMomentumDiscrepancy c G θ a α μ lam η d t i +
        sourceSGDMomentumForcing c G θ a α μ lam η d t i := by
  let s := sourceSGDStates c G θ t
  let p := paperSGDRun α μ lam η d G θ t
  let u := sourceSGDInput (c t) s (G t s.param)
  let v := if d then G t p.param else fun j => G t p.param j + lam * p.param j
  have hb := sourceSGD_buffer_recurrence (c t) s (G t s.param)
    (by simpa only [hm t] using hμ) (hd t) i
  change a t * sourceSGDBufferValue (sourceSGDUpdate (c t) s (G t s.param)) i -
    (μ * p.momentum i + η t * α * v i) = _
  rw [hb, hm t, hp t]
  change a t * (μ * sourceSGDBufferValue s i + u i) -
      (μ * p.momentum i + a t * v i) =
    μ * (sourceSGDPreviousRate a t * sourceSGDBufferValue s i - p.momentum i) +
      (μ * (a t - sourceSGDPreviousRate a t) * sourceSGDBufferValue s i + a t * (u i - v i))
  simpa only [add_assoc] using sourceSGD_rate_discrepancy μ
    (sourceSGDPreviousRate a t) (a t) (sourceSGDBufferValue s) p.momentum u v i

theorem sourceSGD_iterated_parameter_discrepancy
    (c : ℕ → SourceSGDConfig n) (G : ℕ → Vec n → Vec n) (θ : Vec n)
    (a : ℕ → ℝ) (α μ lam : ℝ) (η : ℕ → ℝ) (d : Bool)
    (hμ : μ ≠ 0) (hm : ∀ t, (c t).momentum = μ)
    (hn : ∀ t, (c t).nesterov = false) (hr : ∀ t, (c t).learningRates = none)
    (ha : ∀ t, (c t).learningRate / (1 + (t : ℝ) * (c t).learningRateDecay) = a t)
    (t : ℕ) (i : Fin n) :
    sourceSGDParameterDiscrepancy c G θ α μ lam η d (t + 1) i =
      (1 - sourceSGDDecay (c t)) * sourceSGDParameterDiscrepancy c G θ α μ lam η d t i +
        sourceSGDParameterForcing c G θ a α μ lam η d t i := by
  let s := sourceSGDStates c G θ t
  let p := paperSGDRun α μ lam η d G θ t
  have hparam := sourceSGD_parameter_recurrence (c t) s (G t s.param)
    (by simpa only [hm t] using hμ) (hn t) (hr t) i
  have hrate : sourceSGDEffectiveRate (c t) s = a t := by
    simpa only [sourceSGDEffectiveRate, s, sourceSGDStates_counter] using ha t
  simp only [sourceSGDParameterDiscrepancy, sourceSGDParameterForcing,
    sourceSGDMomentumDiscrepancy, sourceSGDPreviousRate, sourceSGDStates_succ,
    paperSGDRun_succ]
  change (sourceSGDUpdate (c t) s (G t s.param)).param i -
    (paperMomentumStep α μ lam (η t) d p (G t p.param)).param i = _
  rw [hparam, hrate]
  simp only [paperMomentumStep]
  split_ifs <;> ring

/-- Finite affine accumulation, reused for both discrepancies. -/
def sourceSGDAffineAccumulation (factor : ℕ → ℝ) (forcing : ℕ → Vec n) : ℕ → Vec n :=
  trajectory (fun t v i => factor t * v i + forcing t i) (fun _ => 0)

/-- This conclusion includes success of the Option-valued run, not as a premise.
Kinds, regularization coefficients and individual decay vectors may differ from
the paper; their effects remain in the explicit input and decay terms. -/
theorem sourceSGD_finite_discrepancies
    (c : ℕ → SourceSGDConfig n) (G : ℕ → Vec n → Vec n) (θ : Vec n)
    (a : ℕ → ℝ) (α μ lam : ℝ) (η : ℕ → ℝ) (d : Bool)
    (hμ : μ ≠ 0) (hm : ∀ t, (c t).momentum = μ)
    (hd : ∀ t, (c t).dampening = 0) (hn : ∀ t, (c t).nesterov = false)
    (hr : ∀ t, (c t).learningRates = none)
    (ha : ∀ t, (c t).learningRate / (1 + (t : ℝ) * (c t).learningRateDecay) = a t)
    (hp : ∀ t, η t * α = a t) (t : ℕ) :
    sourceSGDRun c G θ t = some (sourceSGDStates c G θ t) ∧
    sourceSGDMomentumDiscrepancy c G θ a α μ lam η d t =
      sourceSGDAffineAccumulation (fun _ => μ)
        (sourceSGDMomentumForcing c G θ a α μ lam η d) t ∧
    sourceSGDParameterDiscrepancy c G θ α μ lam η d t =
      sourceSGDAffineAccumulation (fun k => 1 - sourceSGDDecay (c k))
        (sourceSGDParameterForcing c G θ a α μ lam η d) t := by
  refine ⟨sourceSGDRun_success c G θ hn t, ?_⟩
  induction t with
  | zero =>
    constructor <;> funext i <;>
      simp [sourceSGDMomentumDiscrepancy, sourceSGDParameterDiscrepancy,
        sourceSGDPreviousRate, sourceSGDStates, paperSGDRun,
        sourceSGDAffineAccumulation, trajectory, initialSourceSGDState]
  | succ t ih =>
    constructor
    · funext i
      rw [sourceSGD_iterated_momentum_discrepancy c G θ a α μ lam η d hμ hm hd hp t i,
        ih.1]
      rfl
    · funext i
      rw [sourceSGD_iterated_parameter_discrepancy c G θ a α μ lam η d hμ hm hn hr ha t i,
        ih.2]
      rfl

theorem sourceSGD_equal_decay_parameter_discrepancy
    (c : ℕ → SourceSGDConfig n) (G : ℕ → Vec n → Vec n) (θ : Vec n)
    (a : ℕ → ℝ) (α μ lam : ℝ) (η : ℕ → ℝ) (d : Bool)
    (hμ : μ ≠ 0) (hm : ∀ t, (c t).momentum = μ)
    (hn : ∀ t, (c t).nesterov = false) (hr : ∀ t, (c t).learningRates = none)
    (ha : ∀ t, (c t).learningRate / (1 + (t : ℝ) * (c t).learningRateDecay) = a t)
    (t : ℕ) (hδ : sourceSGDDecay (c t) = if d then η t * lam else 0) (i : Fin n) :
    sourceSGDParameterDiscrepancy c G θ α μ lam η d (t + 1) i =
      (1 - sourceSGDDecay (c t)) * sourceSGDParameterDiscrepancy c G θ α μ lam η d t i -
        sourceSGDMomentumDiscrepancy c G θ a α μ lam η d (t + 1) i := by
  have h := sourceSGD_iterated_parameter_discrepancy c G θ a α μ lam η d
    hμ hm hn hr ha t i
  simpa only [sourceSGDParameterForcing, hδ, sub_self, zero_mul, add_zero, sub_eq_add_neg]
    using h

/-- Resolved configurations suffice; dampening and the unused SGDW penalty fields
are unrestricted. The absent buffer conclusion is derived from initialization. -/
theorem sourceSGD_finite_zero_momentum_of_config
    (c : ℕ → SourceSGDConfig n) (G : ℕ → Vec n → Vec n) (θ : Vec n)
    (α lam : ℝ) (η : ℕ → ℝ) (d : Bool)
    (hm : ∀ t, (c t).momentum = 0) (hn : ∀ t, (c t).nesterov = false)
    (hr : ∀ t, (c t).learningRates = none)
    (hwv : ∀ t, d = false → (c t).weightDecays = none)
    (hk : ∀ t, (c t).kind = if d then 1 else 0)
    (hw : ∀ t, d = false → (c t).weightDecay = lam)
    (hc : ∀ t, d = true → (c t).decayCurrent = η t * lam)
    (ha : ∀ t, (c t).learningRate / (1 + (t : ℝ) * (c t).learningRateDecay) = η t * α)
    (t : ℕ) :
    sourceSGDRun c G θ t = some (sourceSGDStates c G θ t) ∧
    (sourceSGDStates c G θ t).param = (paperSGDRun α 0 lam η d G θ t).param ∧
    (sourceSGDStates c G θ t).momentumBuffer = none := by
  refine ⟨sourceSGDRun_success c G θ hn t, ?_⟩
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    let s := sourceSGDStates c G θ t
    let p := paperSGDRun α 0 lam η d G θ t
    have hθ : s.param = p.param := ih.1
    have hinput : G t s.param = G t p.param := congrArg (G t) hθ
    have hrate : sourceSGDEffectiveRate (c t) s = η t * α := by
      simpa only [sourceSGDEffectiveRate, s, sourceSGDStates_counter] using ha t
    have hparam : (sourceSGDUpdate (c t) s (G t s.param)).param =
        (paperMomentumStep α 0 lam (η t) d p (G t p.param)).param := by
      cases d with
      | false =>
        have hk0 : (c t).kind = 0 := by simpa using hk t
        have h := (sourceSGD_zero_momentum_paper_sgd (c t) s p (G t s.param)
          α lam (η t) (hm t) hk0 (hr t) (hwv t rfl) (hw t rfl) hrate hθ).1
        simpa only [paperSGDStep, hinput] using h
      | true =>
        have hk1 : (c t).kind = 1 := by simpa using hk t
        have h := (sourceSGD_zero_momentum_paper_sgdw (c t) s p (G t s.param)
          α lam (η t) (hm t) hk1 (hr t) (hc t rfl) hrate hθ).1
        simpa only [paperSGDWStep, hinput] using h
    refine ⟨?_, ?_⟩
    · simpa only [sourceSGDStates_succ, paperSGDRun_succ, s, p] using hparam
    · change (sourceSGDUpdate (c t) s (G t s.param)).momentumBuffer = none
      rw [sourceSGD_unused_buffer (c t) s _ (hm t)]
      exact ih.2

/-- Scalar-constructor specialization retaining the original public signature. -/
theorem sourceSGD_finite_zero_momentum (α lam : ℝ) (η : ℕ → ℝ) (d : Bool)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (t : ℕ) :
    let c := fun k => sourceSGDScalarConfig (n := n) (η k * α) 0 lam (η k * lam) d
    sourceSGDRun c G θ t = some (sourceSGDStates c G θ t) ∧
    (sourceSGDStates c G θ t).param = (paperSGDRun α 0 lam η d G θ t).param ∧
    (sourceSGDStates c G θ t).momentumBuffer = none := by
  dsimp only
  exact sourceSGD_finite_zero_momentum_of_config
    (fun k => sourceSGDScalarConfig (n := n) (η k * α) 0 lam (η k * lam) d)
    G θ α lam η d (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro k; simp [sourceSGDScalarConfig]) t

/-! Concrete finite examples are mathematical inputs, not native execution data. -/

def sourceSGDExampleRate (t : ℕ) : ℝ := if t = 0 then 1 else 1 / 2

def sourceSGDExampleInput (t : ℕ) (_θ : Vec 1) : Vec 1 :=
  fun _ => if t = 0 then 1 else 0

def sourceSGDExampleConfig (t : ℕ) : SourceSGDConfig 1 :=
  sourceSGDScalarConfig (sourceSGDExampleRate t) (1 / 2) 0 0 false

theorem sourceSGD_two_call_source :
    (sourceSGDRun sourceSGDExampleConfig sourceSGDExampleInput (fun _ => 0) 2).map
      (fun s => s.param 0) = some (-5 / 4 : ℝ) := by
  norm_num [sourceSGDRun, trajectory, sourceSGDExampleConfig, sourceSGDExampleRate,
    sourceSGDExampleInput, sourceSGDScalarConfig, initialSourceSGDState,
    sourceSGDStep, sourceSGDUpdate, sourceSGDEffectiveRate, sourceSGDDirection,
    sourceSGDBuffer, sourceSGDInput]

theorem sourceSGD_two_call_paper :
    (paperSGDRun 1 (1 / 2) 0 sourceSGDExampleRate false
      sourceSGDExampleInput (fun _ => 0) 2).param 0 = (-3 / 2 : ℝ) := by
  norm_num [paperSGDRun, trajectory, paperMomentumStep, sourceSGDExampleRate,
    sourceSGDExampleInput]

/-- Separation for the same fixed momentum coefficient, not all reparameterizations. -/
theorem sourceSGD_two_call_separation :
    (sourceSGDRun sourceSGDExampleConfig sourceSGDExampleInput (fun _ => 0) 2).map
      (fun s => s.param 0) ≠
    some ((paperSGDRun 1 (1 / 2) 0 sourceSGDExampleRate false
      sourceSGDExampleInput (fun _ => 0) 2).param 0) := by
  rw [sourceSGD_two_call_source, sourceSGD_two_call_paper]
  norm_num

theorem sourceSGD_two_call_momentum_discrepancy :
    sourceSGDMomentumDiscrepancy sourceSGDExampleConfig sourceSGDExampleInput (fun _ => 0)
      sourceSGDExampleRate 1 (1 / 2) 0 sourceSGDExampleRate false 2 0 = (-1 / 4 : ℝ) := by
  norm_num [sourceSGDMomentumDiscrepancy, sourceSGDPreviousRate, sourceSGDBufferValue,
    sourceSGDStates, paperSGDRun, trajectory, paperMomentumStep, sourceSGDExampleConfig,
    sourceSGDExampleRate, sourceSGDExampleInput, sourceSGDScalarConfig,
    initialSourceSGDState, sourceSGDUpdate, sourceSGDEffectiveRate, sourceSGDDirection,
    sourceSGDBuffer, sourceSGDInput]

theorem sourceSGD_two_call_parameter_discrepancy :
    sourceSGDParameterDiscrepancy sourceSGDExampleConfig sourceSGDExampleInput (fun _ => 0)
      1 (1 / 2) 0 sourceSGDExampleRate false 2 0 = (1 / 4 : ℝ) := by
  norm_num [sourceSGDParameterDiscrepancy, sourceSGDStates, paperSGDRun,
    trajectory, paperMomentumStep, sourceSGDExampleConfig, sourceSGDExampleRate,
    sourceSGDExampleInput, sourceSGDScalarConfig, initialSourceSGDState,
    sourceSGDUpdate, sourceSGDEffectiveRate, sourceSGDDirection, sourceSGDBuffer, sourceSGDInput]

/-- A nonconstant state-dependent input with positive regularization, in both kinds. -/
theorem sourceSGD_regularized_constant_example (d : Bool) (t : ℕ) :
    let c := fun _ => sourceSGDScalarConfig (n := 1) 1 (1 / 2) (1 / 4) (1 / 4) d
    let G := fun (k : ℕ) (θ : Vec 1) i => θ i + (k : ℝ) + 1
    sourceSGDRun c G (fun _ => 2) t = some (sourceSGDStates c G (fun _ => 2) t) ∧
    sourceSGDToPaper 1 (sourceSGDStates c G (fun _ => 2) t) =
      paperSGDRun 1 (1 / 2) (1 / 4) (fun _ => 1) d G (fun _ => 2) t := by
  simpa only [one_mul] using sourceSGD_finite_scalar_constant_rate
    (n := 1) 1 1 (1 / 2) (1 / 4) (fun _ => 1) d
    (fun k θ i => θ i + (k : ℝ) + 1) (fun _ => 2)
    (by norm_num) (by intro k; norm_num) t

theorem sourceSGD_regularized_coupled_two_calls :
    (sourceSGDRun
      (fun _ => sourceSGDScalarConfig (n := 1) 1 (1 / 2) (1 / 4) (1 / 4) false)
      (fun k θ i => θ i + (k : ℝ) + 1) (fun _ => 2) 2).map
        (fun s => s.param 0) = some (-27 / 8 : ℝ) := by
  norm_num [sourceSGDRun, trajectory, sourceSGDScalarConfig, initialSourceSGDState,
    sourceSGDStep, sourceSGDUpdate, sourceSGDEffectiveRate, sourceSGDDirection,
    sourceSGDBuffer, sourceSGDInput]

theorem sourceSGD_regularized_decoupled_two_calls :
    (sourceSGDRun
      (fun _ => sourceSGDScalarConfig (n := 1) 1 (1 / 2) (1 / 4) (1 / 4) true)
      (fun k θ i => θ i + (k : ℝ) + 1) (fun _ => 2) 2).map
        (fun s => s.param 0) = some (-25 / 8 : ℝ) := by
  norm_num [sourceSGDRun, trajectory, sourceSGDScalarConfig, initialSourceSGDState,
    sourceSGDStep, sourceSGDUpdate, sourceSGDEffectiveRate, sourceSGDDirection,
    sourceSGDBuffer, sourceSGDInput]

/-- A specified momentum example; Proposition 1's no-momentum update is distinct. -/
theorem sourceSGD_regularized_two_call_separation :
    (sourceSGDRun
      (fun _ => sourceSGDScalarConfig (n := 1) 1 (1 / 2) (1 / 4) (1 / 4) false)
      (fun k θ i => θ i + (k : ℝ) + 1) (fun _ => 2) 2).map
        (fun s => s.param 0) ≠
    (sourceSGDRun
      (fun _ => sourceSGDScalarConfig (n := 1) 1 (1 / 2) (1 / 4) (1 / 4) true)
      (fun k θ i => θ i + (k : ℝ) + 1) (fun _ => 2) 2).map
        (fun s => s.param 0) := by
  rw [sourceSGD_regularized_coupled_two_calls, sourceSGD_regularized_decoupled_two_calls]
  norm_num

theorem sourceSGD_zero_regularization_constant_example (d : Bool) (t : ℕ) :
    let c := fun _ => sourceSGDScalarConfig (n := 1) 1 (1 / 2) 0 0 d
    sourceSGDToPaper 1 (sourceSGDStates c sourceSGDExampleInput (fun _ => 0) t) =
      paperSGDRun 1 (1 / 2) 0 (fun _ => 1) d sourceSGDExampleInput (fun _ => 0) t := by
  simpa only [mul_zero] using
    (sourceSGD_finite_scalar_constant_rate (n := 1) 1 1 (1 / 2) 0 (fun _ => 1)
      d sourceSGDExampleInput (fun _ => 0) (by norm_num) (by intro k; norm_num) t).2

/-- Missing and present buffers differ under dampening, even if the old value is zero. -/
theorem sourceSGD_dampening_initial_vs_present :
    let c := { sourceSGDScalarConfig (n := 1) 1 (1 / 2) 0 0 false with dampening := 1 / 2 }
    sourceSGDDirection c (initialSourceSGDState (fun _ => 0)) (fun _ => 2) 0 = 2 ∧
    sourceSGDDirection c ⟨0, fun _ => 0, some (fun _ => 0)⟩ (fun _ => 2) 0 = 1 := by
  norm_num [sourceSGDScalarConfig, sourceSGDDirection, sourceSGDBuffer,
    sourceSGDInput, initialSourceSGDState]

theorem sourceSGD_unused_buffer_example :
    (sourceSGDStep (sourceSGDScalarConfig (n := 1) 1 0 0 0 false)
      ⟨7, fun _ => 5, some (fun _ => 9)⟩ (fun _ => 2)).map
        (fun s => (s.param 0, s.momentumBuffer.map (fun b => b 0), s.step)) =
      some (3, some 9, 8) := by
  norm_num [sourceSGDStep, sourceSGDScalarConfig, sourceSGDUpdate,
    sourceSGDDirection, sourceSGDBuffer, sourceSGDInput, sourceSGDEffectiveRate]

theorem sourceSGD_nesterov_positive_example :
    let c := { sourceSGDScalarConfig (n := 1) 1 (1 / 2) 0 0 false with nesterov := true }
    (sourceSGDStep c (initialSourceSGDState (fun _ => 0)) (fun _ => 2)).map
      (fun s => s.param 0) = some (-3 : ℝ) := by
  norm_num [sourceSGDStep, sourceSGDScalarConfig, sourceSGDUpdate,
    sourceSGDDirection, sourceSGDBuffer, sourceSGDInput, sourceSGDEffectiveRate,
    initialSourceSGDState]

theorem sourceSGD_nesterov_zero_momentum_rejected (s : SourceSGDState n) (g : Vec n) :
    sourceSGDStep { sourceSGDScalarConfig 1 0 0 0 false with nesterov := true } s g = none := by
  norm_num [sourceSGDStep, sourceSGDScalarConfig]

theorem sourceSGD_nesterov_dampening_rejected (s : SourceSGDState n) (g : Vec n) :
    sourceSGDStep { sourceSGDScalarConfig 1 (1 / 2) 0 0 false with
      nesterov := true, dampening := 1 / 4 } s g = none := by
  norm_num [sourceSGDStep, sourceSGDScalarConfig]

theorem sourceSGD_scalar_decay_precedence_example :
    sourceSGDInput { sourceSGDScalarConfig (n := 1) 1 0 2 0 false with
      weightDecays := some (fun _ => 100) }
      (initialSourceSGDState (fun _ => 3)) (fun _ => 1) 0 = 7 := by
  norm_num [sourceSGDInput, sourceSGDScalarConfig, initialSourceSGDState]

theorem sourceSGD_individual_decay_and_rates_example (i : Fin 2) :
    let c := { sourceSGDScalarConfig (n := 2) 1 0 0 0 false with
      weightDecays := some (fun j => if j = 0 then 2 else 3),
      learningRates := some (fun j => if j = 0 then 4 else 5) }
    (sourceSGDStep c (initialSourceSGDState (fun _ => 2)) (fun _ => 1)).map
      (fun s => s.param i) = some (if i = 0 then -18 else -33) := by
  by_cases h : i = 0 <;>
    norm_num [sourceSGDStep, sourceSGDScalarConfig, sourceSGDUpdate,
      sourceSGDDirection, sourceSGDBuffer, sourceSGDInput, sourceSGDEffectiveRate,
      initialSourceSGDState, h]

theorem sourceSGD_kind_two_example :
    let c := { sourceSGDScalarConfig (n := 1) 1 0 10 20 false with
      kind := 2, weightDecays := some (fun _ => 30) }
    (sourceSGDStep c (initialSourceSGDState (fun _ => 5)) (fun _ => 2)).map
      (fun s => s.param 0) = some (3 : ℝ) := by
  norm_num [sourceSGDStep, sourceSGDScalarConfig, sourceSGDUpdate,
    sourceSGDDirection, sourceSGDBuffer, sourceSGDInput, sourceSGDEffectiveRate,
    initialSourceSGDState]

theorem sourceSGD_old_counter_and_parameter_example :
    let c := { sourceSGDScalarConfig (n := 1) 2 0 99 (1 / 4) true with learningRateDecay := 1 }
    (sourceSGDStep c ⟨1, fun _ => 4, none⟩ (fun _ => 2)).map
      (fun s => (s.param 0, s.step)) = some (1, 2) := by
  norm_num [sourceSGDStep, sourceSGDScalarConfig, sourceSGDUpdate,
    sourceSGDDirection, sourceSGDBuffer, sourceSGDInput, sourceSGDEffectiveRate]

theorem sourceSGD_constant_raw_rate_not_effective :
    let c := { sourceSGDScalarConfig (n := 1) 1 (1 / 2) 0 0 false with learningRateDecay := 1 }
    sourceSGDEffectiveRate c ⟨0, fun _ => 0, none⟩ = 1 ∧
    sourceSGDEffectiveRate c ⟨1, fun _ => 0, none⟩ = 1 / 2 := by
  norm_num [sourceSGDEffectiveRate, sourceSGDScalarConfig]

theorem sourceSGD_initial_discrepancies
    (c : ℕ → SourceSGDConfig n) (G : ℕ → Vec n → Vec n) (θ : Vec n)
    (a : ℕ → ℝ) (α μ lam : ℝ) (η : ℕ → ℝ) (d : Bool) :
    sourceSGDMomentumDiscrepancy c G θ a α μ lam η d 0 = (fun _ => 0) ∧
    sourceSGDParameterDiscrepancy c G θ α μ lam η d 0 = (fun _ => 0) := by
  constructor <;> funext i <;>
    simp [sourceSGDMomentumDiscrepancy, sourceSGDParameterDiscrepancy,
      sourceSGDPreviousRate, sourceSGDStates, paperSGDRun, trajectory, initialSourceSGDState]

theorem sourceSGD_zero_previous_rate_example :
    let a : ℕ → ℝ := fun t => if t = 0 then 0 else 1
    let c := fun t => sourceSGDScalarConfig (n := 1) (a t) (1 / 2) 0 0 false
    (sourceSGDRun c sourceSGDExampleInput (fun _ => 0) 2).map (fun s => s.param 0) =
      some (-1 / 2 : ℝ) ∧
    (paperSGDRun 1 (1 / 2) 0 a false sourceSGDExampleInput (fun _ => 0) 2).param 0 = 0 := by
  norm_num [sourceSGDRun, paperSGDRun, trajectory, paperMomentumStep,
    sourceSGDExampleInput, sourceSGDScalarConfig, initialSourceSGDState,
    sourceSGDStep, sourceSGDUpdate, sourceSGDEffectiveRate, sourceSGDDirection,
    sourceSGDBuffer, sourceSGDInput]

/-- A common state-dependent generator does not imply common coupled inputs later. -/
theorem sourceSGD_diverged_coupled_inputs :
    let c := fun t => sourceSGDScalarConfig (n := 1)
      (sourceSGDExampleRate t) (1 / 2) (1 / 4) 0 false
    let G := fun (_ : ℕ) (θ : Vec 1) i => θ i + 1
    let s := sourceSGDStates c G (fun _ => 0) 2
    let p := paperSGDRun 1 (1 / 2) (1 / 4) sourceSGDExampleRate false G (fun _ => 0) 2
    sourceSGDInput (c 2) s (G 2 s.param) 0 - (G 2 p.param 0 + (1 / 4) * p.param 0) =
      (5 / 16 : ℝ) := by
  norm_num [sourceSGDStates, paperSGDRun, trajectory, paperMomentumStep,
    sourceSGDExampleRate, sourceSGDScalarConfig, initialSourceSGDState,
    sourceSGDUpdate, sourceSGDEffectiveRate, sourceSGDDirection, sourceSGDBuffer, sourceSGDInput]

theorem sourceSGD_unmatched_decay_example :
    let c := fun _ => sourceSGDScalarConfig (n := 1) 1 (1 / 2) (1 / 4) 0 true
    sourceSGDParameterDiscrepancy c (fun _ _ _ => 0) (fun _ => 2)
      1 (1 / 2) (1 / 4) (fun _ => 1) true 1 0 = (1 / 2 : ℝ) := by
  norm_num [sourceSGDParameterDiscrepancy, sourceSGDStates, paperSGDRun,
    trajectory, paperMomentumStep, sourceSGDScalarConfig, initialSourceSGDState,
    sourceSGDUpdate, sourceSGDEffectiveRate, sourceSGDDirection, sourceSGDBuffer, sourceSGDInput]

end AdamW
