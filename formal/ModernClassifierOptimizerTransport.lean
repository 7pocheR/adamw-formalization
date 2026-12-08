import ModernClassifierOptimizerSetup
import ModernClassifierStateTransport
import ModernShakeClassifierChecks

/-!
# Optimizer state across a change of batch size

A chronological run processes full batches of size `B` and a final partial batch of size `B'`. The
accepted `ModernClassifierStateTransport` proves that the classifier's state shape list does not
depend on the positive batch size (`classifierShapes_batch_eq`) and transports the parameter and
buffer pack along that equality (`transport`). The optimizer applications take a state list
`StateList State R (classifierShapes B hB cfg)` whose type is also indexed by the batch size. This
module carries the same optimizer states, at the same positions, to the next batch size, and
derives the facts the chronological application needs.

Contents.

* Equality elimination for state lists, for any carrier and state family (`castStates`, the
  analogue of the library's `TensorPack.cast`): identity, composition and round trip
  (`castStates_rfl`, `castStates_castStates`, `castStates_symm`), and per-position preservation:
  the whole state as a heterogeneous equality (`stateAt_castStates_heq`), every read with a
  shape-independent result as a typed equality (`read_castStates`: rates, decay, `beta1`, `beta2`,
  `epsilon`, momentum, counter, cached powers), and every read with a shape-indexed result as a
  heterogeneous equality (`readShaped_castStates_heq`: moments and momentum buffers).
* Shared stored fields along equal flags and shape lists, for any carrier including binary32
  (`adamShared_castStates`, `adamWShared_castStates`, `momentumShared_castStates`), and, at exact
  reals, the accepted conditions and the AdamW decay invariant (`adamCoherent_castStates`,
  `adamWCoherent_castStates`, `momentumCoherent_castStates`, `adamWDecayInvariant_castStates`).
* At exact reals, the trainable coordinates of equal flags and shape lists (`castCoord`, with
  `castCoord_rfl` and `castCoord_castCoord`) and the paper vector states: transporting the tensors,
  the states and the coordinate equivalence together leaves the vector state unchanged
  (`adamVector_castStates`, `adamWVector_castStates`, `momentumVector_castStates`).
* The classifier. The flags do not depend on the positive batch size
  (`classifierRequiresGrad_batch_eq`, from the accepted component flag equations composed in
  `ModernShakeClassifierChecks.classifierRequiresGrad_eq`; the builder is unchanged and no state
  position is expanded). `transportStates B' hB'` is `castStates` along `classifierShapes_batch_eq`,
  for Adam, AdamW and momentum states alike, with the same identity, composition, round-trip and
  per-position statements. The shared fields, the accepted conditions and the decay invariant at
  the actual flags carry over to `B'` (`adamShared_transportStates` and the others), and so do the
  paper vector states, with the tensors moved by the accepted `transport` and the coordinate
  equivalence by `transportCoord` (`adamVector_transport` and the others).

Not established. No forward value, loss, gradient, observer update or optimizer update at one
batch size is related to any at another. Batch-dependent normalization and sample counts remain
those of the batch actually processed. No random generator, schedule, input batching, epoch
structure, native or PyTorch behavior, or binary32-to-real relation is part of this module.
-/

noncomputable section

namespace ModernClassifierOptimizerTransport

open Spec TorchLean
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierOptimizer ModernClassifierOptimizerCoherence ModernClassifierOptimizerSetup

/-! ### State lists along an equality of shape lists -/

section General

variable {R : Type} [TorchLean.Storage R]
  {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}

/-- A state list read at an equal shape list, by equality elimination: the same states at the same
positions. The analogue of the library's `TensorPack.cast`; no state is rebuilt or decoded. -/
def castStates {ss ss' : List Shape} (h : ss = ss') (states : StateList State R ss) :
    StateList State R ss' :=
  Eq.mp (congrArg (StateList State R) h) states

/-- Identity. -/
@[simp] theorem castStates_rfl {ss : List Shape} (states : StateList State R ss) :
    castStates rfl states = states :=
  rfl

/-- Composition. -/
@[simp] theorem castStates_castStates {ss₁ ss₂ ss₃ : List Shape} (h₁ : ss₁ = ss₂)
    (h₂ : ss₂ = ss₃) (states : StateList State R ss₁) :
    castStates h₂ (castStates h₁ states) = castStates (h₁.trans h₂) states := by
  subst h₁
  subst h₂
  rfl

/-- Round trip. -/
@[simp] theorem castStates_symm {ss ss' : List Shape} (h : ss = ss')
    (states : StateList State R ss) :
    castStates h.symm (castStates h states) = states := by
  subst h
  rfl

/-- Every position keeps its whole state. The two sides have propositionally, not definitionally,
equal types, so the statement is a heterogeneous equality. -/
theorem stateAt_castStates_heq {ss ss' : List Shape} (h : ss = ss')
    (states : StateList State R ss) (i : Fin ss.length) :
    HEq (stateAt (castStates h states) (Fin.cast (congrArg List.length h) i))
      (stateAt states i) := by
  subst h
  exact HEq.rfl

/-- Every read with a shape-independent result is unchanged at every position, as a typed
equality: for the optimizer states, the stored rate, decay, `beta1`, `beta2`, `epsilon`,
momentum, counter and cached powers. -/
theorem read_castStates {X : Type} (read : {s : Shape} → State R s → X) {ss ss' : List Shape}
    (h : ss = ss') (states : StateList State R ss) (i : Fin ss.length) :
    read (stateAt (castStates h states) (Fin.cast (congrArg List.length h) i)) =
      read (stateAt states i) := by
  subst h
  rfl

/-- Every read with a shape-indexed result is unchanged at every position, as a heterogeneous
equality: for the optimizer states, the moments and the momentum buffer. -/
theorem readShaped_castStates_heq {T : Shape → Type} (read : {s : Shape} → State R s → T s)
    {ss ss' : List Shape} (h : ss = ss') (states : StateList State R ss) (i : Fin ss.length) :
    HEq (read (stateAt (castStates h states) (Fin.cast (congrArg List.length h) i)))
      (read (stateAt states i)) := by
  subst h
  exact HEq.rfl

end General

/-! ### Shared stored fields along equal flags and shape lists, in any scalar type -/

section Shared

variable {R : Type} [TorchLean.Storage R] [Context R]

theorem adamShared_castStates (setting : AdamSetting R) (t : ℕ) {flags flags' : Array Bool}
    (hf : flags = flags') {ss ss' : List Shape} (h : ss = ss')
    (states : StateList (AdamFamily R) R ss) (shared : AdamShared setting t flags states) :
    AdamShared setting t flags' (castStates h states) := by
  subst hf
  subst h
  exact shared

theorem adamWShared_castStates (setting : AdamWSetting R) (t : ℕ) {flags flags' : Array Bool}
    (hf : flags = flags') {ss ss' : List Shape} (h : ss = ss')
    (states : StateList (AdamWFamily R) R ss) (shared : AdamWShared setting t flags states) :
    AdamWShared setting t flags' (castStates h states) := by
  subst hf
  subst h
  exact shared

theorem momentumShared_castStates (lr β : R) {flags flags' : Array Bool} (hf : flags = flags')
    {ss ss' : List Shape} (h : ss = ss') (states : StateList Optim.MomentumSGD.State R ss)
    (shared : MomentumShared lr β flags states) :
    MomentumShared lr β flags' (castStates h states) := by
  subst hf
  subst h
  exact shared

end Shared

/-! ### The accepted exact-real conditions along equal flags and shape lists -/

theorem adamCoherent_castStates (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ)
    {flags flags' : Array Bool} (hf : flags = flags') {ss ss' : List Shape} (h : ss = ss')
    (states : StateList (AdamFamily ℝ) ℝ ss) (coherent : AdamCoherent c eta t flags states) :
    AdamCoherent c eta t flags' (castStates h states) := by
  subst hf
  subst h
  exact coherent

theorem adamWCoherent_castStates (c : AdamW.AdamConfig) (eta : ℝ) (t : ℕ)
    {flags flags' : Array Bool} (hf : flags = flags') {ss ss' : List Shape} (h : ss = ss')
    (states : StateList (AdamWFamily ℝ) ℝ ss) (coherent : AdamWCoherent c eta t flags states) :
    AdamWCoherent c eta t flags' (castStates h states) := by
  subst hf
  subst h
  exact coherent

theorem momentumCoherent_castStates (β : ℝ) {flags flags' : Array Bool} (hf : flags = flags')
    {ss ss' : List Shape} (h : ss = ss') (states : StateList Optim.MomentumSGD.State ℝ ss)
    (coherent : MomentumCoherent β flags states) :
    MomentumCoherent β flags' (castStates h states) := by
  subst hf
  subst h
  exact coherent

theorem adamWDecayInvariant_castStates (c : AdamW.AdamConfig) {flags flags' : Array Bool}
    (hf : flags = flags') {ss ss' : List Shape} (h : ss = ss')
    (states : StateList (AdamWFamily ℝ) ℝ ss) (invariant : AdamWDecayInvariant c flags states) :
    AdamWDecayInvariant c flags' (castStates h states) := by
  subst hf
  subst h
  exact invariant

/-! ### The trainable vector along equal flags and shape lists, at exact reals -/

/-- The trainable coordinates of equal flags and shape lists, identified by equality
elimination. -/
def castCoord {flags flags' : Array Bool} {ss ss' : List Shape} (hf : flags = flags')
    (h : ss = ss') {n : ℕ} (e : TrainableCoord flags ss ≃ Fin n) :
    TrainableCoord flags' ss' ≃ Fin n :=
  cast (by subst hf; subst h; rfl) e

@[simp] theorem castCoord_rfl {flags : Array Bool} {ss : List Shape} {n : ℕ}
    (e : TrainableCoord flags ss ≃ Fin n) :
    castCoord rfl rfl e = e :=
  rfl

@[simp] theorem castCoord_castCoord {flags₁ flags₂ flags₃ : Array Bool}
    {ss₁ ss₂ ss₃ : List Shape} (hf₁ : flags₁ = flags₂) (h₁ : ss₁ = ss₂)
    (hf₂ : flags₂ = flags₃) (h₂ : ss₂ = ss₃) {n : ℕ} (e : TrainableCoord flags₁ ss₁ ≃ Fin n) :
    castCoord hf₂ h₂ (castCoord hf₁ h₁ e) = castCoord (hf₁.trans hf₂) (h₁.trans h₂) e := by
  subst hf₁
  subst h₁
  subst hf₂
  subst h₂
  rfl

/-- Coupled Adam: the vector state of the moved tensors and states under the moved coordinate
equivalence is the original vector state. -/
theorem adamVector_castStates {flags flags' : Array Bool} {ss ss' : List Shape}
    (hf : flags = flags') (h : ss = ss') {n : ℕ} (e : TrainableCoord flags ss ≃ Fin n) (t : ℕ)
    (tensors : TorchLean.TensorPack ℝ ss) (states : StateList (AdamFamily ℝ) ℝ ss) :
    adamVector (castCoord hf h e) t (TorchLean.TensorPack.cast h tensors) (castStates h states) =
      adamVector e t tensors states := by
  subst hf
  subst h
  rfl

/-- AdamW: the vector state of the moved tensors and states under the moved coordinate equivalence
is the original vector state. -/
theorem adamWVector_castStates {flags flags' : Array Bool} {ss ss' : List Shape}
    (hf : flags = flags') (h : ss = ss') {n : ℕ} (e : TrainableCoord flags ss ≃ Fin n) (t : ℕ)
    (tensors : TorchLean.TensorPack ℝ ss) (states : StateList (AdamWFamily ℝ) ℝ ss) :
    adamWVector (castCoord hf h e) t (TorchLean.TensorPack.cast h tensors)
        (castStates h states) =
      adamWVector e t tensors states := by
  subst hf
  subst h
  rfl

/-- The momentum methods: the vector state of the moved tensors and states under the moved
coordinate equivalence is the original vector state. -/
theorem momentumVector_castStates {flags flags' : Array Bool} {ss ss' : List Shape}
    (hf : flags = flags') (h : ss = ss') {n : ℕ} (e : TrainableCoord flags ss ≃ Fin n)
    (tensors : TorchLean.TensorPack ℝ ss) (states : StateList Optim.MomentumSGD.State ℝ ss) :
    momentumVector (castCoord hf h e) (TorchLean.TensorPack.cast h tensors)
        (castStates h states) =
      momentumVector e tensors states := by
  subst hf
  subst h
  rfl

/-! ### The classifier: one optimizer state list at every positive batch size -/

/-- **Batch independence of the actual flags.** For positive `B` and `B'` and the same `cfg`, both
flag arrays equal the batch-free array of the accepted
`ModernShakeClassifierChecks.classifierRequiresGrad_eq`, which composes the component flag
equations `stem_flags`, `group_flags` and `head_flags` with the definition of
`classifierRequiresGrad`. -/
theorem classifierRequiresGrad_batch_eq (B B' : Nat) (hB : 0 < B) (hB' : 0 < B')
    (cfg : ModernShakeClassifier.ClassifierConfig) :
    ModernShakeClassifier.classifierRequiresGrad B hB cfg =
      ModernShakeClassifier.classifierRequiresGrad B' hB' cfg :=
  (ModernShakeClassifierChecks.classifierRequiresGrad_eq B hB cfg).trans
    (ModernShakeClassifierChecks.classifierRequiresGrad_eq B' hB' cfg).symm

section Classifier

variable {R : Type} [TorchLean.Storage R]
  {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
  {B : Nat} {hB : 0 < B} {cfg : ModernShakeClassifier.ClassifierConfig}

/-- **The optimizer-state transport.** One state list at batch size `B`, read at batch size `B'`
at the same configuration: `castStates` along the accepted `classifierShapes_batch_eq`. It applies
to Adam, AdamW and momentum state lists alike; no state is changed, moved, dropped or
reinitialized. -/
def transportStates (B' : Nat) (hB' : 0 < B')
    (states : StateList State R (ModernShakeClassifier.classifierShapes B hB cfg)) :
    StateList State R (ModernShakeClassifier.classifierShapes B' hB' cfg) :=
  castStates (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg) states

/-- Identity: transport to the same batch size returns the list. -/
@[simp] theorem transportStates_self
    (states : StateList State R (ModernShakeClassifier.classifierShapes B hB cfg)) :
    transportStates B hB states = states :=
  castStates_rfl states

/-- Composition: two transports are one transport. -/
@[simp] theorem transportStates_transportStates (B' : Nat) (hB' : 0 < B') (B'' : Nat)
    (hB'' : 0 < B'')
    (states : StateList State R (ModernShakeClassifier.classifierShapes B hB cfg)) :
    transportStates B'' hB'' (transportStates B' hB' states) = transportStates B'' hB'' states :=
  castStates_castStates (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg)
    (ModernClassifierStateTransport.classifierShapes_batch_eq B' B'' hB' hB'' cfg) states

/-- Round trip: transport to `B'` and back returns the list. -/
@[simp] theorem transportStates_symm (B' : Nat) (hB' : 0 < B')
    (states : StateList State R (ModernShakeClassifier.classifierShapes B hB cfg)) :
    transportStates B hB (transportStates B' hB' states) = states :=
  castStates_symm (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg) states

/-- Every position, trainable or frozen, keeps its whole state. -/
theorem stateAt_transportStates_heq (B' : Nat) (hB' : 0 < B')
    (states : StateList State R (ModernShakeClassifier.classifierShapes B hB cfg))
    (i : Fin (ModernShakeClassifier.classifierShapes B hB cfg).length) :
    HEq (stateAt (transportStates B' hB' states)
        (Fin.cast (congrArg List.length
          (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg)) i))
      (stateAt states i) :=
  stateAt_castStates_heq (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg)
    states i

/-- Every read with a shape-independent result is unchanged at every position. -/
theorem read_transportStates {X : Type} (read : {s : Shape} → State R s → X) (B' : Nat)
    (hB' : 0 < B')
    (states : StateList State R (ModernShakeClassifier.classifierShapes B hB cfg))
    (i : Fin (ModernShakeClassifier.classifierShapes B hB cfg).length) :
    read (stateAt (transportStates B' hB' states)
        (Fin.cast (congrArg List.length
          (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg)) i)) =
      read (stateAt states i) :=
  read_castStates read (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg)
    states i

/-- Every read with a shape-indexed result is unchanged at every position. -/
theorem readShaped_transportStates_heq {T : Shape → Type} (read : {s : Shape} → State R s → T s)
    (B' : Nat) (hB' : 0 < B')
    (states : StateList State R (ModernShakeClassifier.classifierShapes B hB cfg))
    (i : Fin (ModernShakeClassifier.classifierShapes B hB cfg).length) :
    HEq (read (stateAt (transportStates B' hB' states)
        (Fin.cast (congrArg List.length
          (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg)) i)))
      (read (stateAt states i)) :=
  readShaped_castStates_heq read
    (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg) states i

end Classifier

/-! #### Shared fields and accepted conditions at the actual flags -/

section ClassifierShared

variable {R : Type} [TorchLean.Storage R] [Context R]
  {B : Nat} {hB : 0 < B} {cfg : ModernShakeClassifier.ClassifierConfig}

theorem adamShared_transportStates (B' : Nat) (hB' : 0 < B') (setting : AdamSetting R) (t : ℕ)
    (states : StateList (AdamFamily R) R (ModernShakeClassifier.classifierShapes B hB cfg))
    (shared : AdamShared setting t (ModernShakeClassifier.classifierRequiresGrad B hB cfg) states) :
    AdamShared setting t (ModernShakeClassifier.classifierRequiresGrad B' hB' cfg)
      (transportStates B' hB' states) :=
  adamShared_castStates setting t (classifierRequiresGrad_batch_eq B B' hB hB' cfg)
    (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg) states shared

theorem adamWShared_transportStates (B' : Nat) (hB' : 0 < B') (setting : AdamWSetting R) (t : ℕ)
    (states : StateList (AdamWFamily R) R (ModernShakeClassifier.classifierShapes B hB cfg))
    (shared :
      AdamWShared setting t (ModernShakeClassifier.classifierRequiresGrad B hB cfg) states) :
    AdamWShared setting t (ModernShakeClassifier.classifierRequiresGrad B' hB' cfg)
      (transportStates B' hB' states) :=
  adamWShared_castStates setting t (classifierRequiresGrad_batch_eq B B' hB hB' cfg)
    (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg) states shared

theorem momentumShared_transportStates (B' : Nat) (hB' : 0 < B') (lr β : R)
    (states : StateList Optim.MomentumSGD.State R (ModernShakeClassifier.classifierShapes B hB cfg))
    (shared : MomentumShared lr β (ModernShakeClassifier.classifierRequiresGrad B hB cfg) states) :
    MomentumShared lr β (ModernShakeClassifier.classifierRequiresGrad B' hB' cfg)
      (transportStates B' hB' states) :=
  momentumShared_castStates lr β (classifierRequiresGrad_batch_eq B B' hB hB' cfg)
    (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg) states shared

end ClassifierShared

section ClassifierReal

variable {B : Nat} {hB : 0 < B} {cfg : ModernShakeClassifier.ClassifierConfig}

theorem adamCoherent_transportStates (B' : Nat) (hB' : 0 < B') (c : AdamW.AdamConfig) (eta : ℝ)
    (t : ℕ) (states : StateList (AdamFamily ℝ) ℝ (ModernShakeClassifier.classifierShapes B hB cfg))
    (coherent :
      AdamCoherent c eta t (ModernShakeClassifier.classifierRequiresGrad B hB cfg) states) :
    AdamCoherent c eta t (ModernShakeClassifier.classifierRequiresGrad B' hB' cfg)
      (transportStates B' hB' states) :=
  adamCoherent_castStates c eta t (classifierRequiresGrad_batch_eq B B' hB hB' cfg)
    (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg) states coherent

theorem adamWCoherent_transportStates (B' : Nat) (hB' : 0 < B') (c : AdamW.AdamConfig) (eta : ℝ)
    (t : ℕ)
    (states : StateList (AdamWFamily ℝ) ℝ (ModernShakeClassifier.classifierShapes B hB cfg))
    (coherent :
      AdamWCoherent c eta t (ModernShakeClassifier.classifierRequiresGrad B hB cfg) states) :
    AdamWCoherent c eta t (ModernShakeClassifier.classifierRequiresGrad B' hB' cfg)
      (transportStates B' hB' states) :=
  adamWCoherent_castStates c eta t (classifierRequiresGrad_batch_eq B B' hB hB' cfg)
    (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg) states coherent

theorem momentumCoherent_transportStates (B' : Nat) (hB' : 0 < B') (β : ℝ)
    (states :
      StateList Optim.MomentumSGD.State ℝ (ModernShakeClassifier.classifierShapes B hB cfg))
    (coherent : MomentumCoherent β (ModernShakeClassifier.classifierRequiresGrad B hB cfg) states) :
    MomentumCoherent β (ModernShakeClassifier.classifierRequiresGrad B' hB' cfg)
      (transportStates B' hB' states) :=
  momentumCoherent_castStates β (classifierRequiresGrad_batch_eq B B' hB hB' cfg)
    (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg) states coherent

theorem adamWDecayInvariant_transportStates (B' : Nat) (hB' : 0 < B') (c : AdamW.AdamConfig)
    (states : StateList (AdamWFamily ℝ) ℝ (ModernShakeClassifier.classifierShapes B hB cfg))
    (invariant :
      AdamWDecayInvariant c (ModernShakeClassifier.classifierRequiresGrad B hB cfg) states) :
    AdamWDecayInvariant c (ModernShakeClassifier.classifierRequiresGrad B' hB' cfg)
      (transportStates B' hB' states) :=
  adamWDecayInvariant_castStates c (classifierRequiresGrad_batch_eq B B' hB hB' cfg)
    (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg) states invariant

/-! #### The paper vector at the actual flags -/

/-- The trainable coordinates at `B'` of a coordinate equivalence at `B`. -/
def transportCoord (B' : Nat) (hB' : 0 < B') {n : ℕ}
    (e : TrainableCoord (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
      (ModernShakeClassifier.classifierShapes B hB cfg) ≃ Fin n) :
    TrainableCoord (ModernShakeClassifier.classifierRequiresGrad B' hB' cfg)
      (ModernShakeClassifier.classifierShapes B' hB' cfg) ≃ Fin n :=
  castCoord (classifierRequiresGrad_batch_eq B B' hB hB' cfg)
    (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg) e

@[simp] theorem transportCoord_self {n : ℕ}
    (e : TrainableCoord (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
      (ModernShakeClassifier.classifierShapes B hB cfg) ≃ Fin n) :
    transportCoord B hB e = e :=
  castCoord_rfl e

@[simp] theorem transportCoord_transportCoord (B' : Nat) (hB' : 0 < B') (B'' : Nat)
    (hB'' : 0 < B'') {n : ℕ}
    (e : TrainableCoord (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
      (ModernShakeClassifier.classifierShapes B hB cfg) ≃ Fin n) :
    transportCoord B'' hB'' (transportCoord B' hB' e) = transportCoord B'' hB'' e :=
  castCoord_castCoord (classifierRequiresGrad_batch_eq B B' hB hB' cfg)
    (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg)
    (classifierRequiresGrad_batch_eq B' B'' hB' hB'' cfg)
    (ModernClassifierStateTransport.classifierShapes_batch_eq B' B'' hB' hB'' cfg) e

/-- Coupled Adam: moving the tensors (accepted `transport`), the states and the coordinate
equivalence to `B'` leaves the paper vector state unchanged. -/
theorem adamVector_transport (B' : Nat) (hB' : 0 < B') {n : ℕ}
    (e : TrainableCoord (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
      (ModernShakeClassifier.classifierShapes B hB cfg) ≃ Fin n) (t : ℕ)
    (tensors : TorchLean.TensorPack ℝ (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList (AdamFamily ℝ) ℝ (ModernShakeClassifier.classifierShapes B hB cfg)) :
    adamVector (transportCoord B' hB' e) t (ModernClassifierStateTransport.transport B' hB' tensors)
        (transportStates B' hB' states) =
      adamVector e t tensors states :=
  adamVector_castStates (classifierRequiresGrad_batch_eq B B' hB hB' cfg)
    (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg) e t tensors states

/-- AdamW: moving the tensors, the states and the coordinate equivalence to `B'` leaves the paper
vector state unchanged. -/
theorem adamWVector_transport (B' : Nat) (hB' : 0 < B') {n : ℕ}
    (e : TrainableCoord (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
      (ModernShakeClassifier.classifierShapes B hB cfg) ≃ Fin n) (t : ℕ)
    (tensors : TorchLean.TensorPack ℝ (ModernShakeClassifier.classifierShapes B hB cfg))
    (states : StateList (AdamWFamily ℝ) ℝ (ModernShakeClassifier.classifierShapes B hB cfg)) :
    adamWVector (transportCoord B' hB' e) t
        (ModernClassifierStateTransport.transport B' hB' tensors) (transportStates B' hB' states) =
      adamWVector e t tensors states :=
  adamWVector_castStates (classifierRequiresGrad_batch_eq B B' hB hB' cfg)
    (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg) e t tensors states

/-- The momentum methods: moving the tensors, the states and the coordinate equivalence to `B'`
leaves the paper vector state unchanged. -/
theorem momentumVector_transport (B' : Nat) (hB' : 0 < B') {n : ℕ}
    (e : TrainableCoord (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
      (ModernShakeClassifier.classifierShapes B hB cfg) ≃ Fin n)
    (tensors : TorchLean.TensorPack ℝ (ModernShakeClassifier.classifierShapes B hB cfg))
    (states :
      StateList Optim.MomentumSGD.State ℝ (ModernShakeClassifier.classifierShapes B hB cfg)) :
    momentumVector (transportCoord B' hB' e)
        (ModernClassifierStateTransport.transport B' hB' tensors) (transportStates B' hB' states) =
      momentumVector e tensors states :=
  momentumVector_castStates (classifierRequiresGrad_batch_eq B B' hB hB' cfg)
    (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg) e tensors states

end ClassifierReal

end ModernClassifierOptimizerTransport
