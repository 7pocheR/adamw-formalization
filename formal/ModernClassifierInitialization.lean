import ModernClassifierOptimizerSetup
import FloatLib.Floats.Formats.IEEE754.Native
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Runtime

/-!
# The classifier's initial binary32 state and initial optimizer states

The first checkpoint of the designated modern program starts from the identified classifier's own
initializers and the accepted optimizer setups. Nothing here accepts a replacement parameter pack,
a cast function or initial tensors as arguments.

**Three separated stages.**

1. *Host `Float` initialization.* `ModernShakeClassifier.classifierInitState B hB cfg` is the pinned
   library's initial state of every classifier position, computed in Lean's binary64 `Float` by the
   library layer initializers under the seeds and schemes of the supplied configuration `cfg`. Its
   executable code runs the compiled `Float` primitives; their agreement with Lean's logical `Float`
   model is a Lean compiler and runtime assumption, not a statement proved here. The configuration
   remains an explicit input: its seeds and schemes are not historical settings, and no master
   seed schedule, generator or distribution law is introduced.
2. *The fixed conversion.* `hostToBinary32 x` reads the binary64 interchange word of `x`
   (`ExecFloat.Binary.ofFloat`, through `Float.toBits`), rounds it once to binary32 with FloatLib's
   `Model.cast .binary64 .binary32` (round to nearest, ties to even), and packs the result in the
   selected software binary32 carrier (`ExecFloat.Binary.ofModel`). This is the expression of
   TorchLean's `Float32Contract.fromLeanFloat`, written here with the FloatLib functions directly;
   it is a definition for the designated immutable program, not a statement about CUDA uploads,
   Python or PyTorch.
   - **Trust boundary.** `Float.toBits` is itself a compiled primitive (an `extern` implementation,
     `lean_float_to_bits`); its logical definition reads the word of Lean's `Float.Model`. The
     compiled/native boundary therefore includes the word read here, not only the initializer
     arithmetic. Agreement of the compiled primitives with the logical model remains unproved. No
     premise about it is introduced, and no value is filtered or replaced.
   - **NaNs.** In Lean's logical `Float` model every NaN is the canonical NaN (`Float.Model.ofBits`
     canonicalizes NaN words), so in the logic the word of every NaN `Float` is the canonical
     binary64 NaN. `Model.cast`'s propagation of the source sign and of a payload that fits applies
     to that word. It is not a proved preservation of an arbitrary native NaN payload.
   - **Exceptional values.** The cast is total and keeps its own exceptional values: a NaN becomes a
     binary32 NaN, an infinity stays the same-sign infinity, an overflowing finite value becomes the
     same-sign infinity, and small magnitudes round to a subnormal or zero. No finiteness
     guarantee, filtering or error policy is added.
3. *Mapping.* `initialState B hB cfg` maps that conversion over every entry of every tensor of
   `classifierInitState B hB cfg` with the library's `TensorPack.map` and `Tensor.map`. Every
   parameter and buffer position, every shape and every entry order is kept.

**Optimizer states.** The four designated methods start from the accepted setups of
`ModernClassifierOptimizerSetup`, applied to the same initial binary32 pack, with their existing
configuration arguments: `adamInitialStates` (`initAdam`, an `AdamSetting`), `adamWInitialStates`
(`initAdamW`, an `AdamWSetting`), and `sgdInitialStates` and `sgdwInitialStates` (both `initMomentum`
with momentum `β`, runtime rate one). The caller receives the existing `TensorPack` and `StateList`
types that the batch operations take; no further run-state record is introduced.

**Proved here.**
- `pack_get_map`: position `i` of `TensorPack.map f xs` is `f` of position `i` of `xs`.
- `initialState_get`: position `i` of the initial state is the converted tensor of position `i` of
  `classifierInitState`; `initialState_entry`: every entry of it is `hostToBinary32` of the same
  entry of the library initializer.
- For each method, the states are the accepted setup result on the initial pack (`…_eq`, by
  definition), so every accepted setup theorem applies to them verbatim (`stateAt_initAdam`,
  `initAdam_at`, `initAdam_shared`, and the AdamW and momentum forms). Thin consequences:
  - the Adam and AdamW state at position `i` is the library initializer applied to the converted
    initial tensor (`adamInitialStates_stateAt`, `adamWInitialStates_stateAt`);
  - every Adam and AdamW position stores the setting and counter zero (`adamInitialStates_stored`,
    `adamWInitialStates_stored`), and every momentum position stores `β`
    (`sgdInitialStates_momentum`, `sgdwInitialStates_momentum`);
  - the named shared-state consequences are for Adam and AdamW only: the trainable positions of the
    actual flags share the setting and counter zero (`adamInitialStates_shared`,
    `adamWInitialStates_shared`).

  The accepted momentum consequences (`stateAt_initMomentum`, `initMomentum_at`,
  `initMomentum_shared`) remain available through `sgdInitialStates_eq` and `sgdwInitialStates_eq`.

**Not established.** No initializer output is evaluated, and no statement is made about the values
the library initializers produce, their distribution, distinctness across seeds, or the finiteness
of the converted values. Initialization is not asserted to use binary32 arithmetic: the initializer
arithmetic is host `Float`, and only the subsequent conversion is FloatLib software binary32. No
schedule, training sequence, transport between batch sizes or native, GPU or PyTorch agreement is
asserted. The initial pack is built at the batch size it is used with; the accepted
`ModernClassifierStateTransport.transport` carries it to another positive batch size.
-/

namespace ModernClassifierInitialization

open Spec TorchLean
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer
open ModernClassifierOptimizerSetup
open FloatLib.Floats (ExecFloat)
open FloatLib.Floats.Formats.BinaryInterchange (Model)

/-! ### The fixed conversion -/

/-- Host binary64 `Float` to the selected software binary32: the exact binary64 word of `x`, one
FloatLib `Model.cast` to binary32 (round to nearest, ties to even, with the cast's own NaN and
infinity behavior), packed in the binary32 carrier. -/
def hostToBinary32 (x : Float) : Binary32 :=
  (ExecFloat.Binary.ofModel
      (Model.cast .binary64 .binary32 (ExecFloat.Binary.toModel (ExecFloat.Binary.ofFloat x))) :
    ExecFloat.Binary 8 23)

/-- The conversion on every entry of one tensor; the shape and the entry order are unchanged. -/
def tensorToBinary32 {s : Shape} (tensor : TorchLean.Tensor Float s) :
    TorchLean.Tensor Binary32 s :=
  TorchLean.Tensor.map hostToBinary32 tensor

/-! ### The initial binary32 state -/

/-- The classifier's initial binary32 state: the conversion mapped over the library's own initial
state `classifierInitState B hB cfg`, at every position, in reference order. -/
def initialState (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig) :
    TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg) :=
  (ModernShakeClassifier.classifierInitState B hB cfg).map (fun tensor => tensorToBinary32 tensor)

/-! ### The initial optimizer states of the four methods -/

/-- Coupled-L2 Adam: the accepted `initAdam` with the supplied setting, on the initial state. -/
def adamInitialStates (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) :
    StateList (AdamFamily Binary32) Binary32 (ModernShakeClassifier.classifierShapes B hB cfg) :=
  initAdam setting (initialState B hB cfg)

/-- AdamW: the accepted `initAdamW` with the supplied setting, on the initial state. -/
def adamWInitialStates (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) :
    StateList (AdamWFamily Binary32) Binary32 (ModernShakeClassifier.classifierShapes B hB cfg) :=
  initAdamW setting (initialState B hB cfg)

/-- Coupled SGD: the accepted `initMomentum` with momentum `β` (runtime rate one), on the initial
state. -/
def sgdInitialStates (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (β : Binary32) :
    StateList Optim.MomentumSGD.State Binary32 (ModernShakeClassifier.classifierShapes B hB cfg) :=
  initMomentum β (initialState B hB cfg)

/-- Decoupled SGDW: the same accepted `initMomentum` with momentum `β`, on the initial state. -/
def sgdwInitialStates (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (β : Binary32) :
    StateList Optim.MomentumSGD.State Binary32 (ModernShakeClassifier.classifierShapes B hB cfg) :=
  initMomentum β (initialState B hB cfg)

/-! ### The conversion, as stated -/

/-- The conversion is exactly the FloatLib expression: binary64 word, one cast, binary32 carrier. -/
theorem hostToBinary32_eq (x : Float) :
    hostToBinary32 x =
      (ExecFloat.Binary.ofModel
          (Model.cast .binary64 .binary32
            (ExecFloat.Binary.toModel (ExecFloat.Binary.ofFloat x))) :
        ExecFloat.Binary 8 23) :=
  rfl

/-! ### Positional reads of the initial state -/

/-- Position `i` of the library's `TensorPack.map f xs` is `f` applied to position `i` of `xs`. -/
theorem pack_get_map {α β : Type} [TorchLean.Storage α] [TorchLean.Storage β]
    (f : ∀ {s : Shape}, TorchLean.Tensor α s → TorchLean.Tensor β s) :
    {ss : List Shape} → (xs : TorchLean.TensorPack α ss) → (i : Fin ss.length) →
      (xs.map f).get i = f (xs.get i)
  | [], .nil, i => nomatch i
  | _ :: _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: _, .cons _ xs, ⟨i + 1, hi⟩ => pack_get_map f xs ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Position `i` of the initial binary32 state is the converted tensor of position `i` of the
library's initial state. -/
theorem initialState_get (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (i : Fin (ModernShakeClassifier.classifierShapes B hB cfg).length) :
    (initialState B hB cfg).get i =
      tensorToBinary32 ((ModernShakeClassifier.classifierInitState B hB cfg).get i) :=
  pack_get_map (fun tensor => tensorToBinary32 tensor)
    (ModernShakeClassifier.classifierInitState B hB cfg) i

/-- **Every initial entry.** At position `i` and coordinate `c`, the initial binary32 entry is
`hostToBinary32` of the library initializer's entry at the same position and coordinate. -/
theorem initialState_entry (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (i : Fin (ModernShakeClassifier.classifierShapes B hB cfg).length)
    (c : TorchLean.Tensor.Internal.Coord
      ((ModernShakeClassifier.classifierShapes B hB cfg).get i)) :
    (initialState B hB cfg).get i c =
      hostToBinary32 ((ModernShakeClassifier.classifierInitState B hB cfg).get i c) :=
  (congrArg
      (fun tensor :
          TorchLean.Tensor Binary32 ((ModernShakeClassifier.classifierShapes B hB cfg).get i) =>
        tensor c)
      (initialState_get B hB cfg i)).trans
    (TorchLean.Tensor.Internal.Rep.map_apply hostToBinary32
      ((ModernShakeClassifier.classifierInitState B hB cfg).get i) c)

/-! ### Optimizer states: the accepted setups on the initial state

Each list is the accepted setup result on `initialState B hB cfg` (`…_eq`, by definition), so the
accepted `stateAt_initAdam`, `initAdam_at`, `initAdam_shared` and their AdamW and momentum forms
apply to it verbatim, including the zero moments and buffers and the momentum lists' runtime rate
one. The statements below restate only consequences that mention no binary32 numeral. -/

theorem adamInitialStates_eq (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) :
    adamInitialStates B hB cfg setting = initAdam setting (initialState B hB cfg) :=
  rfl

theorem adamWInitialStates_eq (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32) :
    adamWInitialStates B hB cfg setting = initAdamW setting (initialState B hB cfg) :=
  rfl

theorem sgdInitialStates_eq (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (β : Binary32) :
    sgdInitialStates B hB cfg β = initMomentum β (initialState B hB cfg) :=
  rfl

theorem sgdwInitialStates_eq (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (β : Binary32) :
    sgdwInitialStates B hB cfg β = initMomentum β (initialState B hB cfg) :=
  rfl

/-- The Adam state at position `i` is the library's `Optim.Adam.init` of the converted initial
tensor at position `i` (accepted `stateAt_initAdam`). -/
theorem adamInitialStates_stateAt (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32)
    (i : Fin (ModernShakeClassifier.classifierShapes B hB cfg).length) :
    stateAt (adamInitialStates B hB cfg setting) i =
      Optim.Adam.init setting.learningRate setting.beta1 setting.beta2 setting.epsilon
        (tensorToBinary32 ((ModernShakeClassifier.classifierInitState B hB cfg).get i)) := by
  rw [adamInitialStates_eq, stateAt_initAdam, initialState_get]
  -- The two sides now differ only in hidden instance arguments `[Zero] [One] [Mul]` of
  -- `Optim.Adam.init`. The accepted generic `stateAt_initAdam` takes them from `[Context R]` at
  -- `R := Binary32` (`Context.toZero`, `Context.toOne`, `Context.toMul` of
  -- `TorchLean.configuredBinaryContext`); the statement was elaborated at `Binary32` itself. `rw`
  -- closes goals only by reducible `rfl`, which does not unfold instances; `rfl` at default
  -- transparency unfolds them.
  rfl

/-- The AdamW state at position `i` is the library's `Optim.AdamW.init` of the converted initial
tensor at position `i` (accepted `stateAt_initAdamW`). -/
theorem adamWInitialStates_stateAt (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (i : Fin (ModernShakeClassifier.classifierShapes B hB cfg).length) :
    stateAt (adamWInitialStates B hB cfg setting) i =
      Optim.AdamW.init setting.learningRate setting.weightDecay setting.beta1 setting.beta2
        setting.epsilon
        (tensorToBinary32 ((ModernShakeClassifier.classifierInitState B hB cfg).get i)) := by
  rw [adamWInitialStates_eq, stateAt_initAdamW, initialState_get]
  -- As for Adam: only hidden instance arguments `[Zero] [One] [Mul]` of `Optim.AdamW.init` differ
  -- (from `[Context R]` at `R := Binary32` in `stateAt_initAdamW`, elaborated at `Binary32` in the
  -- statement). `rfl` at default transparency unfolds them.
  rfl

/-- Every Adam position, trainable or not, stores the setting and counter zero (accepted
`initAdam_at`). -/
theorem adamInitialStates_stored (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32)
    (i : Fin (ModernShakeClassifier.classifierShapes B hB cfg).length) :
    AdamStoredAt setting 0 (stateAt (adamInitialStates B hB cfg setting) i) := by
  obtain ⟨hrate, hbeta1, hbeta2, hepsilon, hcounter, _⟩ :=
    initAdam_at setting (initialState B hB cfg) i
  exact ⟨hrate, hbeta1, hbeta2, hepsilon, hcounter⟩

/-- Every AdamW position, trainable or not, stores the setting and counter zero (accepted
`initAdamW_at`). -/
theorem adamWInitialStates_stored (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (i : Fin (ModernShakeClassifier.classifierShapes B hB cfg).length) :
    AdamWStoredAt setting 0 (stateAt (adamWInitialStates B hB cfg setting) i) := by
  obtain ⟨hrate, hdecay, hbeta1, hbeta2, hepsilon, hcounter, _⟩ :=
    initAdamW_at setting (initialState B hB cfg) i
  exact ⟨hrate, hdecay, hbeta1, hbeta2, hepsilon, hcounter⟩

/-- Every SGD position stores the momentum `β` (accepted `initMomentum_at`). -/
theorem sgdInitialStates_momentum (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (β : Binary32)
    (i : Fin (ModernShakeClassifier.classifierShapes B hB cfg).length) :
    (stateAt (sgdInitialStates B hB cfg β) i).momentum = β :=
  (initMomentum_at β (initialState B hB cfg) i).2.1

/-- Every SGDW position stores the momentum `β` (accepted `initMomentum_at`). -/
theorem sgdwInitialStates_momentum (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (β : Binary32)
    (i : Fin (ModernShakeClassifier.classifierShapes B hB cfg).length) :
    (stateAt (sgdwInitialStates B hB cfg β) i).momentum = β :=
  (initMomentum_at β (initialState B hB cfg) i).2.1

/-- The trainable positions of the actual flags share the Adam setting and counter zero (accepted
`initAdam_shared`). -/
theorem adamInitialStates_shared (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32) :
    AdamShared setting 0 (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
      (adamInitialStates B hB cfg setting) :=
  initAdam_shared setting _ (initialState B hB cfg)

/-- The trainable positions of the actual flags share the AdamW setting and counter zero (accepted
`initAdamW_shared`). -/
theorem adamWInitialStates_shared (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32) :
    AdamWShared setting 0 (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
      (adamWInitialStates B hB cfg setting) :=
  initAdamW_shared setting _ (initialState B hB cfg)

end ModernClassifierInitialization
