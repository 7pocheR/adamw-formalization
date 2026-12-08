import ModernClassifierEvaluation
import NN.Spec.Core.Random

/-!
# Shake-Shake coefficients of the designated training application from explicit generator inputs

The accepted classifier reads one coefficient selector per block
(`ModernShakeClassifier.BlockSelection`, fields `block0` … `block11`). In the built graph the Shake
node of block `k` applies its selector to the execution environment: the forward map and the
forward tangent read `alpha`, and the prescribed reverse map reads `beta`
(`ModernShakeSelected.node_forward`, `node_jvp`, `node_vjp`). This module defines the selection of
the designated modern training application, `selection B`, as a deterministic function of an
explicit seed/counter environment. It is the rule selected for the modern application and is
distinct from the random stream of the historical Lua/Torch release.

**Rule.** The environment is `g : SeedCounter`, a base seed `g.seed` and a natural-number counter
`g.counter`. For block `k`, `0 ≤ k ≤ 11`:

- `alpha` is generated in the keyed slot `alphaSlot g k = g.counter + 2 * k`, and `beta` in the
  keyed slot `betaSlot g k = g.counter + 2 * k + 1`;
- the key of a slot is the library's `Spec.Random.keyOf g.seed slot`;
- the key generates one binary32 tensor of shape `[B]` with the library's `Spec.Random.uniform`
  (`slotVector`);
- the entry of that tensor for image `i` is the block's coefficient at every coordinate whose
  leading (image) index is `i`, whatever its channel and spatial indices (`perImage`, the library's
  coordinate pullback `Rep.pull` along `imageIndex`).

One preparation therefore uses 24 keyed tensor-generation slots, `g.counter` through
`g.counter + 23`. Each slot produces `B` entries, indexed by the library's coordinate-based
sampling; the slots are not 24 scalar samples. `advance g` keeps the base seed and adds 24 to the
counter.

**Sampling semantics, as in the library.** The entry of a slot tensor for image `i` is
`Spec.Random.sampleUnit (Spec.Random.sampleNat key i (2 ^ 32)) (2 ^ 32)` (`uniform_entry`): a
natural number below `2 ^ 32` from the library's SplitMix64-style mixing of the key and the linear
index `i`, then the library's conversion at binary32. That conversion casts the numerator and the
denominator separately, each rounded once by the configured binary32 `natCast`, and divides with
the binary32 division of the configured `Context`. As the library documents, rounding can make the
result exactly one; that value is kept. No exact rational division, acceptance filter, clamp or
replacement value is introduced.

**Proved here.**

- *Field assignment.* `selection_blocks`: field `blockK` of `selection B` is `blockEnvironment · K`.
- *Generated entries.* `blockEnvironment_alpha`, `blockEnvironment_beta`: at every coordinate `c`,
  block `k`'s coefficient is the entry `imageIndex c` of the `[B]` tensor generated in its slot.
  `uniform_entry`, `blockEnvironment_alpha_sample`, `blockEnvironment_beta_sample`: that entry is
  the library's `sampleUnit (sampleNat (keyOf g.seed slot) c.1 (2 ^ 32)) (2 ^ 32)`, by definitional
  unfolding of `uniform` and the row-major index of `(c.1, ())` (`linearize_image`).
- *Per-image sharing.* `blockEnvironment_shared`: coordinates with the same leading image index have
  the same `alpha` and the same `beta`, whatever their channel and spatial indices.
- *Transition.* `advance_seed`, `advance_counter`. `slots_bounded`: the slots of one preparation lie
  in `[g.counter, g.counter + 24)`, the range that `advance` moves past. `iterate_advance`,
  `iterate_slots`, `iterate_coefficients`: after `n` transitions the base seed is unchanged, the
  counter is `g.counter + 24 * n`, and block `k` reads the slots `g.counter + 24 * n + 2 * k` and
  `g.counter + 24 * n + 2 * k + 1`.
- *Consumer type.* `selection B : ModernShakeClassifier.BlockSelection Binary32 SeedCounter B`, the
  type taken by `ModernShakeClassifier.shakeClassifier` and `build` and, with `Δ := SeedCounter`
  and an environment `g`, by the accepted batch actions of `ModernClassifierTrainingBatch`.

**Not established.**

- No continuous-uniform or other distribution law, no independence between slots, images, blocks
  or preparations, and no inequality between generated values.
- No seed uniqueness. `Spec.Random.keyOf seed slot` reads the base seed and the slot only through
  the sum `UInt64.ofNat seed + UInt64.ofNat slot`, that is, modulo `2 ^ 64`. Environments whose
  sums agree read the same keys: base seed `s + d` at slot `j` reads the key of base seed `s` at
  slot `j + d`. At the same counter, for `d = 1` the `alpha` of block `k` under base seed `s + 1`
  is generated from the key of the `beta` of block `k` under base seed `s`; for `d = 24` the
  preparation from counter `c` under base seed `s + 24` reads exactly the keys of the preparation
  from counter `c + 24` under base seed `s`. Slots that agree modulo `2 ^ 64` under one seed also
  share keys. The pinned initializers draw with the key `Spec.Random.keyOf seed 0`
  (`Runtime.Autograd.Torch.Init.sampleAt`), so an initializer seed equal to `g.seed + slot` modulo
  `2 ^ 64` reads the same key as that coefficient slot. Keeping the coefficient and initializer
  keys apart is a configuration obligation that is not discharged here.
- No native, GPU or PyTorch agreement, and no equivalence with the historical Lua/Torch random
  stream.
- No run-level threading. Which environment each training batch receives, whether a failed batch
  consumes its slots, schedules and epochs, data-loader shuffling and augmentation, and the
  initializers' separate seeds (`ModernShakeClassifier.ClassifierConfig`) are later composition
  obligations. The transition theorems are counter arithmetic; they do not establish that a
  training history is connected.
- Evaluation does not use this selection: `ModernClassifierEvaluation.evaluationSelection` keeps
  its fixed binary32 one-half at every coordinate.
-/

namespace ModernClassifierRandomness

open ModernClassifierEvaluation (Binary32)

/-! ### The explicit generator input -/

/-- The explicit generator input of one coefficient preparation: a base seed and a natural-number
counter. -/
structure SeedCounter where
  /-- The base seed. `advance` leaves it unchanged. -/
  seed : Nat
  /-- The first keyed slot read by the preparation. -/
  counter : Nat
  deriving DecidableEq, Repr

/-- The keyed slot of block `k`'s forward coefficient `alpha`: `counter + 2 * k`. -/
def alphaSlot (g : SeedCounter) (k : Nat) : Nat :=
  g.counter + 2 * k

/-- The keyed slot of block `k`'s prescribed reverse coefficient `beta`: `counter + 2 * k + 1`. -/
def betaSlot (g : SeedCounter) (k : Nat) : Nat :=
  g.counter + 2 * k + 1

/-- The environment of the next preparation: the same base seed, and the counter advanced past
the 24 slots of this preparation. -/
def advance (g : SeedCounter) : SeedCounter where
  seed := g.seed
  counter := g.counter + 24

/-! ### One keyed slot and the per-image broadcast -/

/-- The binary32 tensor of shape `[B]` generated in one keyed slot: the library's
`Spec.Random.uniform` under the library key `Spec.Random.keyOf seed slot`. -/
def slotVector (B seed slot : Nat) : TorchLean.Tensor Binary32 [B] :=
  Spec.Random.uniform (α := Binary32) (Spec.Random.keyOf seed slot)

/-- The image coordinate of a coordinate whose leading axis is the batch axis: its leading index,
as a coordinate of a `[B]` tensor. -/
def imageIndex {B : Nat} {rest : Spec.Shape} (c : Spec.Shape.Coord (B :: rest)) :
    Spec.Shape.Coord [B] :=
  (c.1, PUnit.unit)

/-- Per-image broadcast: the library's coordinate pullback `Rep.pull` of a `[B]` tensor along
`imageIndex`. The entry at every coordinate is the vector's entry for that coordinate's image; the
channel and spatial indices are not read, and no scalar operation is applied. -/
def perImage {α : Type} [TorchLean.Storage α] {B : Nat} {rest : Spec.Shape}
    (values : TorchLean.Tensor α [B]) : TorchLean.Tensor α (B :: rest) :=
  TorchLean.Tensor.Internal.Rep.pull (s := [B]) (t := B :: rest) imageIndex values

/-! ### The designated selection -/

/-- The coefficients of block `k` under the environment `g`, at any shape whose leading axis is
the batch: `alpha` is the per-image broadcast of the `[B]` tensor generated in slot
`alphaSlot g k`, and `beta` that of slot `betaSlot g k`, both under the base seed `g.seed`. -/
def blockEnvironment {B : Nat} {rest : Spec.Shape} (g : SeedCounter) (k : Nat) :
    ModernShakeGraph.Environment Binary32 (B :: rest) where
  alpha := perImage (slotVector B g.seed (alphaSlot g k))
  beta := perImage (slotVector B g.seed (betaSlot g k))

/-- The designated selection of the modern training application. The selector of block `k` is
`blockEnvironment · k` at that block's output shape. No generator, coefficient tensor or selector
is an argument. -/
def selection (B : Nat) : ModernShakeClassifier.BlockSelection Binary32 SeedCounter B where
  block0 := fun g => blockEnvironment g 0
  block1 := fun g => blockEnvironment g 1
  block2 := fun g => blockEnvironment g 2
  block3 := fun g => blockEnvironment g 3
  block4 := fun g => blockEnvironment g 4
  block5 := fun g => blockEnvironment g 5
  block6 := fun g => blockEnvironment g 6
  block7 := fun g => blockEnvironment g 7
  block8 := fun g => blockEnvironment g 8
  block9 := fun g => blockEnvironment g 9
  block10 := fun g => blockEnvironment g 10
  block11 := fun g => blockEnvironment g 11

/-- **Field assignment.** Field `blockK` of `selection B` is `blockEnvironment · K`: block `k`
reads exactly the slots `alphaSlot g k` and `betaSlot g k`. -/
theorem selection_blocks (B : Nat) (g : SeedCounter) :
    (selection B).block0 g = blockEnvironment g 0 ∧
      (selection B).block1 g = blockEnvironment g 1 ∧
      (selection B).block2 g = blockEnvironment g 2 ∧
      (selection B).block3 g = blockEnvironment g 3 ∧
      (selection B).block4 g = blockEnvironment g 4 ∧
      (selection B).block5 g = blockEnvironment g 5 ∧
      (selection B).block6 g = blockEnvironment g 6 ∧
      (selection B).block7 g = blockEnvironment g 7 ∧
      (selection B).block8 g = blockEnvironment g 8 ∧
      (selection B).block9 g = blockEnvironment g 9 ∧
      (selection B).block10 g = blockEnvironment g 10 ∧
      (selection B).block11 g = blockEnvironment g 11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The library's sampling at a coordinate -/

/-- The row-major linear index of image `i`'s coordinate in a `[B]` tensor is `i`
(`Coord.linearize_cons_val`; the rank-zero tail has index `0`). -/
theorem linearize_image {B : Nat} (i : Fin B) :
    (Spec.Shape.Coord.linearize (shape := [B]) (i, PUnit.unit)).val = i.val := by
  have hUnit := (TorchLean.Tensor.Internal.Coord.linearize (s := []) PUnit.unit).isLt
  have hCons := TorchLean.Tensor.Internal.Coord.linearize_cons_val (s := []) i PUnit.unit
  simp only [TorchLean.Tensor.Internal.Shape.size_nil] at hUnit hCons
  show (TorchLean.Tensor.Internal.Coord.linearize (s := [B]) (i, PUnit.unit)).val = i.val
  omega

/-- The library's `uniform` at binary32 and any shape, by definitional unfolding of
`Spec.Random.uniform` and `Spec.Random.Internal.uniform` (stream offset `0`): the entry at `c` is
`sampleUnit` of the `sampleNat` draw at the row-major linear index of `c`, denominator `2 ^ 32`. -/
theorem uniform_apply (key : UInt64) {s : Spec.Shape} (c : Spec.Shape.Coord s) :
    (Spec.Random.uniform (α := Binary32) key : TorchLean.Tensor Binary32 s) c =
      Spec.Random.sampleUnit (α := Binary32)
        (Spec.Random.sampleNat key (0 + (Spec.Shape.Coord.linearize c).val) (2 ^ 32))
        (2 ^ 32) := by
  first
    | exact TorchLean.Tensor.Internal.Rep.get_ofFn
        (fun coordinate : Spec.Shape.Coord s =>
          Spec.Random.sampleUnit (α := Binary32)
            (Spec.Random.sampleNat key (0 + (Spec.Shape.Coord.linearize coordinate).val)
              (2 ^ 32))
            (2 ^ 32))
        c
    | (simp only [Spec.Random.uniform, Spec.Random.Internal.uniform,
        TorchLean.Tensor.Internal.Rep.get_ofFn]; done)

/-- **Library meaning of one generated entry.** The entry of a library `uniform` tensor of shape
`[B]` for image `i` is `sampleUnit (sampleNat key i (2 ^ 32)) (2 ^ 32)` at binary32. -/
theorem uniform_entry (key : UInt64) {B : Nat} (i : Fin B) :
    (Spec.Random.uniform (α := Binary32) key : TorchLean.Tensor Binary32 [B]) (i, PUnit.unit) =
      Spec.Random.sampleUnit (α := Binary32) (Spec.Random.sampleNat key i.val (2 ^ 32))
        (2 ^ 32) := by
  first
    | (rw [uniform_apply, linearize_image, Nat.zero_add]; done)
    | (simp only [uniform_apply, linearize_image, Nat.zero_add]; done)

/-! ### Generated entries and per-image sharing -/

/-- Per-image broadcast reads the vector at the coordinate's image (`Rep.pull_apply`). -/
theorem perImage_apply {α : Type} [TorchLean.Storage α] {B : Nat} {rest : Spec.Shape}
    (values : TorchLean.Tensor α [B]) (c : Spec.Shape.Coord (B :: rest)) :
    perImage (rest := rest) values c = values (imageIndex c) :=
  TorchLean.Tensor.Internal.Rep.pull_apply imageIndex values c

/-- **Generated forward coefficient.** At every coordinate `c`, block `k`'s `alpha` is the entry
for image `c.1` of the `[B]` tensor generated in slot `alphaSlot g k` under base seed `g.seed`. -/
theorem blockEnvironment_alpha {B : Nat} {rest : Spec.Shape} (g : SeedCounter) (k : Nat)
    (c : Spec.Shape.Coord (B :: rest)) :
    (blockEnvironment (B := B) (rest := rest) g k).alpha c =
      slotVector B g.seed (alphaSlot g k) (imageIndex c) :=
  perImage_apply _ c

/-- **Generated reverse coefficient.** At every coordinate `c`, block `k`'s `beta` is the entry
for image `c.1` of the `[B]` tensor generated in slot `betaSlot g k` under base seed `g.seed`. -/
theorem blockEnvironment_beta {B : Nat} {rest : Spec.Shape} (g : SeedCounter) (k : Nat)
    (c : Spec.Shape.Coord (B :: rest)) :
    (blockEnvironment (B := B) (rest := rest) g k).beta c =
      slotVector B g.seed (betaSlot g k) (imageIndex c) :=
  perImage_apply _ c

/-- Block `k`'s `alpha` at `c`, in the library's sampling terms: `sampleUnit` of the `sampleNat`
draw of the key `keyOf g.seed (g.counter + 2 * k)` at linear index `c.1`. -/
theorem blockEnvironment_alpha_sample {B : Nat} {rest : Spec.Shape} (g : SeedCounter) (k : Nat)
    (c : Spec.Shape.Coord (B :: rest)) :
    (blockEnvironment (B := B) (rest := rest) g k).alpha c =
      Spec.Random.sampleUnit (α := Binary32)
        (Spec.Random.sampleNat (Spec.Random.keyOf g.seed (g.counter + 2 * k)) c.1.val (2 ^ 32))
        (2 ^ 32) := by
  first
    | exact (blockEnvironment_alpha g k c).trans (uniform_entry _ c.1)
    | (rw [blockEnvironment_alpha]; exact uniform_entry _ c.1)

/-- Block `k`'s `beta` at `c`, in the library's sampling terms: `sampleUnit` of the `sampleNat`
draw of the key `keyOf g.seed (g.counter + 2 * k + 1)` at linear index `c.1`. -/
theorem blockEnvironment_beta_sample {B : Nat} {rest : Spec.Shape} (g : SeedCounter) (k : Nat)
    (c : Spec.Shape.Coord (B :: rest)) :
    (blockEnvironment (B := B) (rest := rest) g k).beta c =
      Spec.Random.sampleUnit (α := Binary32)
        (Spec.Random.sampleNat (Spec.Random.keyOf g.seed (g.counter + 2 * k + 1)) c.1.val
          (2 ^ 32))
        (2 ^ 32) := by
  first
    | exact (blockEnvironment_beta g k c).trans (uniform_entry _ c.1)
    | (rw [blockEnvironment_beta]; exact uniform_entry _ c.1)

/-- **Per-image sharing.** Two coordinates with the same leading image index have the same
`alpha` and the same `beta`, whatever their channel and spatial indices. Nothing is asserted about
coordinates of different images. -/
theorem blockEnvironment_shared {B : Nat} {rest : Spec.Shape} (g : SeedCounter) (k : Nat)
    (c d : Spec.Shape.Coord (B :: rest)) (h : c.1 = d.1) :
    (blockEnvironment (B := B) (rest := rest) g k).alpha c =
        (blockEnvironment (B := B) (rest := rest) g k).alpha d ∧
      (blockEnvironment (B := B) (rest := rest) g k).beta c =
        (blockEnvironment (B := B) (rest := rest) g k).beta d := by
  have hImage : imageIndex c = imageIndex d :=
    congrArg (fun i : Fin B => ((i, PUnit.unit) : Spec.Shape.Coord [B])) h
  first
    | exact ⟨by rw [blockEnvironment_alpha, blockEnvironment_alpha, hImage],
        by rw [blockEnvironment_beta, blockEnvironment_beta, hImage]⟩
    | (simp only [blockEnvironment_alpha, blockEnvironment_beta, hImage, and_self]; done)

/-! ### The transition between preparations -/

/-- `advance` keeps the base seed. -/
theorem advance_seed (g : SeedCounter) : (advance g).seed = g.seed :=
  rfl

/-- `advance` adds 24 to the counter. -/
theorem advance_counter (g : SeedCounter) : (advance g).counter = g.counter + 24 :=
  rfl

/-- The slots read by one preparation lie in `[g.counter, g.counter + 24)`, the range that
`advance` moves past: for every block `k < 12`, `alphaSlot g k` is at least `g.counter`,
`betaSlot g k` is the following slot, and it is below the next preparation's counter. -/
theorem slots_bounded (g : SeedCounter) (k : Nat) (hk : k < 12) :
    g.counter ≤ alphaSlot g k ∧ betaSlot g k = alphaSlot g k + 1 ∧
      betaSlot g k < (advance g).counter := by
  refine ⟨?_, rfl, ?_⟩
  · show g.counter ≤ g.counter + 2 * k
    omega
  · show g.counter + 2 * k + 1 < g.counter + 24
    omega

/-- **Consecutive preparations.** After `n` transitions the base seed is unchanged and the counter
is `g.counter + 24 * n`: consecutive preparations start at `c`, `c + 24`, `c + 48`, …, and the
counter is never reset. -/
theorem iterate_advance (g : SeedCounter) (n : Nat) :
    (Nat.iterate advance n g).seed = g.seed ∧
      (Nat.iterate advance n g).counter = g.counter + 24 * n := by
  induction n with
  | zero =>
      first
        | exact ⟨rfl, rfl⟩
        | exact ⟨rfl, by simp⟩
  | succ n ih =>
      have hStep : Nat.iterate advance (n + 1) g = advance (Nat.iterate advance n g) :=
        Function.iterate_succ_apply' advance n g
      have hCounter := ih.2
      rw [hStep]
      refine ⟨ih.1, ?_⟩
      show (Nat.iterate advance n g).counter + 24 = g.counter + 24 * (n + 1)
      omega

/-- After `n` transitions, block `k` reads the slots `g.counter + 24 * n + 2 * k` (`alpha`) and
`g.counter + 24 * n + 2 * k + 1` (`beta`). -/
theorem iterate_slots (g : SeedCounter) (n k : Nat) :
    alphaSlot (Nat.iterate advance n g) k = g.counter + 24 * n + 2 * k ∧
      betaSlot (Nat.iterate advance n g) k = g.counter + 24 * n + 2 * k + 1 := by
  have hCounter := (iterate_advance g n).2
  refine ⟨?_, ?_⟩
  · show (Nat.iterate advance n g).counter + 2 * k = g.counter + 24 * n + 2 * k
    omega
  · show (Nat.iterate advance n g).counter + 2 * k + 1 = g.counter + 24 * n + 2 * k + 1
    omega

/-- The coefficients of block `k` after `n` transitions: the per-image entries of the `[B]`
tensors generated under the original base seed in slots `g.counter + 24 * n + 2 * k` and
`g.counter + 24 * n + 2 * k + 1`. -/
theorem iterate_coefficients {B : Nat} {rest : Spec.Shape} (g : SeedCounter) (n k : Nat)
    (c : Spec.Shape.Coord (B :: rest)) :
    (blockEnvironment (B := B) (rest := rest) (Nat.iterate advance n g) k).alpha c =
        slotVector B g.seed (g.counter + 24 * n + 2 * k) (imageIndex c) ∧
      (blockEnvironment (B := B) (rest := rest) (Nat.iterate advance n g) k).beta c =
        slotVector B g.seed (g.counter + 24 * n + 2 * k + 1) (imageIndex c) := by
  first
    | (rw [blockEnvironment_alpha, blockEnvironment_beta, (iterate_advance g n).1,
          (iterate_slots g n k).1, (iterate_slots g n k).2]; exact ⟨rfl, rfl⟩)
    | (simp only [blockEnvironment_alpha, blockEnvironment_beta, (iterate_advance g n).1,
        (iterate_slots g n k).1, (iterate_slots g n k).2, and_self]; done)

end ModernClassifierRandomness
