import AdamW.BinaryFloatOrder

/-!
# Image contents and preprocessing operations

The CIFAR-10 and ImageNet32 dataset modules obtain a three-channel FloatTensor,
then apply ColorNormalize, HorizontalFlip(0.5), and RandomCrop(32, 4) in that
order for training. Validation applies only ColorNormalize. This component
defines the spatial operations on every pixel, rather than identifying an
image only by a string. Coordinates are zero-based, channel × row × column.

Elementary tensor/scalar addition and division, scalar negation, loaded
normalization constants, and a stateful random generator are explicit
parameters. The generic carriers permit separate scalar and tensor formats.
No whole-image transformation is an unspecified parameter. The result does
not yet establish native primitive behavior, source-text correspondence,
dataset-cache decoding, worker scheduling, or integration into ExecutionRun.
The random calls follow the source expressions in x-then-y order; confirming
that order for the designated Lua implementation remains a correspondence
obligation. Public calls are not counts of underlying PRNG steps.
-/

namespace AdamW.ImagePreprocessing

abbrev Image (C : Type*) (height width : ℕ) := Fin 3 → Fin height → Fin width → C

structure Arithmetic (C S : Type*) where
  addScalar : C → S → C
  divScalar : C → S → C
  negateScalar : S → S

structure Normalization (S : Type*) where
  mean : Fin 3 → S
  std : Fin 3 → S

def normalize {C S : Type*} {h w : ℕ} (ops : Arithmetic C S)
    (constants : Normalization S) (input : Image C h w) : Image C h w :=
  fun c y x => ops.divScalar
    (ops.addScalar (input c y x) (ops.negateScalar (constants.mean c))) (constants.std c)

def horizontalFlip {C : Type*} {h w : ℕ} (input : Image C h w) : Image C h w :=
  fun c y x => input c y ⟨w - 1 - x.val, by omega⟩

theorem horizontalFlip_twice {C : Type*} {h w : ℕ} (input : Image C h w) :
    horizontalFlip (horizontalFlip input) = input := by
  funext c y x
  unfold horizontalFlip
  congr 1
  apply Fin.ext
  simp only
  omega

theorem normalize_flip {C S : Type*} {h w : ℕ} (ops : Arithmetic C S)
    (constants : Normalization S) (input : Image C h w) :
    normalize ops constants (horizontalFlip input) =
      horizontalFlip (normalize ops constants input) := rfl

/-- Copy into a newly zero-filled image. The supplied zero is a tensor value,
not a normalized scalar. Pixels outside the original rectangle stay zero. -/
def pad {C : Type*} {h w : ℕ} (zero : C) (padding : ℕ)
    (input : Image C h w) : Image C (h + 2 * padding) (w + 2 * padding) :=
  fun c y x =>
    if hy : padding ≤ y.val ∧ y.val < padding + h then
      if hx : padding ≤ x.val ∧ x.val < padding + w then
        input c ⟨y.val - padding, by omega⟩ ⟨x.val - padding, by omega⟩
      else zero
    else zero

theorem pad_inside {C : Type*} {h w : ℕ} (zero : C) (padding : ℕ)
    (input : Image C h w) (c : Fin 3) (y : Fin h) (x : Fin w) :
    pad zero padding input c ⟨padding + y.val, by omega⟩
      ⟨padding + x.val, by omega⟩ = input c y x := by
  simp [pad, y.isLt, x.isLt]

theorem pad_top {C : Type*} {h w : ℕ} (zero : C) (padding : ℕ)
    (input : Image C h w) (c : Fin 3) (y : Fin (h + 2 * padding))
    (x : Fin (w + 2 * padding)) (hy : y.val < padding) :
    pad zero padding input c y x = zero := by
  simp [pad, Nat.not_le.mpr hy]

/-- A non-resizing crop. Bounds exclude extrapolation or interpolation. -/
def crop {C : Type*} {h w : ℕ} (input : Image C h w)
    (size x y : ℕ) (hx : x + size ≤ w) (hy : y + size ≤ h) : Image C size size :=
  fun c row col => input c ⟨y + row.val, by omega⟩ ⟨x + col.val, by omega⟩

structure Generator (G : Type*) where
  /-- The binary64 scalar returned by torch.uniform(). -/
  uniform : G → BinaryFloat.Word BinaryFloat.binary64 × G
  /-- torch.random(0, upper), including both endpoints. -/
  offset : (upper : ℕ) → G → Fin (upper + 1) × G

inductive Request where
  | uniform
  | integer (lower upper : ℕ)
  deriving DecidableEq, Repr

structure Result (C G : Type*) where
  image : Image C 32 32
  state : G
  requests : List Request

def half64 : BinaryFloat.Word BinaryFloat.binary64 := 0x3fe0000000000000

/-- The 32×32 path has padded dimensions 40×40, so RandomCrop does
not take its equal-size early return. Its two integer calls use [0,8]. -/
def training {C S G : Type*} (ops : Arithmetic C S) (constants : Normalization S)
    (zero : C) (g : Generator G) (input : Image C 32 32) (state : G) : Result C G :=
  let normalized := normalize ops constants input
  let flip := g.uniform state
  let flipped := if BinaryFloat.lt64 flip.1 half64 then horizontalFlip normalized else normalized
  let padded := pad zero 4 flipped
  let x := g.offset 8 flip.2
  let y := g.offset 8 x.2
  ⟨crop padded 32 x.1.val y.1.val (by omega) (by omega),
    y.2, [.uniform, .integer 0 8, .integer 0 8]⟩

def validation {C S G : Type*} (ops : Arithmetic C S) (constants : Normalization S)
    (input : Image C 32 32) (state : G) : Result C G :=
  ⟨normalize ops constants input, state, []⟩

theorem training_state {C S G : Type*} (ops : Arithmetic C S)
    (constants : Normalization S) (zero : C) (g : Generator G)
    (input : Image C 32 32) (state : G) :
    (training ops constants zero g input state).state =
      (g.offset 8 (g.offset 8 (g.uniform state).2).2).2 := rfl

theorem training_requests {C S G : Type*} (ops : Arithmetic C S)
    (constants : Normalization S) (zero : C) (g : Generator G)
    (input : Image C 32 32) (state : G) :
    (training ops constants zero g input state).requests =
      [.uniform, .integer 0 8, .integer 0 8] := rfl

theorem validation_no_draw {C S G : Type*} (ops : Arithmetic C S)
    (constants : Normalization S) (input : Image C 32 32) (state : G) :
    (validation ops constants input state).state = state ∧
      (validation ops constants input state).requests = [] := ⟨rfl, rfl⟩

end AdamW.ImagePreprocessing
