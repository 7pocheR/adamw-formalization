import AdamW.EmpiricalTensor.Words

/-! Layout validity and exact access into complete supplied storage. -/

namespace AdamW.EmpiricalTensor

structure Descriptor where
  dtype : DType
  shape : List Nat
  strides : List Nat
  storageOffset : Nat
  storageElements : Nat
  deriving DecidableEq, Repr

structure Tensor where
  descriptor : Descriptor
  storage : List Byte
  deriving DecidableEq, Repr

/-- Last dimension varies fastest; no storage reordering is performed. -/
def logicalIndices : List Nat → List (List Nat)
  | [] => [[]]
  | d :: ds => (List.range d).flatMap fun i => (logicalIndices ds).map (i :: ·)

def InShape : List Nat → List Nat → Prop
  | [], [] => True
  | d :: ds, i :: js => i < d ∧ InShape ds js
  | _, _ => False

instance inShapeDecidable : (shape index : List Nat) → Decidable (InShape shape index)
  | [], [] => isTrue True.intro
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id
  | _ :: ds, _ :: js => by
      haveI := inShapeDecidable ds js
      unfold InShape
      infer_instance

theorem mem_logicalIndices_iff (shape index : List Nat) :
    index ∈ logicalIndices shape ↔ InShape shape index := by
  induction shape generalizing index with
  | nil => cases index <;> simp [logicalIndices, InShape]
  | cons d ds ih =>
      cases index with
      | nil => simp [logicalIndices, InShape]
      | cons i js =>
          simp [logicalIndices, InShape, List.mem_flatMap, List.mem_map, ih]

private theorem length_prepend_blocks (heads : List Nat) (tails : List (List Nat)) :
    (heads.flatMap fun i => tails.map (i :: ·)).length = heads.length * tails.length := by
  induction heads with
  | nil => simp
  | cons i rest ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem logicalIndices_length (shape : List Nat) :
    (logicalIndices shape).length = shape.prod := by
  induction shape with
  | nil => rfl
  | cons d ds ih =>
      simp only [logicalIndices, length_prepend_blocks, List.length_range, ih, List.prod_cons]

theorem inShape_length {shape index : List Nat} (h : InShape shape index) :
    index.length = shape.length := by
  induction shape generalizing index with
  | nil => cases index <;> simp_all [InShape]
  | cons d ds ih =>
      cases index with
      | nil => cases h
      | cons i js => simpa using congrArg Nat.succ (ih h.2)

def logicalIndex (shape : List Nat) (p : Fin shape.prod) : List Nat :=
  (logicalIndices shape).get ⟨p.val, by rw [logicalIndices_length]; exact p.isLt⟩

theorem logicalIndex_mem (shape : List Nat) (p : Fin shape.prod) :
    logicalIndex shape p ∈ logicalIndices shape :=
  List.get_mem _ _

theorem logicalIndex_inShape (shape : List Nat) (p : Fin shape.prod) :
    InShape shape (logicalIndex shape p) :=
  (mem_logicalIndices_iff _ _).mp (logicalIndex_mem shape p)

theorem logicalIndex_covers {shape index : List Nat} (hi : InShape shape index) :
    ∃ p : Fin shape.prod, logicalIndex shape p = index := by
  rcases List.mem_iff_get.mp ((mem_logicalIndices_iff _ _).mpr hi) with ⟨p, hp⟩
  refine ⟨⟨p.val, by simpa only [logicalIndices_length] using p.isLt⟩, ?_⟩
  exact hp

/-- Zip-with sum implements the format's dimensionwise address expression.
Validity separately requires equal shape/stride lengths. -/
def address (descriptor : Descriptor) (index : List Nat) : Nat :=
  descriptor.storageOffset - 1 +
    (List.zipWith (· * ·) index descriptor.strides).sum

def StorageInBounds (t : Tensor) : Prop :=
  ∀ index ∈ logicalIndices t.descriptor.shape,
    address t.descriptor index < t.descriptor.storageElements

instance (t : Tensor) : Decidable (StorageInBounds t) := by
  unfold StorageInBounds
  infer_instance

def WellFormed (t : Tensor) : Prop :=
  0 < t.descriptor.shape.length ∧
  t.descriptor.strides.length = t.descriptor.shape.length ∧
  0 < t.descriptor.storageOffset ∧
  t.storage.length = t.descriptor.dtype.width * t.descriptor.storageElements ∧
  StorageInBounds t

instance (t : Tensor) : Decidable (WellFormed t) := by
  unfold WellFormed
  infer_instance

structure CheckedTensor where
  raw : Tensor
  valid : WellFormed raw

inductive LayoutError where
  | emptyRank | strideLength | zeroOffset | byteLength | addressedBounds
  deriving DecidableEq, Repr

/-- Local component diagnostics, not the versioned whole-document Report. -/
def validate (t : Tensor) : Except LayoutError CheckedTensor :=
  if hr : 0 < t.descriptor.shape.length then
    if hs : t.descriptor.strides.length = t.descriptor.shape.length then
      if ho : 0 < t.descriptor.storageOffset then
        if hb : t.storage.length = t.descriptor.dtype.width * t.descriptor.storageElements then
          if ha : StorageInBounds t then
            .ok ⟨t, hr, hs, ho, hb, ha⟩
          else .error .addressedBounds
        else .error .byteLength
      else .error .zeroOffset
    else .error .strideLength
  else .error .emptyRank

theorem validate_complete (t : Tensor) (h : WellFormed t) :
    validate t = .ok ⟨t, h⟩ := by
  rcases h with ⟨hr, hs, ho, hb, ha⟩
  simp [validate, hr, hs, ho, hb, ha]

theorem validate_preserves {t : Tensor} {checked : CheckedTensor}
    (h : validate t = .ok checked) : checked.raw = t := by
  unfold validate at h
  split_ifs at h <;> cases h <;> rfl

theorem validate_sound {t : Tensor} {checked : CheckedTensor}
    (h : validate t = .ok checked) : WellFormed t := by
  rw [← validate_preserves h]
  exact checked.valid

theorem validate_accepts_iff (t : Tensor) :
    (∃ checked, validate t = .ok checked) ↔ WellFormed t :=
  ⟨fun ⟨_, h⟩ => validate_sound h, fun h => ⟨⟨t, h⟩, validate_complete t h⟩⟩

theorem validate_preserves_descriptor_storage {t : Tensor} {checked : CheckedTensor}
    (h : validate t = .ok checked) :
    checked.raw.descriptor = t.descriptor ∧ checked.raw.storage = t.storage := by
  rw [validate_preserves h]
  exact ⟨rfl, rfl⟩

/-- Contiguity is an equality of flattened addresses, including vacuous empty views. -/
def Contiguous (t : Tensor) : Prop :=
  ∀ p : Fin t.descriptor.shape.prod,
    address t.descriptor (logicalIndex t.descriptor.shape p) =
      t.descriptor.storageOffset - 1 + p.val

instance (t : Tensor) : Decidable (Contiguous t) := by
  unfold Contiguous
  infer_instance

theorem contiguous_of_numel_zero (t : Tensor) (h : t.descriptor.shape.prod = 0) :
    Contiguous t := by
  intro p
  have hp := p.isLt
  omega

theorem bounds_of_numel_zero (t : Tensor) (h : t.descriptor.shape.prod = 0) :
    StorageInBounds t := by
  have he : logicalIndices t.descriptor.shape = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [logicalIndices_length, h]
  intro index hi
  rw [he] at hi
  cases hi

theorem wellFormed_empty_storage (descriptor : Descriptor)
    (hr : 0 < descriptor.shape.length)
    (hs : descriptor.strides.length = descriptor.shape.length)
    (ho : 0 < descriptor.storageOffset)
    (hz : descriptor.shape.prod = 0)
    (he : descriptor.storageElements = 0) :
    WellFormed ⟨descriptor, []⟩ := by
  refine ⟨hr, hs, ho, ?_, bounds_of_numel_zero _ hz⟩
  simp [he]

/-- The complete original blob remains stored; this function selects a slice only. -/
def elementBytes (t : Tensor) (elementAddress : Nat) : List Byte :=
  (t.storage.drop (t.descriptor.dtype.width * elementAddress)).take t.descriptor.dtype.width

theorem elementBytes_getElem? (t : Tensor) (elementAddress byte : Nat)
    (hbyte : byte < t.descriptor.dtype.width) :
    (elementBytes t elementAddress)[byte]? =
      t.storage[t.descriptor.dtype.width * elementAddress + byte]? := by
  unfold elementBytes
  rw [List.getElem?_take_of_lt hbyte, List.getElem?_drop]

theorem elementBytes_length (t : Tensor) (h : WellFormed t) (elementAddress : Nat)
    (ha : elementAddress < t.descriptor.storageElements) :
    (elementBytes t elementAddress).length = t.descriptor.dtype.width := by
  have hlen := h.2.2.2.1
  have hstep : elementAddress + 1 ≤ t.descriptor.storageElements := by omega
  have hm := Nat.mul_le_mul_left t.descriptor.dtype.width hstep
  have hs : t.descriptor.dtype.width ≤
      t.storage.length - t.descriptor.dtype.width * elementAddress := by
    rw [hlen]
    simp only [Nat.mul_add, Nat.mul_one] at hm
    omega
  simp only [elementBytes, List.length_take, List.length_drop]
  exact Nat.min_eq_left hs

theorem elementBytes_logical_length (checked : CheckedTensor) (index : List Nat)
    (hi : InShape checked.raw.descriptor.shape index) :
    (elementBytes checked.raw (address checked.raw.descriptor index)).length =
      checked.raw.descriptor.dtype.width :=
  elementBytes_length _ checked.valid _ (checked.valid.2.2.2.2 index
    ((mem_logicalIndices_iff _ _).mpr hi))

theorem contiguous_elementBytes (t : Tensor) (hc : Contiguous t)
    (p : Fin t.descriptor.shape.prod) :
    elementBytes t (address t.descriptor (logicalIndex t.descriptor.shape p)) =
      (t.storage.drop (t.descriptor.dtype.width *
        (t.descriptor.storageOffset - 1 + p.val))).take t.descriptor.dtype.width := by
  rw [hc p]
  rfl

theorem contiguous_byte_location (t : Tensor) (hc : Contiguous t)
    (p : Fin t.descriptor.shape.prod) (byte : Nat)
    (hb : byte < t.descriptor.dtype.width) :
    (elementBytes t (address t.descriptor (logicalIndex t.descriptor.shape p)))[byte]? =
      t.storage[t.descriptor.dtype.width *
        (t.descriptor.storageOffset - 1 + p.val) + byte]? := by
  rw [elementBytes_getElem? _ _ _ hb, hc p]

end AdamW.EmpiricalTensor
