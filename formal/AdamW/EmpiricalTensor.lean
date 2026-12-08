import AdamW.EmpiricalTensor.Layout

/-!
# Checked exact access to supplied empirical tensor storage

The input is an already represented descriptor and blob, not JSON or a verified
external reference. These local results are not a whole-document wire Report.
-/

namespace AdamW.EmpiricalTensor

inductive ErrorReason where
  | missingTensor | logicalBounds | storageBounds | elementByteLength
  | nonFinite | nonIntegral | nativeRange | unsupportedLayout
  deriving DecidableEq, Repr

structure IndexedError where
  index : List Nat
  reason : ErrorReason
  deriving DecidableEq, Repr

def readElement (t : Tensor) (index : List Nat) :
    Except IndexedError (Element t.descriptor.dtype) :=
  if InShape t.descriptor.shape index then
    if address t.descriptor index < t.descriptor.storageElements then
      match decodeElement t.descriptor.dtype (elementBytes t (address t.descriptor index)) with
      | some word => .ok word
      | none => .error ⟨index, .elementByteLength⟩
    else .error ⟨index, .storageBounds⟩
  else .error ⟨index, .logicalBounds⟩

theorem readElement_eq_ok_iff (t : Tensor) (index : List Nat)
    (word : Element t.descriptor.dtype) :
    readElement t index = .ok word ↔
      InShape t.descriptor.shape index ∧
      address t.descriptor index < t.descriptor.storageElements ∧
      decodeElement t.descriptor.dtype (elementBytes t (address t.descriptor index)) =
        some word := by
  by_cases hi : InShape t.descriptor.shape index
  · by_cases ha : address t.descriptor index < t.descriptor.storageElements
    · cases hd : decodeElement t.descriptor.dtype
        (elementBytes t (address t.descriptor index)) <;>
        simp [readElement, hi, ha, hd]
    · simp [readElement, hi, ha]
  · simp [readElement, hi]

/-- Both numerical word and reconstructible bytes come from the original slice. -/
theorem readElement_sound {t : Tensor} {index : List Nat}
    {word : Element t.descriptor.dtype} (h : readElement t index = .ok word) :
    InShape t.descriptor.shape index ∧
    address t.descriptor index < t.descriptor.storageElements ∧
    word.toNat = littleEndian (elementBytes t (address t.descriptor index)) ∧
    encodeLittleEndian t.descriptor.dtype.width word.toNat =
      elementBytes t (address t.descriptor index) := by
  rcases (readElement_eq_ok_iff _ _ _).mp h with ⟨hi, ha, hd⟩
  exact ⟨hi, ha, (decodeElement_sound hd).2⟩

theorem readElement_original_byte {t : Tensor} {index : List Nat}
    {word : Element t.descriptor.dtype} (h : readElement t index = .ok word)
    (byte : Nat) (hb : byte < t.descriptor.dtype.width) :
    (encodeLittleEndian t.descriptor.dtype.width word.toNat)[byte]? =
      t.storage[t.descriptor.dtype.width * address t.descriptor index + byte]? := by
  rw [(readElement_sound h).2.2.2]
  exact elementBytes_getElem? _ _ _ hb

theorem readElement_checked (checked : CheckedTensor) (index : List Nat)
    (hi : InShape checked.raw.descriptor.shape index) :
    readElement checked.raw index =
      .ok (wordOfBytes checked.raw.descriptor.dtype
        (elementBytes checked.raw (address checked.raw.descriptor index))
        (elementBytes_logical_length checked index hi)) := by
  apply (readElement_eq_ok_iff _ _ _).mpr
  refine ⟨hi, checked.valid.2.2.2.2 index ((mem_logicalIndices_iff _ _).mpr hi), ?_⟩
  simp [decodeElement, elementBytes_logical_length checked index hi]

theorem readElement_logical_rejection (t : Tensor) (index : List Nat)
    (hi : ¬ InShape t.descriptor.shape index) :
    readElement t index = .error ⟨index, .logicalBounds⟩ := by
  simp [readElement, hi]

theorem readElement_storage_rejection (t : Tensor) (index : List Nat)
    (hi : InShape t.descriptor.shape index)
    (ha : t.descriptor.storageElements ≤ address t.descriptor index) :
    readElement t index = .error ⟨index, .storageBounds⟩ := by
  simp [readElement, hi, Nat.not_lt.mpr ha]

theorem readElement_error_index {t : Tensor} {index : List Nat} {error : IndexedError}
    (h : readElement t index = .error error) : error.index = index := by
  by_cases hi : InShape t.descriptor.shape index
  · by_cases ha : address t.descriptor index < t.descriptor.storageElements
    · cases hd : decodeElement t.descriptor.dtype
        (elementBytes t (address t.descriptor index)) with
      | none =>
          have he : (⟨index, .elementByteLength⟩ : IndexedError) = error := by
            simpa [readElement, hi, ha, hd] using h
          exact (congrArg IndexedError.index he).symm
      | some word => simp [readElement, hi, ha, hd] at h
    · have he : (⟨index, .storageBounds⟩ : IndexedError) = error := by
        simpa [readElement, hi, ha] using h
      exact (congrArg IndexedError.index he).symm
  · have he : (⟨index, .logicalBounds⟩ : IndexedError) = error := by
      simpa [readElement, hi] using h
    exact (congrArg IndexedError.index he).symm

def initialRead (t : Tensor) (index : List Nat) :
    Except IndexedError (Element t.descriptor.dtype) :=
  if Contiguous t then readElement t index else .error ⟨index, .unsupportedLayout⟩

theorem initialRead_contiguous (t : Tensor) (index : List Nat) (hc : Contiguous t) :
    initialRead t index = readElement t index := by simp [initialRead, hc]

theorem initialRead_noncontiguous (t : Tensor) (index : List Nat) (hc : ¬ Contiguous t) :
    initialRead t index = .error ⟨index, .unsupportedLayout⟩ := by
  simp [initialRead, hc]

theorem readElement_contiguous_original_byte {t : Tensor} (hc : Contiguous t)
    (p : Fin t.descriptor.shape.prod) {word : Element t.descriptor.dtype}
    (h : readElement t (logicalIndex t.descriptor.shape p) = .ok word)
    (byte : Nat) (hb : byte < t.descriptor.dtype.width) :
    (encodeLittleEndian t.descriptor.dtype.width word.toNat)[byte]? =
      t.storage[t.descriptor.dtype.width *
        (t.descriptor.storageOffset - 1 + p.val) + byte]? := by
  rw [readElement_original_byte h byte hb, hc p]

/-- Integrality is checked after exact finite interpretation, never by rounding. -/
def integerValue (dtype : DType) (word : Element dtype) : Except ErrorReason Int :=
  match elementRat dtype word with
  | none => .error .nonFinite
  | some q => if q.den = 1 then .ok q.num else .error .nonIntegral

theorem integerValue_eq_ok_iff (dtype : DType) (word : Element dtype) (z : Int) :
    integerValue dtype word = .ok z ↔ elementRat dtype word = some (z : Rat) := by
  cases hq : elementRat dtype word with
  | none => simp [integerValue, hq]
  | some q =>
      by_cases hd : q.den = 1
      · have hv : (q.num : Rat) = q := Rat.coe_int_num_of_den_eq_one hd
        simp only [integerValue, hq, if_pos hd, Except.ok.injEq, Option.some.injEq]
        constructor
        · intro hz
          rw [← hz]
          exact hv.symm
        · intro hz
          have hn := congrArg Rat.num hz
          simpa only [Rat.num_intCast] using hn
      · have hn : q ≠ (z : Rat) := by
          intro he
          apply hd
          rw [he, Rat.den_intCast]
        simp [integerValue, hq, hd, hn]

theorem integerValue_nonfinite (dtype : DType) (word : Element dtype)
    (h : elementRat dtype word = none) :
    integerValue dtype word = .error .nonFinite := by
  simp [integerValue, h]

theorem integerValue_nonintegral (dtype : DType) (word : Element dtype) (q : Rat)
    (h : elementRat dtype word = some q) (hd : q.den ≠ 1) :
    integerValue dtype word = .error .nonIntegral := by
  simp [integerValue, h, hd]

theorem integerValue_int32 (word : Element .int32) :
    integerValue .int32 word = .ok (signedInteger word) :=
  (integerValue_eq_ok_iff _ _ _).mpr rfl

theorem integerValue_int64 (word : Element .int64) :
    integerValue .int64 word = .ok (signedInteger word) :=
  (integerValue_eq_ok_iff _ _ _).mpr rfl

/-- The stored native value is one-based; the returned finite index is zero-based. -/
def integerIndex (size : Nat) (z : Int) : Except ErrorReason (Fin size) :=
  if h : 1 ≤ z ∧ z ≤ (size : Int) then
    .ok ⟨(z - 1).toNat, by omega⟩
  else .error .nativeRange

theorem integerIndex_eq_ok_iff (size : Nat) (z : Int) (index : Fin size) :
    integerIndex size z = .ok index ↔ z = (index.val : Int) + 1 := by
  unfold integerIndex
  split_ifs with h
  · constructor
    · intro he
      cases he
      dsimp
      omega
    · intro hz
      apply congrArg Except.ok
      apply Fin.ext
      dsimp
      omega
  · constructor
    · intro he
      cases he
    · intro hz
      have hi := index.isLt
      exact False.elim (h (by constructor <;> omega))

theorem integerIndex_range_rejection (size : Nat) (z : Int)
    (h : ¬ (1 ≤ z ∧ z ≤ (size : Int))) :
    integerIndex size z = .error .nativeRange := by simp [integerIndex, h]

def nativeIndex (dtype : DType) (size : Nat) (index : List Nat) (word : Element dtype) :
    Except IndexedError (Fin size) :=
  match integerValue dtype word with
  | .error reason => .error ⟨index, reason⟩
  | .ok z =>
      match integerIndex size z with
      | .error reason => .error ⟨index, reason⟩
      | .ok k => .ok k

theorem nativeIndex_numeric_rejection (dtype : DType) (size : Nat) (index : List Nat)
    (word : Element dtype) (reason : ErrorReason)
    (h : integerValue dtype word = .error reason) :
    nativeIndex dtype size index word = .error ⟨index, reason⟩ := by
  simp [nativeIndex, h]

theorem nativeIndex_range_rejection (dtype : DType) (size : Nat) (index : List Nat)
    (word : Element dtype) (z : Int)
    (hv : elementRat dtype word = some (z : Rat))
    (hr : ¬ (1 ≤ z ∧ z ≤ (size : Int))) :
    nativeIndex dtype size index word = .error ⟨index, .nativeRange⟩ := by
  have hi := (integerValue_eq_ok_iff dtype word z).mpr hv
  simp [nativeIndex, hi, integerIndex_range_rejection size z hr]

theorem nativeIndex_error_index {dtype : DType} {size : Nat} {index : List Nat}
    {word : Element dtype} {error : IndexedError}
    (h : nativeIndex dtype size index word = .error error) : error.index = index := by
  cases hv : integerValue dtype word with
  | error reason =>
      have he : (⟨index, reason⟩ : IndexedError) = error := by
        simpa [nativeIndex, hv] using h
      exact (congrArg IndexedError.index he).symm
  | ok z =>
      cases hi : integerIndex size z with
      | error reason =>
          have he : (⟨index, reason⟩ : IndexedError) = error := by
            simpa [nativeIndex, hv, hi] using h
          exact (congrArg IndexedError.index he).symm
      | ok k => simp [nativeIndex, hv, hi] at h

theorem nativeIndex_eq_ok_iff (dtype : DType) (size : Nat) (index : List Nat)
    (word : Element dtype) (k : Fin size) :
    nativeIndex dtype size index word = .ok k ↔
      elementRat dtype word = some (((k.val : Int) + 1 : Int) : Rat) := by
  constructor
  · intro h
    cases hv : integerValue dtype word with
    | error reason => simp [nativeIndex, hv] at h
    | ok z =>
        cases hj : integerIndex size z with
        | error reason => simp [nativeIndex, hv, hj] at h
        | ok j =>
            have he : j = k := by simpa [nativeIndex, hv, hj] using h
            subst j
            have hz := (integerIndex_eq_ok_iff size z k).mp hj
            rw [← hz]
            exact (integerValue_eq_ok_iff dtype word z).mp hv
  · intro h
    have hv := (integerValue_eq_ok_iff dtype word ((k.val : Int) + 1)).mpr h
    have hj := (integerIndex_eq_ok_iff size ((k.val : Int) + 1) k).mpr rfl
    simp [nativeIndex, hv, hj]

/-- Numeric consumers use the initial contiguous projection explicitly. -/
def nativeRead (t : Tensor) (size : Nat) (index : List Nat) :
    Except IndexedError (Fin size) :=
  match initialRead t index with
  | .error error => .error error
  | .ok word => nativeIndex t.descriptor.dtype size index word

def optionalNativeRead (t : Option Tensor) (size : Nat) (index : List Nat) :
    Except IndexedError (Fin size) :=
  match t with
  | none => .error ⟨index, .missingTensor⟩
  | some tensor => nativeRead tensor size index

theorem optionalNativeRead_missing (size : Nat) (index : List Nat) :
    optionalNativeRead none size index = .error ⟨index, .missingTensor⟩ := rfl

theorem nativeRead_error_index {t : Tensor} {size : Nat} {index : List Nat}
    {error : IndexedError} (h : nativeRead t size index = .error error) :
    error.index = index := by
  by_cases hc : Contiguous t
  · cases hr : readElement t index with
    | error failure =>
        have he : failure = error := by simpa [nativeRead, initialRead, hc, hr] using h
        rw [← he]
        exact readElement_error_index hr
    | ok word =>
        apply nativeIndex_error_index
        simpa [nativeRead, initialRead, hc, hr] using h
  · have he : (⟨index, .unsupportedLayout⟩ : IndexedError) = error := by
      simpa [nativeRead, initialRead, hc] using h
    exact (congrArg IndexedError.index he).symm

theorem nativeRead_sound {t : Tensor} {size : Nat} {index : List Nat} {k : Fin size}
    (h : nativeRead t size index = .ok k) :
    Contiguous t ∧ ∃ word : Element t.descriptor.dtype,
      readElement t index = .ok word ∧
      encodeLittleEndian t.descriptor.dtype.width word.toNat =
        elementBytes t (address t.descriptor index) ∧
      elementRat t.descriptor.dtype word = some (((k.val : Int) + 1 : Int) : Rat) := by
  by_cases hc : Contiguous t
  · refine ⟨hc, ?_⟩
    cases hr : readElement t index with
    | error error => simp [nativeRead, initialRead, hc, hr] at h
    | ok word =>
        have hn : nativeIndex t.descriptor.dtype size index word = .ok k := by
          simpa [nativeRead, initialRead, hc, hr] using h
        exact ⟨word, rfl, (readElement_sound hr).2.2.2,
          (nativeIndex_eq_ok_iff _ _ _ _ _).mp hn⟩
  · simp [nativeRead, initialRead, hc] at h

/-- One outcome per logical position, including every indexed failure. -/
def scanNative (t : Tensor) (size : Nat) :
    List (List Nat × Except IndexedError (Fin size)) :=
  (logicalIndices t.descriptor.shape).map fun index => (index, nativeRead t size index)

theorem scanNative_length (t : Tensor) (size : Nat) :
    (scanNative t size).length = t.descriptor.shape.prod := by
  simp [scanNative, logicalIndices_length]

theorem scanNative_retains_each (t : Tensor) (size : Nat) (index : List Nat)
    (hi : InShape t.descriptor.shape index) :
    (index, nativeRead t size index) ∈ scanNative t size := by
  apply List.mem_map.mpr
  exact ⟨index, (mem_logicalIndices_iff _ _).mpr hi, rfl⟩

theorem scanNative_first_projection (t : Tensor) (size : Nat) :
    (scanNative t size).map Prod.fst = logicalIndices t.descriptor.shape := by
  simp only [scanNative, List.map_map, Function.comp_def, List.map_id']

/-- Role-specific dtype and shape only; batch positivity and capture evidence are separate. -/
inductive Role where
  | indices (count : Nat)
  | targets (batch : Nat)
  | ranks (batch : Nat)
  | scores (batch classes : Nat)
  | cropScores (batch crops classes : Nat)
  deriving DecidableEq, Repr

def RoleCompatible (descriptor : Descriptor) : Role → Prop
  | .indices count => descriptor.shape = [count]
  | .targets batch => descriptor.dtype = .int32 ∧ descriptor.shape = [batch]
  | .ranks batch => descriptor.dtype = .int64 ∧ descriptor.shape = [batch, 5]
  | .scores batch classes => descriptor.dtype = .binary32 ∧ descriptor.shape = [batch, classes]
  | .cropScores batch crops classes =>
      descriptor.dtype = .binary32 ∧ descriptor.shape = [batch * crops, classes]

instance (descriptor : Descriptor) (role : Role) : Decidable (RoleCompatible descriptor role) := by
  cases role <;> unfold RoleCompatible <;> infer_instance

def checkRole (descriptor : Descriptor) (role : Role) : Bool :=
  decide (RoleCompatible descriptor role)

theorem checkRole_eq_true_iff (descriptor : Descriptor) (role : Role) :
    checkRole descriptor role = true ↔ RoleCompatible descriptor role := by
  simp [checkRole]

end AdamW.EmpiricalTensor
