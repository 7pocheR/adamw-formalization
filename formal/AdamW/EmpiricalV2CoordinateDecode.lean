import AdamW.EmpiricalV2RationalDecode
import AdamW.ExecutionCoordinates

/-!
# Declared nominal coordinates and signed decimal tokens

Structural reading retains the nominal rational, verbatim token, relation tag
and all expected binary64 bits. Decimal reading uses the proved unsigned
parser, adds the optional leading sign, and checks the format's restrictions
on leading zeros in the whole part and exponent. Fraction digits retain their
original order, including trailing zeros. Negative zero is not collapsed.

The finite check below proves nearest-even rounding after reflecting negative
tokens and words to nonnegative magnitudes. It checks a supplied expected word;
it does not assume native option parsing or assert that an experiment ran.
Completeness of the finite rounding check for the quantified rounding
specification is not established here. This is not the complete Expected
document decoder or its diagnostic report.
-/

namespace AdamW.EmpiricalV2

open Execution.Coordinates

inductive CoordinateRelation where
  | exact | approximate
  deriving DecidableEq, Repr

structure CoordinateRecord where
  nominal : Rat
  token : String
  relation : CoordinateRelation
  expected : Scalar
  deriving DecidableEq, Repr

structure SignedDecimal where
  sign : ExponentSign
  magnitude : DecimalToken
  deriving DecidableEq, Repr

def SignedDecimal.negative (t : SignedDecimal) : Bool :=
  match t.sign with | .minus => true | _ => false

def SignedDecimal.value (t : SignedDecimal) : Rat :=
  if t.negative then -t.magnitude.value else t.magnitude.value

def SignedDecimal.render (t : SignedDecimal) : String :=
  String.ofList (t.sign.chars ++ t.magnitude.chars)

def SignedDecimal.positiveWord (t : SignedDecimal) (w : Scalar) : Scalar :=
  if t.negative then BinaryFloat.flipSign w else w

end AdamW.EmpiricalV2

namespace AdamW.EmpiricalV2.Decode

open EmpiricalWire Execution.Coordinates

def CoordinateDigits (t : DecimalToken) : Prop :=
  NatText (String.ofList t.whole.chars) ∧
    match t.exponent with
    | none => True
    | some e => NatText (String.ofList e.digits.chars)

instance (t : DecimalToken) : Decidable (CoordinateDigits t) := by
  unfold CoordinateDigits
  cases t.exponent <;> infer_instance

def readCoordinateToken (text : String) : Option SignedDecimal := do
  let signed := readSign text.toList
  let magnitude ← keep CoordinateDigits (parse (String.ofList signed.2))
  some ⟨signed.1, magnitude⟩

theorem readCoordinateToken_eq_some (text : String) (t : SignedDecimal) :
    readCoordinateToken text = some t ↔
      (readSign text.toList).1 = t.sign ∧
      parse (String.ofList (readSign text.toList).2) = some t.magnitude ∧
      CoordinateDigits t.magnitude := by
  constructor
  · intro h
    unfold readCoordinateToken at h
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨rfl, (keep_eq_some _ _ _).mp hm⟩
  · rintro ⟨hs, hm, hd⟩
    have hk := (keep_eq_some CoordinateDigits _ _).mpr ⟨hm, hd⟩
    simp only [readCoordinateToken, Option.bind_eq_bind, hk, Option.bind_some, hs]

theorem readCoordinateToken_original (text : String) (t : SignedDecimal)
    (h : readCoordinateToken text = some t) : t.render = text := by
  obtain ⟨hs, hm, _⟩ := (readCoordinateToken_eq_some _ _).mp h
  have hr := (parse_eq_some_iff _ _).mp hm
  have hc : (readSign text.toList).2 = t.magnitude.chars := by
    simpa [DecimalToken.render] using congrArg String.toList hr
  have entire := readSign_spec text.toList
  rw [hs, hc] at entire
  simpa [SignedDecimal.render] using congrArg String.ofList entire

def readCoordinateRelation : V → Option CoordinateRelation
  | .string "exact" => some .exact
  | .string "approximate" => some .approximate
  | _ => none

def coordinateKeys : List String := ["expected", "nominal", "relation", "token"]

def readCoordinateRecord (v : V) : Option CoordinateRecord := do
  let members ← closedObject coordinateKeys v
  let expected ← memberRead members "expected" readM
  let nominal ← memberRead members "nominal" readQ
  let relation ← memberRead members "relation" readCoordinateRelation
  let token ← memberRead members "token" readString
  some ⟨nominal, token, relation, expected⟩

def CoordinateFields (v : V) (c : CoordinateRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = coordinateKeys ∧
    canonical v = true ∧
    memberRead members "expected" readM = some c.expected ∧
    memberRead members "nominal" readQ = some c.nominal ∧
    memberRead members "relation" readCoordinateRelation = some c.relation ∧
    memberRead members "token" readString = some c.token

theorem readCoordinateRecord_eq_some (v : V) (c : CoordinateRecord) :
    readCoordinateRecord v = some c ↔ CoordinateFields v c := by
  constructor
  · intro h
    unfold readCoordinateRecord at h
    obtain ⟨members, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, ha, hb, hd, he⟩
  · rintro ⟨members, hv, hk, hc, he, hn, hr, ht⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    simp only [readCoordinateRecord, Option.bind_eq_bind, hm, Option.bind_some,
      he, hn, hr, ht]

theorem readCoordinateRecord_original (v : V) (c : CoordinateRecord)
    (h : readCoordinateRecord v = some c) :
    field? v "expected" = some (writeM c.expected) ∧
      field? v "token" = some (.string c.token) := by
  obtain ⟨members, hv, _, _, he, _, _, ht⟩ :=
    (readCoordinateRecord_eq_some _ _).mp h
  obtain ⟨wordSyntax, hw, hread⟩ := fieldsRead hv he
  obtain ⟨tokenSyntax, hs, htoken⟩ := fieldsRead hv ht
  have hm := (readM_eq_some _ _).mp hread
  have ht : tokenSyntax = .string c.token := by
    cases tokenSyntax <;> simp_all [readString, string?]
  exact ⟨hw.trans (congrArg some hm), hs.trans (congrArg some ht)⟩

def relationHolds (c : CoordinateRecord) (t : SignedDecimal) : Prop :=
  match c.relation with
  | .exact => t.value = c.nominal
  | .approximate => t.value ≠ c.nominal

instance (c : CoordinateRecord) (t : SignedDecimal) : Decidable (relationHolds c t) := by
  unfold relationHolds
  cases c.relation <;> infer_instance

/-- Largest finite binary64 magnitude, not the overflow rounding threshold. -/
def coordinateMax : Rat := (2 - (2 : Rat) ^ (-52 : Int)) * (2 : Rat) ^ (1023 : Int)

def coordinateCheck (c : CoordinateRecord) (t : SignedDecimal) : Prop :=
  0 ≤ t.magnitude.value ∧ t.magnitude.value ≤ coordinateMax ∧
    relationHolds c t ∧ CheckNearestEven t.magnitude.value (t.positiveWord c.expected)

instance (c : CoordinateRecord) (t : SignedDecimal) : Decidable (coordinateCheck c t) := by
  unfold coordinateCheck
  infer_instance

def checkCoordinate (c : CoordinateRecord) : Option SignedDecimal :=
  keep (coordinateCheck c) (readCoordinateToken c.token)

theorem checkCoordinate_eq_some (c : CoordinateRecord) (t : SignedDecimal) :
    checkCoordinate c = some t ↔
      readCoordinateToken c.token = some t ∧ coordinateCheck c t :=
  keep_eq_some _ _ _

theorem checkCoordinate_original (c : CoordinateRecord) (t : SignedDecimal)
    (h : checkCoordinate c = some t) : t.render = c.token ∧ relationHolds c t :=
  ⟨readCoordinateToken_original _ _ ((checkCoordinate_eq_some _ _).mp h).1,
    ((checkCoordinate_eq_some _ _).mp h).2.2.2.1⟩

/-- Rounding and sign are stated on the actual expected word, not merely its
absolute value. In particular this retains the sign of zero. -/
structure SignedNearest (t : SignedDecimal) (w : Scalar) : Prop where
  sign : (BinaryFloat.unpack w).sign = if t.negative then .negative else .positive
  finite : BinaryFloat.exponentField w < 2047
  nearest : ∀ v, BinaryFloat.toRat w = some v → ∀ (w' : Scalar) v',
    BinaryFloat.toRat w' = some v' → |v - t.value| ≤ |v' - t.value|
  tiesToEven : ∀ v, BinaryFloat.toRat w = some v → ∀ (w' : Scalar) v',
    BinaryFloat.toRat w' = some v' → v' ≠ v →
      |v' - t.value| = |v - t.value| →
        fieldSignificand (BinaryFloat.unpack w) % 2 = 0

private theorem negative_distance (v x : Rat) : |-v - x| = |v - -x| := by
  rw [show -v - x = -(v - -x) by ring, abs_neg]

theorem signedNearest_of_check (t : SignedDecimal) (w : Scalar)
    (h : CheckNearestEven t.magnitude.value (t.positiveWord w)) : SignedNearest t w := by
  have hn := nearestEven_of_check h
  cases negative : t.negative with
  | false =>
      have hp : t.positiveWord w = w := by simp [SignedDecimal.positiveWord, negative]
      rw [hp] at hn
      refine ⟨?_, hn.finite, ?_, ?_⟩
      · simpa [negative] using hn.positive
      · simpa [SignedDecimal.value, negative] using hn.nearest
      · simpa [SignedDecimal.value, negative] using hn.tiesToEven
  | true =>
      have hp : t.positiveWord w = BinaryFloat.flipSign w := by
        simp [SignedDecimal.positiveWord, negative]
      rw [hp] at hn
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hs := hn.positive
        simp only [BinaryFloat.unpack_flipSign, BinaryFloat.Fields.flipSign] at hs
        cases sign : (BinaryFloat.unpack w).sign <;> simp_all
      · simpa only [(BinaryFloat.flipSign_preserves_fields w).1] using hn.finite
      · intro v hv w' v' hv'
        have hval : BinaryFloat.toRat (BinaryFloat.flipSign w) = some (-v) := by
          rw [BinaryFloat.toRat_flipSign, hv]; rfl
        have hval' : BinaryFloat.toRat (BinaryFloat.flipSign w') = some (-v') := by
          rw [BinaryFloat.toRat_flipSign, hv']; rfl
        have hh := hn.nearest (-v) hval (BinaryFloat.flipSign w') (-v') hval'
        simpa [SignedDecimal.value, negative, negative_distance] using hh
      · intro v hv w' v' hv' hne heq
        have hval : BinaryFloat.toRat (BinaryFloat.flipSign w) = some (-v) := by
          rw [BinaryFloat.toRat_flipSign, hv]; rfl
        have hval' : BinaryFloat.toRat (BinaryFloat.flipSign w') = some (-v') := by
          rw [BinaryFloat.toRat_flipSign, hv']; rfl
        have hne' : -v' ≠ -v := by intro he; exact hne (neg_injective he)
        have heq' : |-v' - t.magnitude.value| = |-v - t.magnitude.value| := by
          simpa [SignedDecimal.value, negative, negative_distance] using heq
        have hh := hn.tiesToEven (-v) hval (BinaryFloat.flipSign w') (-v') hval' hne' heq'
        simpa [fieldSignificand, BinaryFloat.Fields.flipSign] using hh

theorem checkCoordinate_rounding (c : CoordinateRecord) (t : SignedDecimal)
    (h : checkCoordinate c = some t) : SignedNearest t c.expected :=
  signedNearest_of_check t c.expected ((checkCoordinate_eq_some _ _).mp h).2.2.2.2

/-- Compose structural reading with the finite numerical check. The original
record is returned unchanged alongside its parsed decimal token. -/
def readCheckedCoordinate (v : V) : Option (CoordinateRecord × SignedDecimal) := do
  let c ← readCoordinateRecord v
  let t ← checkCoordinate c
  some (c, t)

theorem readCheckedCoordinate_eq_some (v : V) (c : CoordinateRecord) (t : SignedDecimal) :
    readCheckedCoordinate v = some (c, t) ↔
      CoordinateFields v c ∧ readCoordinateToken c.token = some t ∧ coordinateCheck c t := by
  constructor
  · intro h
    unfold readCheckedCoordinate at h
    obtain ⟨c', hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t', ht, h⟩ := Option.bind_eq_some_iff.mp h
    have he := Option.some.inj h
    cases he
    exact ⟨(readCoordinateRecord_eq_some _ _).mp hc,
      (checkCoordinate_eq_some _ _).mp ht⟩
  · rintro ⟨hc, ht, hk⟩
    have hc' := (readCoordinateRecord_eq_some _ _).mpr hc
    have ht' := (checkCoordinate_eq_some _ _).mpr ⟨ht, hk⟩
    simp only [readCheckedCoordinate, Option.bind_eq_bind, hc', ht', Option.bind_some]

theorem readCheckedCoordinate_sound (v : V) (c : CoordinateRecord) (t : SignedDecimal)
    (h : readCheckedCoordinate v = some (c, t)) :
    CoordinateFields v c ∧ t.render = c.token ∧ relationHolds c t ∧
      SignedNearest t c.expected ∧ field? v "expected" = some (writeM c.expected) := by
  obtain ⟨hc, ht, hk⟩ := (readCheckedCoordinate_eq_some _ _ _).mp h
  have checked := (checkCoordinate_eq_some _ _).mpr ⟨ht, hk⟩
  exact ⟨hc, readCoordinateToken_original _ _ ht, hk.2.2.1,
    checkCoordinate_rounding _ _ checked,
    (readCoordinateRecord_original _ _ ((readCoordinateRecord_eq_some _ _).mpr hc)).1⟩

end AdamW.EmpiricalV2.Decode
