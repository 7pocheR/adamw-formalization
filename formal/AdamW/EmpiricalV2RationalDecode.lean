import AdamW.EmpiricalV2ExpectedDataDecode

/-!
# Exact integer and rational declarations

The version-2 `Z` reader retains the signed integer represented by canonical
decimal text. A minus sign requires a strictly positive magnitude, so `-0` is
rejected. No plus sign, leading zero or JSON number is accepted.

The `Q` reader retains both supplied integer components and checks a positive
denominator and coprimality before computing their rational quotient. It does
not silently reduce a noncanonical fraction. These readers supply declarations,
not observed floating-point values or evidence of an execution.
-/

namespace AdamW.EmpiricalV2

structure RationalRecord where
  numerator : Int
  denominator : Nat
  deriving DecidableEq, Repr

def RationalRecord.value (r : RationalRecord) : Rat :=
  (r.numerator : Rat) / (r.denominator : Rat)

def RationalRecord.Valid (r : RationalRecord) : Prop :=
  0 < r.denominator ∧ Nat.gcd r.numerator.natAbs r.denominator = 1

instance (r : RationalRecord) : Decidable r.Valid := by
  unfold RationalRecord.Valid
  infer_instance

end AdamW.EmpiricalV2

namespace AdamW.EmpiricalV2.Decode

open EmpiricalWire

/-- Negative syntax must have a positive magnitude. Other syntax is read by
the existing canonical natural-number reader. -/
def readZ : V → Option Int
  | .string text =>
      match text.toList with
      | [] => none
      | c :: rest =>
          if c = '-' then
            (readP (.string (String.ofList rest))).map (fun n : Nat => -(n : Int))
          else (readN (.string text)).map Int.ofNat
  | _ => none

/-- Exact successful domain, including the original characters. -/
def IntegerText (text : String) (value : Int) : Prop :=
  (NatText text ∧ value = (decimalValue text : Int)) ∨
    ∃ rest : List Char, text.toList = '-' :: rest ∧
      NatText (String.ofList rest) ∧ 0 < decimalValue (String.ofList rest) ∧
      value = -(decimalValue (String.ofList rest) : Int)

theorem natText_not_minus {text : String} {rest : List Char}
    (h : text.toList = '-' :: rest) : ¬ NatText text := by
  simp [NatText, h]

theorem readZ_string (text : String) (z : Int) :
    readZ (.string text) = some z ↔ IntegerText text z := by
  cases hc : text.toList with
  | nil => simp [readZ, hc, NatText, IntegerText]
  | cons c rest =>
      by_cases sign : c = '-'
      · subst c
        simp only [readZ, hc, if_pos rfl]
        constructor
        · intro h
          obtain ⟨n, hn, hz⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨hn, hp⟩ := (readP_eq_some _ _).mp hn
          obtain ⟨s, hs, hg, hv⟩ := (readN_eq_some _ _).mp hn
          cases hs
          subst n
          exact Or.inr ⟨rest, hc, hg, hp, hz.symm⟩
        · intro h
          rcases h with ⟨hg, _⟩ | ⟨rs, hrs, hg, hp, hz⟩
          · exact False.elim ((natText_not_minus hc) hg)
          · have hr : rs = rest := by simpa [hc] using hrs.symm
            subst rs
            apply Option.map_eq_some_iff.mpr
            refine ⟨decimalValue (String.ofList rest), ?_, hz.symm⟩
            exact (readP_eq_some _ _).mpr
              ⟨(readN_eq_some _ _).mpr ⟨_, rfl, hg, rfl⟩, hp⟩
      · simp only [readZ, hc, if_neg sign]
        constructor
        · intro h
          obtain ⟨n, hn, hz⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨s, hs, hg, hv⟩ := (readN_eq_some _ _).mp hn
          cases hs
          subst n
          exact Or.inl ⟨hg, hz.symm⟩
        · intro h
          rcases h with ⟨hg, hz⟩ | ⟨rs, hrs, _, _, _⟩
          · apply Option.map_eq_some_iff.mpr
            exact ⟨decimalValue text, (readN_eq_some _ _).mpr ⟨_, rfl, hg, rfl⟩, hz.symm⟩
          · have : c = '-' := by simpa [hc] using congrArg List.head? hrs
            exact False.elim (sign this)

theorem readZ_eq_some (v : V) (z : Int) :
    readZ v = some z ↔ ∃ text, v = .string text ∧ IntegerText text z := by
  cases v with
  | object _ => simp [readZ]
  | array _ => simp [readZ]
  | boolean _ => simp [readZ]
  | null => simp [readZ]
  | string text =>
      rw [readZ_string]
      constructor
      · exact fun h => ⟨text, rfl, h⟩
      · rintro ⟨other, h, hi⟩
        cases h
        exact hi

def rationalKeys : List String := ["den", "num"]

/-- Component reading does not yet impose reducedness. The public `Q` reader
below checks it without changing either component. -/
def readRationalComponents (v : V) : Option RationalRecord := do
  let members ← closedObject rationalKeys v
  let denominator ← memberRead members "den" readP
  let numerator ← memberRead members "num" readZ
  some ⟨numerator, denominator⟩

def RationalFields (v : V) (r : RationalRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = rationalKeys ∧
    canonical v = true ∧
    memberRead members "den" readP = some r.denominator ∧
    memberRead members "num" readZ = some r.numerator

theorem readRationalComponents_eq_some (v : V) (r : RationalRecord) :
    readRationalComponents v = some r ↔ RationalFields v r := by
  constructor
  · intro h
    obtain ⟨members, hm, den, hd, num, hn, he⟩ :
        ∃ members, closedObject rationalKeys v = some members ∧
          ∃ den, memberRead members "den" readP = some den ∧
          ∃ num, memberRead members "num" readZ = some num ∧
            RationalRecord.mk num den = r := by
      simpa only [readRationalComponents, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq] using h
    subst r
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, hd, hn⟩
  · rintro ⟨members, hv, hk, hc, hd, hn⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    simp only [readRationalComponents, Option.bind_eq_bind, hm, Option.bind_some, hd, hn]

def readRationalRecord (v : V) : Option RationalRecord :=
  keep RationalRecord.Valid (readRationalComponents v)

theorem readRationalRecord_eq_some (v : V) (r : RationalRecord) :
    readRationalRecord v = some r ↔ RationalFields v r ∧ r.Valid := by
  simp only [readRationalRecord, keep_eq_some, readRationalComponents_eq_some]

/-- Downstream rational arithmetic receives the quotient of the original,
checked components, not an independently supplied value. -/
def readQ (v : V) : Option Rat := (readRationalRecord v).map RationalRecord.value

theorem readQ_original (v : V) (q : Rat) (h : readQ v = some q) :
    ∃ r, readRationalRecord v = some r ∧ RationalFields v r ∧ r.Valid ∧
      q = (r.numerator : Rat) / (r.denominator : Rat) := by
  obtain ⟨r, hr, hq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hf, hv⟩ := (readRationalRecord_eq_some _ _).mp hr
  exact ⟨r, hr, hf, hv, hq.symm⟩

theorem readRationalRecord_zero_denominator (v : V) (r : RationalRecord)
    (h : readRationalRecord v = some r) (hz : r.numerator = 0) : r.denominator = 1 := by
  have hg := ((readRationalRecord_eq_some _ _).mp h).2.2
  simpa [hz] using hg

theorem readRationalRecord_preserves (v : V) (r : RationalRecord)
    (h : readRationalRecord v = some r) :
    (∃ ds, field? v "den" = some (.string ds) ∧ NatText ds ∧
      decimalValue ds = r.denominator) ∧
    (∃ ns, field? v "num" = some (.string ns) ∧ IntegerText ns r.numerator) := by
  obtain ⟨⟨members, hv, _, _, hd, hn⟩, _⟩ := (readRationalRecord_eq_some _ _).mp h
  refine ⟨((positiveMember_iff hv "den" r.denominator).mp hd).1, ?_⟩
  obtain ⟨child, hf, hr⟩ := fieldsRead hv hn
  obtain ⟨ns, hs, hg⟩ := (readZ_eq_some _ _).mp hr
  exact ⟨ns, hf.trans (congrArg some hs), hg⟩

end AdamW.EmpiricalV2.Decode
