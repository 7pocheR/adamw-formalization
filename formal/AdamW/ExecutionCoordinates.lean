import AdamW.BinaryFloat
import AdamW.Lua.Syntax

/-!
# Nominal coordinates, supplied decimal tokens and loaded binary64 words

A numerical option of a run has three separate layers, with separate types.

* `NominalCoordinate`: an exact rational of the paper, such as the learning rate `1/10` of
  Figures 1 and 2.
* `SuppliedToken`: the exact characters given to the program for the option, such as `"0.1"`.
  The supported grammar is `D+ ('.' D+)? (('e' | 'E') ('+' | '-')? D+)?` with `D` an ASCII
  decimal digit. `DecimalToken` represents it exactly: `parse` accepts a string exactly when it
  is the rendering of a token (`parse_eq_some_iff`), and rendering is injective
  (`render_injective`). Forms that Lua's `tonumber` may also read, such as a sign, a decimal
  point without a digit on each side, hexadecimal numerals, surrounding white space, `inf` and
  `nan`, are outside the grammar: `parse` returns `none` for them and no correspondence holds.
* `LoadedWord`: a binary64 word with every bit retained, with its exact value
  `BinaryFloat.toRat`.

A token denotes `significand * 10 ^ scale` (`DecimalToken.value`), which is the positional
reading of its digits (`value_eq_positional`). The specified loader `loadWord` applies Lean's
logical binary64 model of decimal conversion, `Float.Model.ofScientific`, to that significand
and exponent. `Corresponds nominal token word` holds when the token is in the grammar, its exact
value is the nominal coordinate and the word is the loader's word; it is decidable.

Correct rounding is specified over all binary64 words. `NearestEven64 x w` states that `w` has
positive sign, is finite, that no finite binary64 value is nearer to `x`, and that its
significand is even when a different finite value is equally near; `CorrectlyRounded64` adds the
overflow rule. `grid_gap` shows that no finite binary64 value lies strictly between a canonical
value and its neighbours. From it, `nearestEven_of_check` proves the executable condition
`CheckNearestEven` sound, and `value_unique_of_strict` shows that under the strict condition
`CheckStrict` the checked value is the only correctly rounded value. Correct rounding of
`loadWord` at one token is therefore a finite computation. For every token it is the obligation
`LoaderCorrectlyRounds`, which is stated and not assumed.

Native loading is a separate premise. `NativeLoader` is the runtime's string-to-number primitive
as an uninterpreted function, and `NativeRoundsCorrectly native token` states that it returns a
correctly rounded word for a supported token. `native_value` derives the value of the native word
from that premise and a strict check of the specified loader's word. The premise concerns this
conversion of this token only: it does not state that the program reads the token, that the
value reaches the optimizer, or that a run was executed. Every finite binary64 value is a dyadic
rational (`toRat_dyadic`), so a nominal coordinate such as `1/10` is never a loaded value
(`toRat_ne_of_not_dyadic`).
-/

namespace AdamW.Execution.Coordinates

open AdamW.BinaryFloat (Word binary64)

/-! ## The three layers -/

/-- A nominal coordinate of the paper: an exact rational number, not a machine value. -/
structure NominalCoordinate where
  exact : ℚ
  deriving DecidableEq, Repr

/-- A supplied option token: the exact characters given to the program for one option. -/
structure SuppliedToken where
  text : String
  deriving DecidableEq, Repr

/-- A loaded binary64 word, with every bit retained: both zero signs and every NaN payload are
distinct words. -/
abbrev LoadedWord := Word binary64

/-! ## Decimal digits -/

/-- The ASCII character of a decimal digit. -/
def digitChar (d : Fin 10) : Char := Char.ofNat (48 + d.val)

/-- The ten decimal digits in increasing order. -/
def decimalDigits : List (Fin 10) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- The digit of one of the ASCII characters `'0'` to `'9'`. Every other character, including
every other Unicode digit, has none. -/
def digitOf? (c : Char) : Option (Fin 10) := decimalDigits.find? fun d => digitChar d == c

theorem digitOf_digitChar : ∀ d : Fin 10, digitOf? (digitChar d) = some d := by
  decide +kernel

theorem digitChar_of_digitOf {c : Char} {d : Fin 10} (h : digitOf? c = some d) :
    digitChar d = c := by
  unfold digitOf? at h
  simpa using List.find?_some h

theorem digitChar_ne_plus : ∀ d : Fin 10, digitChar d ≠ '+' := by
  decide +kernel

theorem digitChar_ne_minus : ∀ d : Fin 10, digitChar d ≠ '-' := by
  decide +kernel

theorem digitOf_point : digitOf? '.' = none := by
  decide +kernel

/-- Neither exponent marker is a digit. -/
theorem digitOf_marker (capital : Bool) : digitOf? (if capital then 'E' else 'e') = none := by
  cases capital <;> decide +kernel

/-- Neither exponent marker is a decimal point. -/
theorem marker_ne_point (capital : Bool) : (if capital then 'E' else 'e') ≠ '.' := by
  cases capital <;> decide +kernel

/-! ## The supported grammar -/

/-- A nonempty sequence of decimal digits, most significant digit first. -/
structure Digits where
  first : Fin 10
  rest : List (Fin 10)
  deriving DecidableEq, Repr

namespace Digits

/-- The digits in order. -/
def toList (d : Digits) : List (Fin 10) := d.first :: d.rest

/-- The number of digits. -/
def length (d : Digits) : ℕ := d.rest.length + 1

/-- The characters of the digits. -/
def chars (d : Digits) : List Char := d.toList.map digitChar

/-- The natural number that the digits denote. -/
def value (d : Digits) : ℕ := d.toList.foldl (fun n k => 10 * n + k.val) 0

end Digits

/-- The sign of a written exponent: absent, `+` or `-`. -/
inductive ExponentSign where
  | absent
  | plus
  | minus
  deriving DecidableEq, Repr

/-- The characters of a written exponent sign. -/
def ExponentSign.chars : ExponentSign → List Char
  | .absent => []
  | .plus => ['+']
  | .minus => ['-']

/-- A written decimal exponent: the marker, `E` when `capital` and `e` otherwise, the sign and
the digits. -/
structure Exponent where
  capital : Bool
  sign : ExponentSign
  digits : Digits
  deriving DecidableEq, Repr

namespace Exponent

/-- The marker character. -/
def marker (x : Exponent) : Char := if x.capital then 'E' else 'e'

/-- The characters of the written exponent. -/
def chars (x : Exponent) : List Char := x.marker :: (x.sign.chars ++ x.digits.chars)

/-- The integer value of the written exponent. -/
def value (x : Exponent) : ℤ :=
  match x.sign with
  | .minus => -(x.digits.value : ℤ)
  | .absent => (x.digits.value : ℤ)
  | .plus => (x.digits.value : ℤ)

end Exponent

/-- A token of the supported grammar `D+ ('.' D+)? (('e' | 'E') ('+' | '-')? D+)?`: the whole
digits, the fraction digits when a point is written, and the exponent when one is written. -/
structure DecimalToken where
  whole : Digits
  fraction : Option Digits
  exponent : Option Exponent
  deriving DecidableEq, Repr

/-- The characters of the optional fraction: the point and the fraction digits. -/
def fractionChars : Option Digits → List Char
  | none => []
  | some f => '.' :: f.chars

/-- The characters of the optional exponent. -/
def exponentChars : Option Exponent → List Char
  | none => []
  | some x => x.chars

/-- The number of fraction digits. -/
def fractionLength : Option Digits → ℕ
  | none => 0
  | some f => f.length

/-- The value of the written exponent, zero when none is written. -/
def exponentValue : Option Exponent → ℤ
  | none => 0
  | some x => x.value

/-- The fractional part that the fraction digits denote. -/
def fractionPart : Option Digits → ℚ
  | none => 0
  | some f => (f.value : ℚ) / 10 ^ f.length

namespace DecimalToken

/-- The characters of the token. -/
def chars (t : DecimalToken) : List Char :=
  t.whole.chars ++ (fractionChars t.fraction ++ exponentChars t.exponent)

/-- The string of the token. -/
def render (t : DecimalToken) : String := String.ofList t.chars

/-- The digits of the whole and fraction parts, read as one natural number. -/
def significand (t : DecimalToken) : ℕ :=
  match t.fraction with
  | none => t.whole.value
  | some f => t.whole.value * 10 ^ f.length + f.value

/-- The decimal exponent of the significand: the written exponent minus the number of fraction
digits. -/
def scale (t : DecimalToken) : ℤ := exponentValue t.exponent - (fractionLength t.fraction : ℤ)

/-- The exact rational value of the token, `significand * 10 ^ scale`. -/
def value (t : DecimalToken) : ℚ := (t.significand : ℚ) * (10 : ℚ) ^ t.scale

end DecimalToken

/-- The value of a token is the positional reading of its digits: the whole part plus the
fractional part, times ten to the written exponent. -/
theorem value_eq_positional (t : DecimalToken) :
    t.value = ((t.whole.value : ℚ) + fractionPart t.fraction) *
      (10 : ℚ) ^ exponentValue t.exponent := by
  obtain ⟨whole, fraction, x⟩ := t
  have h10 : (10 : ℚ) ≠ 0 := by norm_num
  cases fraction with
  | none =>
    simp [DecimalToken.value, DecimalToken.significand, DecimalToken.scale, fractionLength,
      fractionPart]
  | some f =>
    have hP : (10 : ℚ) ^ f.length ≠ 0 := pow_ne_zero _ h10
    simp only [DecimalToken.value, DecimalToken.significand, DecimalToken.scale, fractionLength,
      fractionPart]
    rw [zpow_sub₀ h10, zpow_natCast, add_div' _ _ _ hP]
    push_cast
    ring

/-! ## The parser -/

/-- The longest prefix of decimal digits and the remaining characters. -/
def spanDigits : List Char → List (Fin 10) × List Char
  | [] => ([], [])
  | c :: cs =>
    match digitOf? c with
    | some d => (d :: (spanDigits cs).1, (spanDigits cs).2)
    | none => ([], c :: cs)

/-- A nonempty longest prefix of decimal digits and the remaining characters. -/
def readDigits (cs : List Char) : Option (Digits × List Char) :=
  match (spanDigits cs).1 with
  | [] => none
  | d :: ds => some (⟨d, ds⟩, (spanDigits cs).2)

/-- An optional exponent sign and the remaining characters. -/
def readSign : List Char → ExponentSign × List Char
  | [] => (.absent, [])
  | c :: cs =>
    if c = '+' then (.plus, cs) else if c = '-' then (.minus, cs) else (.absent, c :: cs)

/-- A written exponent that takes all remaining characters. -/
def readExponent : List Char → Option Exponent
  | [] => none
  | c :: cs =>
    if c = 'e' ∨ c = 'E' then
      match readDigits (readSign cs).2 with
      | none => none
      | some (ds, rest) =>
        if rest = [] then some ⟨decide (c = 'E'), (readSign cs).1, ds⟩ else none
    else none

/-- The characters after the fraction digits: nothing, or a written exponent. -/
def afterFraction (whole : Digits) (fraction : Option Digits) : List Char → Option DecimalToken
  | [] => some ⟨whole, fraction, none⟩
  | c :: cs => (readExponent (c :: cs)).map fun x => ⟨whole, fraction, some x⟩

/-- The characters after the whole digits: a point with fraction digits, or what may follow the
fraction digits. -/
def afterWhole (whole : Digits) : List Char → Option DecimalToken
  | [] => some ⟨whole, none, none⟩
  | c :: cs =>
    if c = '.' then
      match readDigits cs with
      | none => none
      | some (f, rest) => afterFraction whole (some f) rest
    else afterFraction whole none (c :: cs)

/-- The parser of the supported grammar on characters. -/
def parseChars (cs : List Char) : Option DecimalToken :=
  match readDigits cs with
  | none => none
  | some (whole, rest) => afterWhole whole rest

/-- The parser of the supported grammar on strings. -/
def parse (s : String) : Option DecimalToken := parseChars s.toList

/-! ## The parser accepts exactly the rendered tokens -/

theorem spanDigits_append (ds : List (Fin 10)) (rest : List Char) :
    spanDigits (ds.map digitChar ++ rest) = (ds ++ (spanDigits rest).1, (spanDigits rest).2) := by
  induction ds with
  | nil => exact (Prod.eta (spanDigits rest)).symm
  | cons d ds ih =>
    simp only [List.map_cons, List.cons_append, spanDigits, digitOf_digitChar, ih]

theorem spanDigits_spec (cs : List Char) :
    (spanDigits cs).1.map digitChar ++ (spanDigits cs).2 = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases h : digitOf? c with
    | none => simp only [spanDigits, h, List.map_nil, List.nil_append]
    | some d =>
      simp only [spanDigits, h, List.map_cons, List.cons_append, ih, digitChar_of_digitOf h]

theorem spanDigits_of_fst_nil {rest : List Char} (h : (spanDigits rest).1 = []) :
    spanDigits rest = ([], rest) := by
  have hs := spanDigits_spec rest
  rw [h, List.map_nil, List.nil_append] at hs
  exact Prod.ext h hs

theorem readDigits_spec {cs : List Char} {d : Digits} {rest : List Char}
    (h : readDigits cs = some (d, rest)) : d.chars ++ rest = cs := by
  unfold readDigits at h
  have hspec := spanDigits_spec cs
  cases hs : (spanDigits cs).1 with
  | nil =>
    rw [hs] at h
    simp at h
  | cons d0 ds =>
    rw [hs] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hs] at hspec
    exact hspec

theorem readDigits_chars (d : Digits) {rest : List Char} (hrest : (spanDigits rest).1 = []) :
    readDigits (d.chars ++ rest) = some (d, rest) := by
  obtain ⟨first, tail⟩ := d
  have hs : spanDigits (Digits.chars ⟨first, tail⟩ ++ rest) = (first :: tail, rest) := by
    simp only [Digits.chars, Digits.toList, spanDigits_append, spanDigits_of_fst_nil hrest,
      List.append_nil]
  simp only [readDigits, hs]

theorem readDigits_chars_nil (d : Digits) : readDigits d.chars = some (d, []) := by
  have h := readDigits_chars d (rest := []) rfl
  rwa [List.append_nil] at h

theorem spanDigits_exponentChars (x : Option Exponent) :
    (spanDigits (exponentChars x)).1 = [] := by
  cases x with
  | none => rfl
  | some e =>
    have h : digitOf? e.marker = none := digitOf_marker e.capital
    show (spanDigits (e.marker :: (e.sign.chars ++ e.digits.chars))).1 = []
    simp only [spanDigits, h]

theorem spanDigits_tail (fraction : Option Digits) (x : Option Exponent) :
    (spanDigits (fractionChars fraction ++ exponentChars x)).1 = [] := by
  cases fraction with
  | none => exact spanDigits_exponentChars x
  | some f =>
    show (spanDigits ('.' :: (f.chars ++ exponentChars x))).1 = []
    simp only [spanDigits, digitOf_point]

theorem readSign_chars (sign : ExponentSign) (d : Digits) :
    readSign (sign.chars ++ d.chars) = (sign, d.chars) := by
  obtain ⟨first, tail⟩ := d
  have hp := digitChar_ne_plus first
  have hm := digitChar_ne_minus first
  have hmp : ('-' : Char) ≠ '+' := by decide +kernel
  cases sign with
  | absent => simp [ExponentSign.chars, Digits.chars, Digits.toList, readSign, hp, hm]
  | plus => simp [ExponentSign.chars, readSign]
  | minus => simp [ExponentSign.chars, readSign, hmp]

theorem readSign_spec (cs : List Char) : (readSign cs).1.chars ++ (readSign cs).2 = cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    by_cases h1 : c = '+'
    · subst h1
      simp [readSign, ExponentSign.chars]
    · by_cases h2 : c = '-'
      · subst h2
        have hmp : ('-' : Char) ≠ '+' := by decide +kernel
        simp [readSign, ExponentSign.chars, hmp]
      · simp [readSign, ExponentSign.chars, h1, h2]

theorem readExponent_chars (x : Exponent) :
    readExponent (x.marker :: (x.sign.chars ++ x.digits.chars)) = some x := by
  obtain ⟨capital, sign, digits⟩ := x
  have hsign := readSign_chars sign digits
  have hdigits := readDigits_chars_nil digits
  have heE : ('e' : Char) ≠ 'E' := by decide +kernel
  have hEe : ('E' : Char) ≠ 'e' := by decide +kernel
  cases capital with
  | false => simp [Exponent.marker, readExponent, hsign, hdigits, heE]
  | true => simp [Exponent.marker, readExponent, hsign, hdigits, hEe]

theorem readExponent_spec {cs : List Char} {x : Exponent} (h : readExponent cs = some x) :
    x.marker :: (x.sign.chars ++ x.digits.chars) = cs := by
  cases cs with
  | nil => simp [readExponent] at h
  | cons c cs =>
    simp only [readExponent] at h
    by_cases hc : c = 'e' ∨ c = 'E'
    · rw [if_pos hc] at h
      cases hd : readDigits (readSign cs).2 with
      | none =>
        rw [hd] at h
        simp at h
      | some p =>
        obtain ⟨ds, rest⟩ := p
        rw [hd] at h
        simp only at h
        by_cases hr : rest = []
        · rw [if_pos hr] at h
          have hx := Option.some.inj h
          subst hx
          subst hr
          have hds := readDigits_spec hd
          have hs := readSign_spec cs
          rw [List.append_nil] at hds
          show (if decide (c = 'E') = true then 'E' else 'e') ::
            ((readSign cs).1.chars ++ ds.chars) = c :: cs
          rw [hds, hs]
          rcases hc with rfl | rfl <;> rfl
        · rw [if_neg hr] at h
          simp at h
    · rw [if_neg hc] at h
      simp at h

theorem afterFraction_chars (whole : Digits) (fraction : Option Digits) (x : Option Exponent) :
    afterFraction whole fraction (exponentChars x) = some ⟨whole, fraction, x⟩ := by
  cases x with
  | none => rfl
  | some e =>
    simp only [exponentChars, Exponent.chars, afterFraction, readExponent_chars, Option.map_some]

theorem afterFraction_spec {whole : Digits} {fraction : Option Digits} {cs : List Char}
    {t : DecimalToken} (h : afterFraction whole fraction cs = some t) :
    t.whole = whole ∧ t.fraction = fraction ∧ exponentChars t.exponent = cs := by
  cases cs with
  | nil =>
    simp only [afterFraction, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  | cons c cs =>
    simp only [afterFraction, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨rfl, rfl, readExponent_spec hx⟩

theorem afterWhole_chars (whole : Digits) (fraction : Option Digits) (x : Option Exponent) :
    afterWhole whole (fractionChars fraction ++ exponentChars x) = some ⟨whole, fraction, x⟩ := by
  cases fraction with
  | none =>
    cases x with
    | none => rfl
    | some e =>
      have hne : e.marker ≠ '.' := marker_ne_point e.capital
      show afterWhole whole (e.marker :: (e.sign.chars ++ e.digits.chars)) =
        some ⟨whole, none, some e⟩
      simp only [afterWhole, hne, ↓reduceIte]
      exact afterFraction_chars whole none (some e)
  | some f =>
    have hd := readDigits_chars f (spanDigits_exponentChars x)
    show afterWhole whole ('.' :: (f.chars ++ exponentChars x)) = some ⟨whole, some f, x⟩
    simp only [afterWhole, eq_self, ↓reduceIte, hd]
    exact afterFraction_chars whole (some f) x

theorem afterWhole_spec {whole : Digits} {cs : List Char} {t : DecimalToken}
    (h : afterWhole whole cs = some t) :
    t.whole = whole ∧ fractionChars t.fraction ++ exponentChars t.exponent = cs := by
  cases cs with
  | nil =>
    simp only [afterWhole, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  | cons c cs =>
    simp only [afterWhole] at h
    by_cases hc : c = '.'
    · rw [if_pos hc] at h
      cases hd : readDigits cs with
      | none =>
        rw [hd] at h
        simp at h
      | some p =>
        obtain ⟨f, rest⟩ := p
        rw [hd] at h
        simp only at h
        obtain ⟨hw, hf, he⟩ := afterFraction_spec h
        have hcs := readDigits_spec hd
        refine ⟨hw, ?_⟩
        rw [hf, he, hc, ← hcs]
        rfl
    · rw [if_neg hc] at h
      obtain ⟨hw, hf, he⟩ := afterFraction_spec h
      refine ⟨hw, ?_⟩
      rw [hf, he]
      rfl

theorem parseChars_chars (t : DecimalToken) : parseChars t.chars = some t := by
  obtain ⟨whole, fraction, x⟩ := t
  have hd := readDigits_chars whole (spanDigits_tail fraction x)
  have ha := afterWhole_chars whole fraction x
  simp only [DecimalToken.chars, parseChars, hd]
  exact ha

theorem parseChars_spec {cs : List Char} {t : DecimalToken} (h : parseChars cs = some t) :
    t.chars = cs := by
  simp only [parseChars] at h
  cases hd : readDigits cs with
  | none =>
    rw [hd] at h
    simp at h
  | some p =>
    obtain ⟨whole, rest⟩ := p
    rw [hd] at h
    simp only at h
    obtain ⟨hw, hrest⟩ := afterWhole_spec h
    have hcs := readDigits_spec hd
    unfold DecimalToken.chars
    rw [hw, hrest, hcs]

/-- The parser accepts a character list exactly when it is the character list of a token, and
then returns that token. -/
theorem parseChars_eq_some_iff (cs : List Char) (t : DecimalToken) :
    parseChars cs = some t ↔ t.chars = cs := by
  constructor
  · exact parseChars_spec
  · intro h
    subst h
    exact parseChars_chars t

/-- The supported grammar, exactly: `parse` accepts a string exactly when it is the rendering of
a token, and then returns that token. -/
theorem parse_eq_some_iff (s : String) (t : DecimalToken) : parse s = some t ↔ s = t.render := by
  show parseChars s.toList = some t ↔ s = String.ofList t.chars
  rw [parseChars_eq_some_iff]
  constructor
  · intro h
    rw [h, String.ofList_toList]
  · intro h
    rw [h, String.toList_ofList]

theorem parse_render (t : DecimalToken) : parse t.render = some t :=
  (parse_eq_some_iff _ _).mpr rfl

theorem render_injective : Function.Injective DecimalToken.render := by
  intro t u h
  have h1 := parse_render t
  rw [h, parse_render] at h1
  exact (Option.some.inj h1).symm

/-- Agreement of `parse` and `DecimalToken.value` with the decimal literal semantics
`Lua.decimal` of the Lua source subset, on every string: the same strings are accepted, with the
same exact values. It is checked on concrete strings and is not proved here. -/
def AgreesWithLuaDecimal : Prop := ∀ s : String, Lua.decimal s = (parse s).map DecimalToken.value

/-! ## The specified loader -/

/-- The specified loader: Lean's logical binary64 model of decimal conversion,
`Float.Model.ofScientific m e`, which rounds `m * 10 ^ e` in the model, applied to the token's
significand and scale. The word keeps every bit of the model's result. -/
def loadWord (t : DecimalToken) : LoadedWord :=
  (Float.Model.ofScientific t.significand t.scale).toBits.toBitVec

/-- The loader is the packed result of the model's unpacked decimal conversion. -/
theorem loadWord_eq_pack (t : DecimalToken) :
    loadWord t = Float.Model.UnpackedFloat.pack binary64
      (Float.Model.UnpackedFloat.ofScientific binary64 t.significand t.scale) :=
  rfl

namespace SuppliedToken

/-- The exact decimal value of the token, when it is in the supported grammar. -/
def exactValue (token : SuppliedToken) : Option ℚ := (parse token.text).map DecimalToken.value

/-- The specified loader's word for the token, when it is in the supported grammar. -/
def loaded (token : SuppliedToken) : Option LoadedWord := (parse token.text).map loadWord

/-- Whether the token is in the supported grammar and its loaded value is its exact value. -/
def loadsExactly (token : SuppliedToken) : Bool :=
  match parse token.text with
  | some t => decide (BinaryFloat.toRat (loadWord t) = some t.value)
  | none => false

end SuppliedToken

/-! ## Correspondence of the three layers -/

/-- The token is in the supported grammar, its exact decimal value is the nominal coordinate,
and the word is the specified loader's word for it. -/
def Corresponds (nominal : NominalCoordinate) (token : SuppliedToken) (word : LoadedWord) : Prop :=
  token.exactValue = some nominal.exact ∧ token.loaded = some word

instance (nominal : NominalCoordinate) (token : SuppliedToken) (word : LoadedWord) :
    Decidable (Corresponds nominal token word) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem corresponds_iff (nominal : NominalCoordinate) (token : SuppliedToken)
    (word : LoadedWord) :
    Corresponds nominal token word ↔
      ∃ t, parse token.text = some t ∧ t.value = nominal.exact ∧ loadWord t = word := by
  unfold Corresponds SuppliedToken.exactValue SuppliedToken.loaded
  cases parse token.text with
  | none => simp
  | some t => simp

/-- A token determines its loaded word. -/
theorem corresponds_word_unique {nominal nominal' : NominalCoordinate} {token : SuppliedToken}
    {word word' : LoadedWord} (h : Corresponds nominal token word)
    (h' : Corresponds nominal' token word') : word = word' :=
  Option.some.inj (h.2.symm.trans h'.2)

/-- A token determines its nominal coordinate. -/
theorem corresponds_nominal_unique {nominal nominal' : NominalCoordinate} {token : SuppliedToken}
    {word word' : LoadedWord} (h : Corresponds nominal token word)
    (h' : Corresponds nominal' token word') : nominal = nominal' := by
  obtain ⟨q⟩ := nominal
  obtain ⟨q'⟩ := nominal'
  have hq : q = q' := Option.some.inj (h.1.symm.trans h'.1)
  rw [hq]

/-- A string outside the supported grammar corresponds to no nominal coordinate and no word. -/
theorem not_corresponds_of_parse_none {nominal : NominalCoordinate} {token : SuppliedToken}
    {word : LoadedWord} (h : parse token.text = none) : ¬ Corresponds nominal token word := by
  intro hc
  have h1 := hc.1
  simp [SuppliedToken.exactValue, h] at h1

/-! ## Canonical significands and exponents of binary64 words -/

/-- The significand of binary64 fields as an integer: the fraction field, with the implicit
leading bit `2 ^ 52` when the exponent field is nonzero. -/
def fieldSignificand (f : BinaryFloat.Fields binary64) : ℕ :=
  if f.exponent.toNat = 0 then f.fraction.toNat else 2 ^ 52 + f.fraction.toNat

/-- The exponent of the last significand place of binary64 fields. -/
def fieldQuantum (f : BinaryFloat.Fields binary64) : ℤ :=
  if f.exponent.toNat = 0 then -1074 else (f.exponent.toNat : ℤ) - 1075

/-- Bounds of a canonical binary64 significand and exponent, without the upper exponent bound:
at the least exponent both subnormal and normal significands occur. -/
structure Canonical64 (M : ℕ) (e : ℤ) : Prop where
  upper : M < 2 ^ 53
  exponentLower : -1074 ≤ e
  normalLower : -1074 < e → 2 ^ 52 ≤ M

theorem canonical_fields (f : BinaryFloat.Fields binary64) :
    Canonical64 (fieldSignificand f) (fieldQuantum f) := by
  have hf : f.fraction.toNat < 2 ^ 52 := f.fraction.isLt
  by_cases he : f.exponent.toNat = 0
  · simp only [fieldSignificand, fieldQuantum, if_pos he]
    refine ⟨lt_trans hf (by norm_num), le_rfl, ?_⟩
    intro h
    omega
  · simp only [fieldSignificand, fieldQuantum, if_neg he]
    constructor
    · norm_num at hf ⊢
      omega
    · omega
    · intro _
      omega

theorem magnitude_eq (f : BinaryFloat.Fields binary64) :
    f.magnitude = (fieldSignificand f : ℚ) * 2 ^ fieldQuantum f := by
  by_cases he : f.exponent.toNat = 0
  · simp only [BinaryFloat.Fields.magnitude, fieldSignificand, fieldQuantum, if_pos he]
    rfl
  · have hx : (f.exponent.toNat : ℤ) - (binary64.exponentBias : ℤ) -
        (binary64.mantissaBitsWithoutImplicit : ℤ) = (f.exponent.toNat : ℤ) - 1075 := by
      norm_num [binary64, Float.Model.Format.exponentBias]
      omega
    simp only [BinaryFloat.Fields.magnitude, fieldSignificand, fieldQuantum, if_neg he, hx]

/-- The value of a finite word, from its sign and canonical significand and exponent. -/
theorem toRat_eq {w : Word binary64} {q : ℚ} (h : BinaryFloat.toRat w = some q) :
    q = BinaryFloat.signed (BinaryFloat.unpack w).sign
      ((fieldSignificand (BinaryFloat.unpack w) : ℚ) * 2 ^ fieldQuantum (BinaryFloat.unpack w)) := by
  have hf := (BinaryFloat.finite_iff w).mp ((BinaryFloat.toRat_some_iff w).mp ⟨q, h⟩)
  have hmax : (BinaryFloat.unpack w).exponent.toNat ≠ BinaryFloat.exponentMax binary64 :=
    ne_of_lt hf
  have hv : BinaryFloat.signed (BinaryFloat.unpack w).sign (BinaryFloat.unpack w).magnitude = q := by
    simpa only [BinaryFloat.toRat, BinaryFloat.Fields.toRat, if_neg hmax, Option.some.injEq]
      using h
  rw [← hv, magnitude_eq]

theorem toRat_exists_of_finite {w : Word binary64} (hf : BinaryFloat.exponentField w < 2047) :
    ∃ v, BinaryFloat.toRat w = some v :=
  (BinaryFloat.toRat_some_iff w).mpr ((BinaryFloat.finite_iff w).mpr hf)

theorem toRat_of_positive {w : Word binary64} (hs : (BinaryFloat.unpack w).sign = .positive)
    (hf : BinaryFloat.exponentField w < 2047) :
    BinaryFloat.toRat w = some ((fieldSignificand (BinaryFloat.unpack w) : ℚ) *
      2 ^ fieldQuantum (BinaryFloat.unpack w)) := by
  obtain ⟨v, hv⟩ := toRat_exists_of_finite hf
  have h := toRat_eq hv
  rw [hs] at h
  rw [hv, h]
  rfl

/-- A signed dyadic value times a power of two is an integer. -/
theorem signed_dyadic (s : BinaryFloat.Sign) (M : ℕ) (e : ℤ) :
    ∃ N : ℕ, ∃ z : ℤ, BinaryFloat.signed s ((M : ℚ) * 2 ^ e) * 2 ^ N = z := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, e + ((-e).toNat : ℤ) = (k : ℤ) :=
    ⟨(e + ((-e).toNat : ℤ)).toNat, by omega⟩
  have key : (M : ℚ) * 2 ^ e * 2 ^ (-e).toNat = (M : ℚ) * 2 ^ k := by
    rw [mul_assoc, ← zpow_natCast (2 : ℚ) (-e).toNat,
      ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), hk, zpow_natCast]
  refine ⟨(-e).toNat, ?_⟩
  cases s with
  | positive =>
    refine ⟨(M : ℤ) * 2 ^ k, ?_⟩
    show (M : ℚ) * 2 ^ e * 2 ^ (-e).toNat = (((M : ℤ) * 2 ^ k : ℤ) : ℚ)
    exact_mod_cast key
  | negative =>
    refine ⟨-((M : ℤ) * 2 ^ k), ?_⟩
    show -((M : ℚ) * 2 ^ e) * 2 ^ (-e).toNat = ((-((M : ℤ) * 2 ^ k) : ℤ) : ℚ)
    have hneg : -((M : ℚ) * 2 ^ e) * 2 ^ (-e).toNat = -((M : ℚ) * 2 ^ k) := by
      rw [neg_mul, key]
    exact_mod_cast hneg

/-- Every finite binary64 value is a dyadic rational. -/
theorem toRat_dyadic {w : Word binary64} {q : ℚ} (h : BinaryFloat.toRat w = some q) :
    ∃ N : ℕ, ∃ z : ℤ, q * 2 ^ N = z := by
  rw [toRat_eq h]
  exact signed_dyadic _ _ _

/-- A rational that no power of two turns into an integer is the value of no binary64 word. -/
theorem toRat_ne_of_not_dyadic {q : ℚ} (hq : ∀ (N : ℕ) (z : ℤ), q * 2 ^ N ≠ z)
    (w : Word binary64) : BinaryFloat.toRat w ≠ some q := by
  intro h
  obtain ⟨N, z, hz⟩ := toRat_dyadic h
  exact hq N z hz

/-! ## Spacing of binary64 values -/

/-- The distance from `M * 2 ^ e` down to the next smaller binary64 value: half a quantum at the
least significand `2 ^ 52` of a normal binade, otherwise one quantum. -/
def lowerGap (M : ℕ) (e : ℤ) : ℚ := if M = 2 ^ 52 ∧ -1074 < e then 2 ^ (e - 1) else 2 ^ e

theorem lowerGap_pos (M : ℕ) (e : ℤ) : 0 < lowerGap M e := by
  unfold lowerGap
  split_ifs
  · exact zpow_pos (by norm_num) _
  · exact zpow_pos (by norm_num) _

theorem lowerGap_le (M : ℕ) (e : ℤ) : lowerGap M e ≤ 2 ^ e := by
  unfold lowerGap
  split_ifs
  · exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · exact le_rfl

/-- A positive value with a smaller exponent lies at least the lower gap below a canonical value
whose exponent is larger. -/
theorem grid_below {M M' : ℕ} {e e' : ℤ} (hc : Canonical64 M e) (hc' : Canonical64 M' e')
    (hlt : e' < e) : (M' : ℚ) * 2 ^ e' ≤ (M : ℚ) * 2 ^ e - lowerGap M e := by
  have hexp : -1074 < e := lt_of_le_of_lt hc'.exponentLower hlt
  have hnorm : 2 ^ 52 ≤ M := hc.normalLower hexp
  have hM' : M' + 1 ≤ 2 ^ 53 := hc'.upper
  have hM'q : (M' : ℚ) + 1 ≤ 2 ^ 53 := by exact_mod_cast hM'
  have h2e' : (0 : ℚ) < 2 ^ e' := zpow_pos (by norm_num) e'
  have hu : (0 : ℚ) < 2 ^ (e - 1) := zpow_pos (by norm_num) (e - 1)
  have hz : (2 : ℚ) ^ e' ≤ 2 ^ (e - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hsplit : (2 : ℚ) ^ e = 2 ^ (e - 1) * 2 := by
    rw [← zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0), sub_add_cancel]
  have hv' : (M' : ℚ) * 2 ^ e' ≤ (2 ^ 53 - 1) * 2 ^ (e - 1) := by
    have h1 : (M' : ℚ) ≤ 2 ^ 53 - 1 := by linarith
    calc (M' : ℚ) * 2 ^ e' ≤ (2 ^ 53 - 1) * 2 ^ e' := mul_le_mul_of_nonneg_right h1 h2e'.le
      _ ≤ (2 ^ 53 - 1) * 2 ^ (e - 1) := mul_le_mul_of_nonneg_left hz (by norm_num)
  by_cases hM : M = 2 ^ 52
  · have hg : lowerGap M e = 2 ^ (e - 1) := by
      unfold lowerGap
      rw [if_pos (And.intro hM hexp)]
    rw [hg, hsplit, hM]
    push_cast
    linarith
  · have hg : lowerGap M e = 2 ^ e := by
      unfold lowerGap
      rw [if_neg (show ¬ (M = 2 ^ 52 ∧ -1074 < e) from fun h => hM h.1)]
    have hM1 : 2 ^ 52 + 1 ≤ M := by omega
    have hM1q : (2 : ℚ) ^ 52 + 1 ≤ M := by exact_mod_cast hM1
    rw [hg, hsplit]
    linarith [mul_le_mul_of_nonneg_right hM1q hu.le]

/-- A positive value with a larger exponent lies at least one quantum above a canonical value
whose exponent is smaller. -/
theorem grid_above {M M' : ℕ} {e e' : ℤ} (hc : Canonical64 M e) (hc' : Canonical64 M' e')
    (hgt : e < e') : (M : ℚ) * 2 ^ e + 2 ^ e ≤ (M' : ℚ) * 2 ^ e' := by
  have hexp : -1074 < e' := lt_of_le_of_lt hc.exponentLower hgt
  have hnorm : 2 ^ 52 ≤ M' := hc'.normalLower hexp
  have hM'q : (2 : ℚ) ^ 52 ≤ M' := by exact_mod_cast hnorm
  have hM : M + 1 ≤ 2 ^ 53 := hc.upper
  have hMq : (M : ℚ) + 1 ≤ 2 ^ 53 := by exact_mod_cast hM
  have h2e : (0 : ℚ) < 2 ^ e := zpow_pos (by norm_num) e
  have h2e' : (0 : ℚ) < 2 ^ e' := zpow_pos (by norm_num) e'
  have hz : (2 : ℚ) ^ (e + 1) ≤ 2 ^ e' := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hsplit : (2 : ℚ) ^ (e + 1) = 2 ^ e * 2 := zpow_add_one₀ (by norm_num) e
  linarith [mul_le_mul_of_nonneg_right hMq h2e.le,
    mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℚ) ≤ 2 ^ 52),
    mul_le_mul_of_nonneg_right hM'q h2e'.le]

/-- No finite binary64 value lies strictly between a canonical value `M * 2 ^ e` and its
neighbours: every finite value is at most the lower neighbour, equal to the value, or at least
one quantum above it. -/
theorem grid_gap {M M' : ℕ} {e e' : ℤ} (hc : Canonical64 M e) (hc' : Canonical64 M' e')
    (s : BinaryFloat.Sign) :
    BinaryFloat.signed s ((M' : ℚ) * 2 ^ e') ≤ (M : ℚ) * 2 ^ e - lowerGap M e ∨
      BinaryFloat.signed s ((M' : ℚ) * 2 ^ e') = (M : ℚ) * 2 ^ e ∨
      (M : ℚ) * 2 ^ e + 2 ^ e ≤ BinaryFloat.signed s ((M' : ℚ) * 2 ^ e') := by
  have h2e : (0 : ℚ) < 2 ^ e := zpow_pos (by norm_num) e
  have h2e' : (0 : ℚ) < 2 ^ e' := zpow_pos (by norm_num) e'
  have hgap := lowerGap_le M e
  have hbase : 1 ≤ M → lowerGap M e ≤ (M : ℚ) * 2 ^ e := by
    intro hM
    have h1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
    linarith [mul_le_mul_of_nonneg_right h1 h2e.le]
  have hnn : (0 : ℚ) ≤ (M' : ℚ) * 2 ^ e' := mul_nonneg (Nat.cast_nonneg _) h2e'.le
  rcases Nat.eq_zero_or_pos M' with hM' | hM'
  · have hz : BinaryFloat.signed s ((M' : ℚ) * 2 ^ e') = 0 := by
      rw [hM', Nat.cast_zero, zero_mul]
      cases s <;> simp [BinaryFloat.signed]
    rw [hz]
    rcases Nat.eq_zero_or_pos M with hM | hM
    · right
      left
      rw [hM, Nat.cast_zero, zero_mul]
    · left
      linarith [hbase hM]
  · have hsmall : (2 : ℚ) ^ (-1074 : ℤ) ≤ (M' : ℚ) * 2 ^ e' := by
      have h1 : (1 : ℚ) ≤ M' := by exact_mod_cast hM'
      have h2 : (2 : ℚ) ^ (-1074 : ℤ) ≤ 2 ^ e' :=
        zpow_le_zpow_right₀ (by norm_num) hc'.exponentLower
      linarith [mul_le_mul_of_nonneg_right h1 h2e'.le]
    cases s with
    | negative =>
      left
      show -((M' : ℚ) * 2 ^ e') ≤ (M : ℚ) * 2 ^ e - lowerGap M e
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM
        have he : e = -1074 := by
          rcases lt_or_eq_of_le hc.exponentLower with h | h
          · have h52 := hc.normalLower h
            norm_num at h52
          · exact h.symm
        have hg : lowerGap 0 e = 2 ^ e := by
          unfold lowerGap
          rw [if_neg (show ¬ ((0 : ℕ) = 2 ^ 52 ∧ -1074 < e) from
            fun h => absurd h.1 (by norm_num))]
        rw [hg, he]
        simp only [Nat.cast_zero, zero_mul, zero_sub]
        linarith
      · linarith [hbase hM]
    | positive =>
      show (M' : ℚ) * 2 ^ e' ≤ (M : ℚ) * 2 ^ e - lowerGap M e ∨
        (M' : ℚ) * 2 ^ e' = (M : ℚ) * 2 ^ e ∨ (M : ℚ) * 2 ^ e + 2 ^ e ≤ (M' : ℚ) * 2 ^ e'
      rcases lt_trichotomy e' e with hlt | heq | hgt
      · left
        exact grid_below hc hc' hlt
      · subst heq
        rcases lt_trichotomy M' M with hm | hm | hm
        · left
          have h1 : M' + 1 ≤ M := hm
          have h1q : (M' : ℚ) + 1 ≤ M := by exact_mod_cast h1
          linarith [mul_le_mul_of_nonneg_right h1q h2e'.le]
        · right
          left
          rw [hm]
        · right
          right
          have h1 : M + 1 ≤ M' := hm
          have h1q : (M : ℚ) + 1 ≤ M' := by exact_mod_cast h1
          linarith [mul_le_mul_of_nonneg_right h1q h2e'.le]
      · right
        right
        exact grid_above hc hc' hgt

/-! ## Rational inequalities for nearest values -/

/-- A value that is within half of each gap of `x`, with no admissible value inside either gap,
is at least as near to `x` as every admissible value. -/
theorem abs_sub_le_of_gaps {v x v' g h : ℚ} (hg : 0 < g) (hh : 0 < h)
    (hlo : v - g / 2 ≤ x) (hhi : x ≤ v + h / 2)
    (hv' : v' ≤ v - g ∨ v' = v ∨ v + h ≤ v') : |v - x| ≤ |v' - x| := by
  rcases hv' with hv' | rfl | hv'
  · have h1 : -(v' - x) ≤ |v' - x| := neg_le_abs (v' - x)
    rw [abs_le]
    constructor <;> linarith
  · exact le_rfl
  · have h1 : v' - x ≤ |v' - x| := le_abs_self (v' - x)
    rw [abs_le]
    constructor <;> linarith

/-- With `x` strictly within half of each gap, every admissible value other than `v` is
strictly farther from `x`. -/
theorem abs_sub_lt_of_gaps {v x v' g h : ℚ} (hg : 0 < g) (hh : 0 < h)
    (hlo : v - g / 2 < x) (hhi : x < v + h / 2)
    (hv' : v' ≤ v - g ∨ v + h ≤ v') : |v - x| < |v' - x| := by
  rcases hv' with hv' | hv'
  · have h1 : -(v' - x) ≤ |v' - x| := neg_le_abs (v' - x)
    rw [abs_lt]
    constructor <;> linarith
  · have h1 : v' - x ≤ |v' - x| := le_abs_self (v' - x)
    rw [abs_lt]
    constructor <;> linarith

/-- A different admissible value at the same distance occurs only when `x` is at the end of one
of the half gaps. -/
theorem tie_of_gaps {v x v' g h : ℚ} (hg : 0 < g) (hh : 0 < h)
    (hlo : v - g / 2 ≤ x) (hhi : x ≤ v + h / 2)
    (hv' : v' ≤ v - g ∨ v' = v ∨ v + h ≤ v') (hne : v' ≠ v) (heq : |v' - x| = |v - x|) :
    v - g / 2 = x ∨ x = v + h / 2 := by
  rcases hv' with hv' | hv' | hv'
  · left
    have h1 : -(v' - x) ≤ |v' - x| := neg_le_abs (v' - x)
    rcases abs_choice (v - x) with h2 | h2
    · rw [h2] at heq
      exact le_antisymm hlo (by linarith)
    · rw [h2] at heq
      exfalso
      linarith
  · exact absurd hv' hne
  · right
    have h1 : v' - x ≤ |v' - x| := le_abs_self (v' - x)
    rcases abs_choice (v - x) with h2 | h2
    · rw [h2] at heq
      exfalso
      linarith
    · rw [h2] at heq
      exact le_antisymm hhi (by linarith)

/-! ## Correct rounding to binary64 -/

/-- `w` is the binary64 result of rounding the nonnegative rational `x` to nearest with ties to
even, for `x` below the overflow threshold: positive sign, finite, no finite binary64 value
nearer to `x`, and an even significand when a different finite value is equally near. Every
binary64 word is quantified, with values from `BinaryFloat.toRat`. -/
structure NearestEven64 (x : ℚ) (w : Word binary64) : Prop where
  positive : (BinaryFloat.unpack w).sign = .positive
  finite : BinaryFloat.exponentField w < 2047
  nearest : ∀ v, BinaryFloat.toRat w = some v →
    ∀ (w' : Word binary64) v', BinaryFloat.toRat w' = some v' → |v - x| ≤ |v' - x|
  tiesToEven : ∀ v, BinaryFloat.toRat w = some v →
    ∀ (w' : Word binary64) v', BinaryFloat.toRat w' = some v' → v' ≠ v →
      |v' - x| = |v - x| → fieldSignificand (BinaryFloat.unpack w) % 2 = 0

/-- The least magnitude that rounds to infinity: the largest finite value plus half its
quantum. -/
def overflowThreshold : ℚ := 2 ^ 1024 - 2 ^ 970

/-- The positive infinity word. -/
def positiveInfinity : Word binary64 := BinaryFloat.Examples.infinity64 .positive

/-- The IEEE 754 round-to-nearest, ties-to-even, binary64 result for a nonnegative rational:
the nearest-even finite word below the overflow threshold, the positive infinity at or above
it. -/
def CorrectlyRounded64 (x : ℚ) (w : Word binary64) : Prop :=
  (x < overflowThreshold ∧ NearestEven64 x w) ∨ (overflowThreshold ≤ x ∧ w = positiveInfinity)

/-- `x` lies within half the gap to each neighbour of `M * 2 ^ e`, and at the end of either half
gap the significand `M` is even. -/
def Bracket (M : ℕ) (e : ℤ) (x : ℚ) : Prop :=
  (M : ℚ) * 2 ^ e - lowerGap M e / 2 ≤ x ∧ x ≤ (M : ℚ) * 2 ^ e + 2 ^ e / 2 ∧
    ((M : ℚ) * 2 ^ e - lowerGap M e / 2 = x ∨ x = (M : ℚ) * 2 ^ e + 2 ^ e / 2 → M % 2 = 0)

instance (M : ℕ) (e : ℤ) (x : ℚ) : Decidable (Bracket M e x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- `x` lies strictly within half the gap to each neighbour of `M * 2 ^ e`. -/
def StrictBracket (M : ℕ) (e : ℤ) (x : ℚ) : Prop :=
  (M : ℚ) * 2 ^ e - lowerGap M e / 2 < x ∧ x < (M : ℚ) * 2 ^ e + 2 ^ e / 2

instance (M : ℕ) (e : ℤ) (x : ℚ) : Decidable (StrictBracket M e x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Executable condition for `NearestEven64 x w`: positive sign, finite, and the bracket
condition on the canonical significand and exponent of `w`. -/
def CheckNearestEven (x : ℚ) (w : Word binary64) : Prop :=
  (BinaryFloat.unpack w).sign = .positive ∧ BinaryFloat.exponentField w < 2047 ∧
    Bracket (fieldSignificand (BinaryFloat.unpack w)) (fieldQuantum (BinaryFloat.unpack w)) x

instance (x : ℚ) (w : Word binary64) : Decidable (CheckNearestEven x w) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Executable condition for `CorrectlyRounded64 x w` with a finite result. -/
def CheckRounded (x : ℚ) (w : Word binary64) : Prop :=
  x < overflowThreshold ∧ CheckNearestEven x w

instance (x : ℚ) (w : Word binary64) : Decidable (CheckRounded x w) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Strict executable condition: positive sign, finite, `x` strictly within half of each gap,
below the overflow threshold. -/
def CheckStrict (x : ℚ) (w : Word binary64) : Prop :=
  (BinaryFloat.unpack w).sign = .positive ∧ BinaryFloat.exponentField w < 2047 ∧
    StrictBracket (fieldSignificand (BinaryFloat.unpack w)) (fieldQuantum (BinaryFloat.unpack w)) x ∧
    x < overflowThreshold

instance (x : ℚ) (w : Word binary64) : Decidable (CheckStrict x w) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem bracket_of_strict {M : ℕ} {e : ℤ} {x : ℚ} (h : StrictBracket M e x) : Bracket M e x := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.le, h2.le, ?_⟩
  rintro (h3 | h3) <;> exfalso <;> linarith

theorem checkRounded_of_strict {x : ℚ} {w : Word binary64} (h : CheckStrict x w) :
    CheckRounded x w :=
  ⟨h.2.2.2, h.1, h.2.1, bracket_of_strict h.2.2.1⟩

theorem nearest_of_bracket {M : ℕ} {e : ℤ} {x : ℚ} (hc : Canonical64 M e) (hb : Bracket M e x)
    (w' : Word binary64) {v' : ℚ} (hv' : BinaryFloat.toRat w' = some v') :
    |(M : ℚ) * 2 ^ e - x| ≤ |v' - x| := by
  obtain ⟨hlo, hhi, -⟩ := hb
  rw [toRat_eq hv']
  exact abs_sub_le_of_gaps (lowerGap_pos M e) (zpow_pos (by norm_num) e) hlo hhi
    (grid_gap hc (canonical_fields (BinaryFloat.unpack w')) (BinaryFloat.unpack w').sign)

theorem even_of_bracket_tie {M : ℕ} {e : ℤ} {x : ℚ} (hc : Canonical64 M e) (hb : Bracket M e x)
    (w' : Word binary64) {v' : ℚ} (hv' : BinaryFloat.toRat w' = some v')
    (hne : v' ≠ (M : ℚ) * 2 ^ e) (heq : |v' - x| = |(M : ℚ) * 2 ^ e - x|) : M % 2 = 0 := by
  obtain ⟨hlo, hhi, htie⟩ := hb
  rw [toRat_eq hv'] at hne heq
  exact htie (tie_of_gaps (lowerGap_pos M e) (zpow_pos (by norm_num) e) hlo hhi
    (grid_gap hc (canonical_fields (BinaryFloat.unpack w')) (BinaryFloat.unpack w').sign) hne heq)

/-- The executable condition is sound for the specification over all binary64 words. -/
theorem nearestEven_of_check {x : ℚ} {w : Word binary64} (h : CheckNearestEven x w) :
    NearestEven64 x w := by
  obtain ⟨hs, hf, hb⟩ := h
  have hval := toRat_of_positive hs hf
  have hc := canonical_fields (BinaryFloat.unpack w)
  refine ⟨hs, hf, ?_, ?_⟩
  · intro v hv w' v' hv'
    rw [hval, Option.some.injEq] at hv
    subst hv
    exact nearest_of_bracket hc hb w' hv'
  · intro v hv w' v' hv' hne heq
    rw [hval, Option.some.injEq] at hv
    subst hv
    exact even_of_bracket_tie hc hb w' hv' hne heq

theorem correctlyRounded_of_check {x : ℚ} {w : Word binary64} (h : CheckRounded x w) :
    CorrectlyRounded64 x w :=
  Or.inl ⟨h.1, nearestEven_of_check h.2⟩

theorem lt_of_strictBracket {M : ℕ} {e : ℤ} {x : ℚ} (hc : Canonical64 M e)
    (hb : StrictBracket M e x) (w' : Word binary64) {v' : ℚ}
    (hv' : BinaryFloat.toRat w' = some v') (hne : v' ≠ (M : ℚ) * 2 ^ e) :
    |(M : ℚ) * 2 ^ e - x| < |v' - x| := by
  obtain ⟨hlo, hhi⟩ := hb
  rw [toRat_eq hv'] at hne ⊢
  rcases grid_gap hc (canonical_fields (BinaryFloat.unpack w')) (BinaryFloat.unpack w').sign with
    hg | hg | hg
  · exact abs_sub_lt_of_gaps (lowerGap_pos M e) (zpow_pos (by norm_num) e) hlo hhi (Or.inl hg)
  · exact absurd hg hne
  · exact abs_sub_lt_of_gaps (lowerGap_pos M e) (zpow_pos (by norm_num) e) hlo hhi (Or.inr hg)

/-- Under the strict condition, every correctly rounded word has the value of the checked word,
whatever its tie rule would have been. -/
theorem value_unique_of_strict {x : ℚ} {w w₂ : Word binary64} (h : CheckStrict x w)
    (h₂ : CorrectlyRounded64 x w₂) : BinaryFloat.toRat w₂ = BinaryFloat.toRat w := by
  obtain ⟨hs, hf, hb, hx⟩ := h
  have hval := toRat_of_positive hs hf
  rcases h₂ with ⟨-, hn⟩ | ⟨hx', -⟩
  · obtain ⟨v₂, hv₂⟩ := toRat_exists_of_finite hn.finite
    rw [hv₂, hval]
    by_contra hne
    have hne' : v₂ ≠ (fieldSignificand (BinaryFloat.unpack w) : ℚ) *
        2 ^ fieldQuantum (BinaryFloat.unpack w) := fun heq => hne (by rw [heq])
    have hlt := lt_of_strictBracket (canonical_fields (BinaryFloat.unpack w)) hb w₂ hv₂ hne'
    have hle := hn.nearest v₂ hv₂ w _ hval
    exact absurd hle (not_le.mpr hlt)
  · exact absurd hx (not_lt.mpr hx')

/-- A word with a strictly nearer finite word is not correctly rounded. -/
theorem not_correctlyRounded_of_nearer {x : ℚ} {w w' : Word binary64} {v v' : ℚ}
    (hx : x < overflowThreshold) (hv : BinaryFloat.toRat w = some v)
    (hv' : BinaryFloat.toRat w' = some v') (hlt : |v' - x| < |v - x|) :
    ¬ CorrectlyRounded64 x w := by
  rintro (⟨-, hn⟩ | ⟨hx', -⟩)
  · exact absurd (hn.nearest v hv w' v' hv') (not_le.mpr hlt)
  · exact absurd hx (not_lt.mpr hx')

/-- A word with negative sign is not the correctly rounded result for a nonnegative rational. -/
theorem not_correctlyRounded_of_negative {x : ℚ} {w : Word binary64}
    (hs : (BinaryFloat.unpack w).sign = .negative) : ¬ CorrectlyRounded64 x w := by
  rintro (⟨-, hn⟩ | ⟨-, rfl⟩)
  · rw [hn.positive] at hs
    cases hs
  · exact absurd hs (by decide +kernel)

/-! ## Correct rounding of the specified loader -/

/-- The specified loader is correctly rounded at a token. -/
def LoaderCorrectlyRoundsAt (t : DecimalToken) : Prop := CorrectlyRounded64 t.value (loadWord t)

/-- Remaining obligation, stated and not assumed: Lean's logical decimal conversion is correctly
rounded at every token of the supported grammar. -/
def LoaderCorrectlyRounds : Prop := ∀ t : DecimalToken, LoaderCorrectlyRoundsAt t

theorem loaderCorrectlyRoundsAt_of_check {t : DecimalToken}
    (h : CheckRounded t.value (loadWord t)) : LoaderCorrectlyRoundsAt t :=
  correctlyRounded_of_check h

/-- Whether the token is in the supported grammar and the specified loader's word passes the
strict check for the token's exact value. -/
def SuppliedToken.strictlyChecked (token : SuppliedToken) : Bool :=
  match parse token.text with
  | some t => decide (CheckStrict t.value (loadWord t))
  | none => false

theorem loaderCorrectlyRoundsAt_of_strictlyChecked {token : SuppliedToken} {t : DecimalToken}
    (hp : parse token.text = some t) (h : token.strictlyChecked = true) :
    LoaderCorrectlyRoundsAt t := by
  unfold SuppliedToken.strictlyChecked at h
  rw [hp] at h
  have hc : CheckStrict t.value (loadWord t) := by simpa using h
  exact loaderCorrectlyRoundsAt_of_check (checkRounded_of_strict hc)

/-! ## Native loading -/

/-- The runtime's string-to-number primitive applied to an option token: the word it returns,
or `none` when it returns no number. For the released program it is the `tonumber` of the Lua
runtime, which `torch.CmdLine` applies to the token of an option whose default is a number. It
is an uninterpreted parameter; nothing here computes it. -/
abbrev NativeLoader := String → Option LoadedWord

/-- Environment premise for one supplied token: when the token is in the supported grammar, the
native primitive returns a word that is the binary64 round-to-nearest, ties-to-even, result for
the token's exact decimal value. It concerns this primitive and this token only. -/
def NativeRoundsCorrectly (native : NativeLoader) (token : SuppliedToken) : Prop :=
  ∀ t, parse token.text = some t → ∃ w, native token.text = some w ∧ CorrectlyRounded64 t.value w

/-- Stronger environment premise for one supplied token: the native primitive returns the
specified loader's word. -/
def NativeAgreesWithLoader (native : NativeLoader) (token : SuppliedToken) : Prop :=
  ∀ t, parse token.text = some t → native token.text = some (loadWord t)

/-- Agreement with a loader that is correctly rounded at the token gives the rounding premise. -/
theorem nativeRoundsCorrectly_of_agrees {native : NativeLoader} {token : SuppliedToken}
    {t : DecimalToken} (hp : parse token.text = some t) (ha : NativeAgreesWithLoader native token)
    (hl : LoaderCorrectlyRoundsAt t) : NativeRoundsCorrectly native token := by
  intro t' hp'
  have ht : t = t' := Option.some.inj (hp.symm.trans hp')
  rw [← ht]
  exact ⟨loadWord t, ha t hp, hl⟩

/-- Under the rounding premise, a strict check of the specified loader's word determines the
value and sign of the native word. -/
theorem native_value {native : NativeLoader} {token : SuppliedToken} {t : DecimalToken}
    (hp : parse token.text = some t) (hcheck : CheckStrict t.value (loadWord t))
    (hn : NativeRoundsCorrectly native token) :
    ∃ w, native token.text = some w ∧ BinaryFloat.toRat w = BinaryFloat.toRat (loadWord t) ∧
      (BinaryFloat.unpack w).sign = .positive := by
  obtain ⟨w, hw, hr⟩ := hn t hp
  refine ⟨w, hw, value_unique_of_strict hcheck hr, ?_⟩
  rcases hr with ⟨-, hnear⟩ | ⟨hx', -⟩
  · exact hnear.positive
  · exact absurd hcheck.2.2.2 (not_lt.mpr hx')

end AdamW.Execution.Coordinates
