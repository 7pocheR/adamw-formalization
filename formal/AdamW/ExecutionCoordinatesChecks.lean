import AdamW.ExecutionCoordinates
import AdamW.BinaryFloatWiden
import AdamW.ExecutionPaperInputs

/-!
# Checks of nominal coordinates, decimal tokens and loaded binary64 words

The learning rate `1/10` of Figures 1 and 2, supplied as the token `0.1`:

* the token is in the supported grammar, its exact value is `1/10`, and the decimal literal
  semantics `Lua.decimal` of the Lua source subset gives the same value;
* the specified loader gives the word `0x3FB999999999999A`, whose value
  `3602879701896397 / 2 ^ 55` exceeds `1/10` by exactly `1 / (5 * 2 ^ 55)`;
* that word is the correctly rounded binary64 result for `1/10`, every correctly rounded word
  has its value, and under the native-loading premise so does the native word;
* no binary64 word has the value `1/10`.

Discriminating checks: strings outside the grammar, which correspond to nothing; a token with
another exact value that loads the same word; other words (the truncated value, the next value,
the opposite sign, the exact widening of the binary32 value of `1/10`); other nominal
coordinates, including the binary64 value itself; a native primitive that truncates.

The candidate tokens for the learning-rate and decay grids of Figures 1 and 2 are tokens whose
exact values are the printed coordinates of `ExecutionPaperInputs`; the paper does not print the
tokens of its runs. The dyadic SGD rates load exactly, the Adam rates and the nonzero decays do
not, and the specified loader is correctly rounded at every one of these tokens.
-/

namespace AdamW.Execution.Coordinates

open AdamW.BinaryFloat (Word binary64)

/-! ## The token `0.1` and the nominal learning rate `1/10` -/

/-- The token `0.1`: whole digits `0`, fraction digits `1`, no exponent. -/
def tenthToken : DecimalToken := ⟨⟨0, []⟩, some ⟨1, []⟩, none⟩

theorem parse_tenth : parse "0.1" = some tenthToken := by
  decide +kernel

theorem render_tenth : tenthToken.render = "0.1" :=
  ((parse_eq_some_iff "0.1" tenthToken).mp parse_tenth).symm

theorem tenth_scientific : tenthToken.significand = 1 ∧ tenthToken.scale = -1 := by
  decide +kernel

theorem tenth_value : tenthToken.value = 1 / 10 := by
  decide +kernel

/-- The exact value agrees with the decimal literal semantics of the Lua source subset. -/
theorem tenth_lua : Lua.decimal "0.1" = some tenthToken.value := by
  decide +kernel

/-- The word `0x3FB999999999999A`: positive sign, biased exponent `1019`, fraction
`0x999999999999A`. -/
def tenthWord : LoadedWord :=
  BinaryFloat.ofFields binary64 .positive 1019 0x999999999999A (by decide) (by decide)

theorem tenthWord_bits : tenthWord.toNat = 0x3FB999999999999A := by
  decide +kernel

/-- The specified loader maps the token `0.1` to this word. -/
theorem loadWord_tenth : loadWord tenthToken = tenthWord := by
  decide +kernel

/-- The exact value of the word: `3602879701896397 / 2 ^ 55`. -/
theorem tenthWord_value :
    BinaryFloat.toRat tenthWord = some (3602879701896397 / 36028797018963968) := by
  decide +kernel

/-- The loaded value exceeds `1/10` by exactly `1 / (5 * 2 ^ 55)`. -/
theorem tenthWord_error :
    (3602879701896397 / 36028797018963968 : ℚ) - 1 / 10 = 1 / (5 * 2 ^ 55) := by
  norm_num

theorem tenthWord_value_ne : (3602879701896397 / 36028797018963968 : ℚ) ≠ 1 / 10 := by
  norm_num

/-- `1/10` lies strictly within half the gap to each neighbour of the word's value. -/
theorem tenth_strict : CheckStrict (1 / 10) tenthWord := by
  decide +kernel

theorem tenth_correctlyRounded : CorrectlyRounded64 (1 / 10) tenthWord :=
  correctlyRounded_of_check (checkRounded_of_strict tenth_strict)

theorem tenth_nearestEven : NearestEven64 (1 / 10) tenthWord :=
  nearestEven_of_check (checkRounded_of_strict tenth_strict).2

/-- The specified loader is correctly rounded at the token `0.1`. -/
theorem tenth_loaderCorrect : LoaderCorrectlyRoundsAt tenthToken := by
  unfold LoaderCorrectlyRoundsAt
  rw [tenth_value, loadWord_tenth]
  exact tenth_correctlyRounded

/-- Every correctly rounded word for `1/10` has the value `3602879701896397 / 2 ^ 55`. -/
theorem tenth_value_unique {w : LoadedWord} (h : CorrectlyRounded64 (1 / 10) w) :
    BinaryFloat.toRat w = some (3602879701896397 / 36028797018963968) := by
  rw [value_unique_of_strict tenth_strict h, tenthWord_value]

theorem tenth_corresponds : Corresponds ⟨1 / 10⟩ ⟨"0.1"⟩ tenthWord := by
  decide +kernel

/-- No power of two turns `1/10` into an integer. -/
theorem tenth_not_dyadic (N : ℕ) (z : ℤ) : (1 / 10 : ℚ) * 2 ^ N ≠ z := by
  intro h
  have h1 : (2 : ℚ) ^ N = 10 * (z : ℚ) := by linarith
  have h2 : (2 : ℤ) ^ N = 10 * z := by exact_mod_cast h1
  have h3 : 2 ^ N = 10 * z.natAbs := by
    have h4 := congrArg Int.natAbs h2
    simpa [Int.natAbs_mul] using h4
  have h5 : 5 ∣ 2 ^ N := ⟨2 * z.natAbs, by rw [h3]; ring⟩
  have h6 : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) h5
  omega

/-- No binary64 word has the value `1/10`. -/
theorem no_word_is_tenth (w : LoadedWord) : BinaryFloat.toRat w ≠ some (1 / 10) :=
  toRat_ne_of_not_dyadic tenth_not_dyadic w

/-- The token `0.1` corresponds to the nominal learning rate `1/10` and to the word
`0x3FB999999999999A`. The word's value `3602879701896397 / 2 ^ 55` is the correctly rounded
binary64 value of `1/10` and is not `1/10`; no binary64 word has the value `1/10`. -/
theorem tenth_layers :
    Corresponds ⟨1 / 10⟩ ⟨"0.1"⟩ tenthWord ∧ tenthWord.toNat = 0x3FB999999999999A ∧
      BinaryFloat.toRat tenthWord = some (3602879701896397 / 36028797018963968) ∧
      CorrectlyRounded64 (1 / 10) tenthWord ∧
      (3602879701896397 / 36028797018963968 : ℚ) ≠ 1 / 10 ∧
      ∀ w : LoadedWord, BinaryFloat.toRat w ≠ some (1 / 10) :=
  ⟨tenth_corresponds, tenthWord_bits, tenthWord_value, tenth_correctlyRounded,
    tenthWord_value_ne, no_word_is_tenth⟩

/-! ## Native loading of `0.1` -/

/-- Under the native-loading premise for the token `0.1`, the native word has positive sign and
the value `3602879701896397 / 2 ^ 55`, which is not `1/10`. -/
theorem tenth_native (native : NativeLoader) (h : NativeRoundsCorrectly native ⟨"0.1"⟩) :
    ∃ w, native "0.1" = some w ∧
      BinaryFloat.toRat w = some (3602879701896397 / 36028797018963968) ∧
      (BinaryFloat.unpack w).sign = .positive ∧ BinaryFloat.toRat w ≠ some (1 / 10) := by
  have hcheck : CheckStrict tenthToken.value (loadWord tenthToken) := by
    rw [tenth_value, loadWord_tenth]
    exact tenth_strict
  obtain ⟨w, hw, hv, hs⟩ := native_value (token := ⟨"0.1"⟩) parse_tenth hcheck h
  refine ⟨w, hw, ?_, hs, no_word_is_tenth w⟩
  rw [hv, loadWord_tenth, tenthWord_value]

/-! ## Other words -/

/-- The word `0x3FB9999999999999`: the binary64 value of `1/10` truncated toward zero. -/
def truncatedWord : LoadedWord :=
  BinaryFloat.ofFields binary64 .positive 1019 0x9999999999999 (by decide) (by decide)

/-- The next binary64 word above the loaded word: `0x3FB999999999999B`. -/
def nextWord : LoadedWord :=
  BinaryFloat.ofFields binary64 .positive 1019 0x999999999999B (by decide) (by decide)

/-- The loaded word with the sign bit set: `0xBFB999999999999A`. -/
def negativeWord : LoadedWord :=
  BinaryFloat.ofFields binary64 .negative 1019 0x999999999999A (by decide) (by decide)

/-- The exact widening of the binary32 value of `1/10`: `0x3FB99999A0000000`. -/
def widenedWord : LoadedWord :=
  BinaryFloat.ofFields binary64 .positive 1019 0x99999A0000000 (by decide) (by decide)

theorem other_words_bits :
    truncatedWord.toNat = 0x3FB9999999999999 ∧ nextWord.toNat = 0x3FB999999999999B ∧
      negativeWord.toNat = 0xBFB999999999999A ∧ widenedWord.toNat = 0x3FB99999A0000000 := by
  decide +kernel

theorem other_words_values :
    BinaryFloat.toRat truncatedWord = some (7205759403792793 / 72057594037927936) ∧
      BinaryFloat.toRat nextWord = some (7205759403792795 / 72057594037927936) ∧
      BinaryFloat.toRat negativeWord = some (-(3602879701896397 / 36028797018963968)) ∧
      BinaryFloat.toRat widenedWord = some (13421773 / 134217728) := by
  decide +kernel

/-- The widened word is the exact binary64 widening of the binary32 word `0x3DCCCCCD`, whose
value `13421773 / 2 ^ 27` is the binary32 value of `1/10`. -/
theorem widenedWord_widen :
    BinaryFloat.widen32To64 (BitVec.ofNat 32 0x3DCCCCCD) = some widenedWord := by
  decide +kernel

theorem truncated_not_rounded : ¬ CorrectlyRounded64 (1 / 10) truncatedWord :=
  not_correctlyRounded_of_nearer (w' := tenthWord) (by decide +kernel) other_words_values.1
    tenthWord_value (by decide +kernel)

/-- None of the other words is the correctly rounded binary64 result for `1/10`. -/
theorem other_words_not_rounded :
    ¬ CorrectlyRounded64 (1 / 10) truncatedWord ∧ ¬ CorrectlyRounded64 (1 / 10) nextWord ∧
      ¬ CorrectlyRounded64 (1 / 10) negativeWord ∧ ¬ CorrectlyRounded64 (1 / 10) widenedWord := by
  refine ⟨truncated_not_rounded, ?_, ?_, ?_⟩
  · exact not_correctlyRounded_of_nearer (w' := tenthWord) (by decide +kernel)
      other_words_values.2.1 tenthWord_value (by decide +kernel)
  · exact not_correctlyRounded_of_negative (by decide +kernel)
  · exact not_correctlyRounded_of_nearer (w' := tenthWord) (by decide +kernel)
      other_words_values.2.2.2 tenthWord_value (by decide +kernel)

/-- None of the other words corresponds to the token `0.1`. -/
theorem other_words_do_not_correspond :
    ¬ Corresponds ⟨1 / 10⟩ ⟨"0.1"⟩ truncatedWord ∧ ¬ Corresponds ⟨1 / 10⟩ ⟨"0.1"⟩ nextWord ∧
      ¬ Corresponds ⟨1 / 10⟩ ⟨"0.1"⟩ negativeWord ∧
      ¬ Corresponds ⟨1 / 10⟩ ⟨"0.1"⟩ widenedWord := by
  decide +kernel

/-! ## A native primitive that truncates -/

/-- A native primitive that returns the loaded word for `0.1`. -/
def roundingNative : NativeLoader := fun s => if s = "0.1" then some tenthWord else none

/-- A native primitive that returns the truncated word for `0.1`. -/
def truncatingNative : NativeLoader := fun s => if s = "0.1" then some truncatedWord else none

theorem roundingNative_premise : NativeRoundsCorrectly roundingNative ⟨"0.1"⟩ := by
  intro t ht
  have h1 : t = tenthToken := Option.some.inj (ht.symm.trans parse_tenth)
  rw [h1, tenth_value]
  exact ⟨tenthWord, by simp [roundingNative], tenth_correctlyRounded⟩

/-- The premise discriminates: a truncating primitive violates it. -/
theorem truncatingNative_not_premise : ¬ NativeRoundsCorrectly truncatingNative ⟨"0.1"⟩ := by
  intro h
  obtain ⟨w, hw, hr⟩ := h tenthToken parse_tenth
  have hw' : truncatedWord = w := by simpa [truncatingNative] using hw
  rw [← hw', tenth_value] at hr
  exact truncated_not_rounded hr

/-! ## Other nominal coordinates and other tokens -/

/-- Other nominal coordinates do not correspond to the token `0.1`, including the binary64
value itself. -/
theorem other_nominals_do_not_correspond :
    ¬ Corresponds ⟨1 / 20⟩ ⟨"0.1"⟩ tenthWord ∧ ¬ Corresponds ⟨1 / 100⟩ ⟨"0.1"⟩ tenthWord ∧
      ¬ Corresponds ⟨3602879701896397 / 36028797018963968⟩ ⟨"0.1"⟩ tenthWord := by
  decide +kernel

/-- The decimal expansion of the loaded value is itself a token of the grammar. Its nominal
coordinate is the binary64 value, which the loader reproduces exactly. -/
theorem binaryValue_token :
    Corresponds ⟨3602879701896397 / 36028797018963968⟩
        ⟨"0.1000000000000000055511151231257827021181583404541015625"⟩ tenthWord ∧
      SuppliedToken.loadsExactly
        ⟨"0.1000000000000000055511151231257827021181583404541015625"⟩ = true := by
  decide +kernel

/-- Distinct tokens with the exact value `1/10` load the same word: the nominal coordinate does
not determine the token. -/
theorem tenth_other_tokens :
    Corresponds ⟨1 / 10⟩ ⟨"1e-1"⟩ tenthWord ∧ Corresponds ⟨1 / 10⟩ ⟨"0.10"⟩ tenthWord ∧
      Corresponds ⟨1 / 10⟩ ⟨"1E-1"⟩ tenthWord ∧ Corresponds ⟨1 / 10⟩ ⟨"0.1e0"⟩ tenthWord ∧
      Corresponds ⟨1 / 10⟩ ⟨"100e-3"⟩ tenthWord ∧
      Corresponds ⟨1 / 10⟩ ⟨"0.01E+1"⟩ tenthWord := by
  decide +kernel

/-- A token with another exact value loads the same word: the loaded word does not determine
the nominal coordinate. -/
theorem nearby_token_same_word :
    SuppliedToken.loaded ⟨"0.10000000000000001"⟩ = some tenthWord ∧
      SuppliedToken.exactValue ⟨"0.10000000000000001"⟩ =
        some (10000000000000001 / 100000000000000000) ∧
      ¬ Corresponds ⟨1 / 10⟩ ⟨"0.10000000000000001"⟩ tenthWord := by
  decide +kernel

/-! ## The supported grammar on concrete strings -/

/-- Strings outside the supported grammar. Several of them are numbers for Lua's `tonumber`. -/
def unsupportedTokens : List String :=
  [".1", "1.", "-0.1", "+0.1", "0x1p-4", " 0.1", "0.1 ", "0,1", "1e", "1e+", "1.e1", "1e1.5",
    "0.1.2", "inf", "nan", "", "e1", "1_0"]

/-- The parser rejects them, and so does the decimal literal semantics of the Lua source
subset. -/
theorem unsupportedTokens_rejected :
    ∀ s ∈ unsupportedTokens, parse s = none ∧ Lua.decimal s = none := by
  decide +kernel

theorem unsupported_not_corresponds {s : String} (hs : s ∈ unsupportedTokens)
    (nominal : NominalCoordinate) (word : LoadedWord) : ¬ Corresponds nominal ⟨s⟩ word :=
  not_corresponds_of_parse_none (unsupportedTokens_rejected s hs).1

/-- Strings in the supported grammar. -/
def supportedTokens : List String :=
  ["0.1", "1e-1", "0.10", "1E-1", "0.1e0", "100e-3", "0.01E+1", "0.10000000000000001", "5e-4",
    "0.0005", "0", "1", "0.5", "1e3", "00.100"]

/-- On these strings the exact value agrees with the decimal literal semantics of the Lua source
subset. -/
theorem supportedTokens_agree :
    ∀ s ∈ supportedTokens,
      (parse s).isSome = true ∧ Lua.decimal s = (parse s).map DecimalToken.value := by
  decide +kernel

/-! ## Candidate tokens for the grids of Figures 1 and 2 -/

/-- Tokens whose exact values are the Adam initial learning rates of Figures 1 and 2. -/
def adamRateTokens : List String :=
  ["0.1", "0.05", "0.025", "0.0125", "0.00625", "0.003125", "0.0015625", "0.00078125",
    "0.000390625", "0.0001953125", "0.00009765625"]

/-- Tokens whose exact values are the SGD initial learning rates of Figure 2. -/
def sgdRateTokens : List String :=
  ["1", "0.5", "0.25", "0.125", "0.0625", "0.03125", "0.015625", "0.0078125", "0.00390625",
    "0.001953125", "0.0009765625"]

/-- Tokens whose exact values are the decay coefficients of Figure 2. -/
def figure2DecayTokens : List String :=
  ["0", "0.00003125", "0.0000625", "0.000125", "0.00025", "0.0005", "0.001", "0.002", "0.004",
    "0.008", "0.016"]

theorem adamRateTokens_nominal :
    adamRateTokens.map (fun s => SuppliedToken.exactValue ⟨s⟩) = Paper.adamRates.map some := by
  decide +kernel

theorem sgdRateTokens_nominal :
    sgdRateTokens.map (fun s => SuppliedToken.exactValue ⟨s⟩) = Paper.sgdRates.map some := by
  decide +kernel

theorem figure2DecayTokens_nominal :
    figure2DecayTokens.map (fun s => SuppliedToken.exactValue ⟨s⟩) =
      Paper.figure2Decays.map some := by
  decide +kernel

/-- The dyadic SGD rates and the zero decay load exactly; the Adam rates and the nonzero decays
do not. -/
theorem gridTokens_loadsExactly :
    adamRateTokens.map (fun s => SuppliedToken.loadsExactly ⟨s⟩) = List.replicate 11 false ∧
      sgdRateTokens.map (fun s => SuppliedToken.loadsExactly ⟨s⟩) = List.replicate 11 true ∧
      figure2DecayTokens.map (fun s => SuppliedToken.loadsExactly ⟨s⟩) =
        true :: List.replicate 10 false := by
  decide +kernel

/-- The specified loader's word passes the strict check at every grid token. -/
theorem gridTokens_strictlyChecked :
    (adamRateTokens ++ sgdRateTokens ++ figure2DecayTokens).all
      (fun s => SuppliedToken.strictlyChecked ⟨s⟩) = true := by
  decide +kernel

/-- The specified loader is correctly rounded at every grid token. -/
theorem gridTokens_loaderCorrect {s : String}
    (hs : s ∈ adamRateTokens ++ sgdRateTokens ++ figure2DecayTokens) {t : DecimalToken}
    (hp : parse s = some t) : LoaderCorrectlyRoundsAt t :=
  loaderCorrectlyRoundsAt_of_strictlyChecked (token := ⟨s⟩) hp
    (List.all_eq_true.mp gridTokens_strictlyChecked s hs)

end AdamW.Execution.Coordinates
