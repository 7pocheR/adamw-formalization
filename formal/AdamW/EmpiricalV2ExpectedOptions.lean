import AdamW.EmpiricalV2ContextDecode
import AdamW.EmpiricalV2CoordinateGrid

/-!
# Expected options and exact comparison with captured values

Nil, an unspecified expectation, an absent capture and an observed value are
distinct. Numeric equality compares all binary64 bits, not rounded decimals or
the rational interpretations of the words. Implicit LR/weightDecay constraints
are conjoined with additional expectations, never overwritten by them.

These functions compare supplied records. They do not establish execution,
argv/parser correspondence, segment coverage or the complete diagnostic report.
Original observations, including sites and missingness reasons, remain in the
Context record when a check fails. Full diagnostic construction is separate.
-/

namespace AdamW.EmpiricalV2

inductive Expectation where
  | nil
  | value (value : LuaValue)
  | unspecified
  deriving DecidableEq, Repr

structure NamedExpectation where
  name : String
  value : Expectation
  deriving DecidableEq, Repr

namespace Decode

open EmpiricalWire

def writeExpectation : Expectation → V
  | .nil => .object [("tag", .string "nil")]
  | .value x => .object [("tag", .string "value"), ("value", writeLuaValue x)]
  | .unspecified => .object [("tag", .string "unspecified")]

def expectationCandidate (v : V) : Option Expectation :=
  match field? v "tag" with
  | some (.string "nil") => some .nil
  | some (.string "value") => ((field? v "value").bind readLuaValue).map Expectation.value
  | some (.string "unspecified") => some .unspecified
  | _ => none

def readExpectation (v : V) : Option Expectation :=
  exactEncoding writeExpectation v (expectationCandidate v)

theorem expectationCandidate_encoded (e : Expectation) :
    expectationCandidate (writeExpectation e) = some e := by
  cases e with
  | nil => decide +kernel
  | unspecified => decide +kernel
  | value x =>
      have hx := (readLuaValue_eq_some (writeLuaValue x) x).mpr rfl
      simp [expectationCandidate, writeExpectation, field?, members?, lookupMember, hx]

theorem readExpectation_eq_some (v : V) (e : Expectation) :
    readExpectation v = some e ↔ v = writeExpectation e := by
  rw [readExpectation, exactEncoding_eq_some]
  constructor
  · rintro ⟨_, he⟩
    exact he.symm
  · rintro rfl
    exact ⟨expectationCandidate_encoded e, rfl⟩

def namedExpectationKeys : List String := ["name", "value"]

def readNamedExpectation (v : V) : Option NamedExpectation := do
  let members ← closedObject namedExpectationKeys v
  let name ← memberRead members "name" readString
  let value ← memberRead members "value" readExpectation
  some ⟨name, value⟩

def NamedExpectationFields (v : V) (e : NamedExpectation) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = namedExpectationKeys ∧
    canonical v = true ∧ memberRead members "name" readString = some e.name ∧
      memberRead members "value" readExpectation = some e.value

theorem readNamedExpectation_eq_some (v : V) (e : NamedExpectation) :
    readNamedExpectation v = some e ↔ NamedExpectationFields v e := by
  constructor
  · intro h
    unfold readNamedExpectation at h
    obtain ⟨members, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨name, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨value, hv, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨he, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, he, hk, hc, hn, hv⟩
  · rintro ⟨members, he, hk, hc, hn, hv⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨he, hk, hc⟩
    simp only [readNamedExpectation, Option.bind_eq_bind, hm, hn, hv, Option.bind_some]

def readExpectedOptions (v : V) : Option (List NamedExpectation) :=
  keep (fun es => KeysStrict (es.map NamedExpectation.name)) (readArray readNamedExpectation v)

theorem readExpectedOptions_eq_some (v : V) (es : List NamedExpectation) :
    readExpectedOptions v = some es ↔
      (∃ xs, v = .array xs ∧ List.Forall₂ NamedExpectationFields xs es) ∧
        KeysStrict (es.map NamedExpectation.name) := by
  simp only [readExpectedOptions, keep_eq_some, readArray_eq_some, readNamedExpectation_eq_some]

theorem readExpectedOptions_positions (xs : List V) (es : List NamedExpectation)
    (h : readExpectedOptions (.array xs) = some es) :
    xs.length = es.length ∧ ∀ i hx he,
      readNamedExpectation (xs.get ⟨i, hx⟩) = some (es.get ⟨i, he⟩) := by
  exact readArray_positions _ _ _ ((keep_eq_some _ _ _).mp h).1

def expectationHolds (e : Expectation) (o : Option (Observation LuaValue)) : Prop :=
  match e with
  | .unspecified => True
  | .nil => o = some (.observedNil .options_after_parse)
  | .value v => o = some (.observed .options_after_parse v)

instance (e : Expectation) (o : Option (Observation LuaValue)) :
    Decidable (expectationHolds e o) := by
  unfold expectationHolds
  cases e <;> infer_instance

def matchingOption (options : List Field) (name : String) (e : Expectation) : Bool :=
  decide (expectationHolds e (lookupOption options name))

theorem matchingOption_iff (options : List Field) (name : String) (e : Expectation) :
    matchingOption options name e = true ↔ expectationHolds e (lookupOption options name) := by
  simp [matchingOption]

theorem matchingOption_value_iff (options : List Field) (name : String) (v : LuaValue) :
    matchingOption options name (.value v) = true ↔
      lookupOption options name = some (.observed .options_after_parse v) := by
  rw [matchingOption_iff]
  rfl

theorem matchingOption_nil_iff (options : List Field) (name : String) :
    matchingOption options name .nil = true ↔
      lookupOption options name = some (.observedNil .options_after_parse) := by
  rw [matchingOption_iff]
  rfl

theorem matchingOption_unspecified (options : List Field) (name : String) :
    matchingOption options name .unspecified = true := by
  rw [matchingOption_iff]
  trivial

def gridOptionsMatch (options : List Field) (rate decay : Scalar)
    (additional : List NamedExpectation) : Bool :=
  matchingOption options "LR" (.value (.number rate)) &&
    matchingOption options "weightDecay" (.value (.number decay)) &&
    additional.all (fun e => matchingOption options e.name e.value)

theorem gridOptionsMatch_iff (options : List Field) (rate decay : Scalar)
    (additional : List NamedExpectation) :
    gridOptionsMatch options rate decay additional = true ↔
      lookupOption options "LR" = some (.observed .options_after_parse (.number rate)) ∧
      lookupOption options "weightDecay" = some (.observed .options_after_parse (.number decay)) ∧
      ∀ e ∈ additional, expectationHolds e.value (lookupOption options e.name) := by
  simp only [gridOptionsMatch, Bool.and_eq_true, List.all_eq_true,
    matchingOption_iff, expectationHolds, and_assoc]

/-- A match refers to exactly one captured option at each required name; it
does not select one entry from duplicate observations. -/
theorem gridOptionsMatch_unique (options : List Field) (rate decay : Scalar)
    (additional : List NamedExpectation) (h : gridOptionsMatch options rate decay additional = true) :
    options.filter (fun f => f.name == "LR") =
      [⟨"LR", .observed .options_after_parse (.number rate)⟩] ∧
    options.filter (fun f => f.name == "weightDecay") =
      [⟨"weightDecay", .observed .options_after_parse (.number decay)⟩] := by
  have hm := (gridOptionsMatch_iff _ _ _ _).mp h
  exact ⟨(lookupOption_eq_some _ _ _).mp hm.1, (lookupOption_eq_some _ _ _).mp hm.2.1⟩

/-- Both required observations have the original expected words. This links
the checked decimal conversion to supplied Context syntax, not to execution. -/
theorem gridOptionsMatch_original_words {v : V} {context : ContextRecord}
    (hc : readContextRecord v = some context) (rate decay : Scalar)
    (additional : List NamedExpectation)
    (h : gridOptionsMatch context.options rate decay additional = true) :
    (∃ i, atPath v [.key "options", .index i, .key "observation", .key "value",
        .key "value", .key "bits"] = some (.string (writeWord64 rate))) ∧
    (∃ i, atPath v [.key "options", .index i, .key "observation", .key "value",
        .key "value", .key "bits"] = some (.string (writeWord64 decay))) := by
  have hm := (gridOptionsMatch_iff _ _ _ _).mp h
  obtain ⟨i, _, _, _, hi⟩ := readContextRecord_option_word hc hm.1
  obtain ⟨j, _, _, _, hj⟩ := readContextRecord_option_word hc hm.2.1
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

theorem matched_loaded_coordinates (rateSyntax decaySyntax : V)
    (rate decay : LoadedCoordinate) (options : List Field)
    (additional : List NamedExpectation)
    (hr : readLoadedCoordinate rateSyntax = some rate)
    (hd : readLoadedCoordinate decaySyntax = some decay)
    (hm : gridOptionsMatch options rate.declared.expected decay.declared.expected additional = true) :
    lookupOption options "LR" = some (.observed .options_after_parse (.number rate.declared.expected)) ∧
    lookupOption options "weightDecay" =
      some (.observed .options_after_parse (.number decay.declared.expected)) ∧
    BinaryFloat.toRat rate.declared.expected = some rate.loaded ∧
    BinaryFloat.toRat decay.declared.expected = some decay.loaded ∧
    SignedNearest rate.decimal rate.declared.expected ∧
    SignedNearest decay.decimal decay.declared.expected := by
  have ho := (gridOptionsMatch_iff _ _ _ _).mp hm
  have hr' := readLoadedCoordinate_sound _ _ hr
  have hd' := readLoadedCoordinate_sound _ _ hd
  exact ⟨ho.1, ho.2.1, hr'.2.2.2.2.2, hd'.2.2.2.2.2, hr'.2.2.2.1, hd'.2.2.2.1⟩

def gridCellOptionsMatch (options : List Field) (g : LoadedGrid)
    (a : Fin g.rates.length) (d : Fin g.decays.length)
    (additional : List NamedExpectation) : Bool :=
  gridOptionsMatch options (g.rates.get a).declared.expected
    (g.decays.get d).declared.expected additional

/-- A captured cell uses the same original indices and exact loaded values as
the `ParameterGrid` consumed by finite-comparison theorems. -/
theorem matchedGridCell_values (rateSyntax decaySyntax : List V) (g : LoadedGrid)
    (hg : readLoadedGrid (.array rateSyntax) (.array decaySyntax) = some g)
    (a : Fin g.rates.length) (d : Fin g.decays.length) (options : List Field)
    (additional : List NamedExpectation)
    (hm : gridCellOptionsMatch options g a d additional = true) :
    (∃ w, lookupOption options "LR" = some (.observed .options_after_parse (.number w)) ∧
      BinaryFloat.toRat w = some (g.grid.learningRate a)) ∧
    (∃ w, lookupOption options "weightDecay" = some (.observed .options_after_parse (.number w)) ∧
      BinaryFloat.toRat w = some (g.grid.decay d)) := by
  obtain ⟨hr, hd, _⟩ := (readLoadedGrid_eq_some _ _ _).mp hg
  have rp := readLoadedAxis_positions _ _ hr
  have dp := readLoadedAxis_positions _ _ hd
  have hra := rp.2 a.val (by omega) a.isLt
  have hdd := dp.2 d.val (by omega) d.isLt
  have rrat := ((readLoadedCoordinate_eq_some _ _).mp hra).2
  have drat := ((readLoadedCoordinate_eq_some _ _).mp hdd).2
  have hv := readLoadedGrid_values _ _ _ hg
  have ho := (gridOptionsMatch_iff _ _ _ _).mp hm
  refine ⟨⟨(g.rates.get a).declared.expected, ho.1, ?_⟩,
    ⟨(g.decays.get d).declared.expected, ho.2.1, ?_⟩⟩
  · simpa only [hv.1 a] using rrat
  · simpa only [hv.2 d] using drat

end Decode
end AdamW.EmpiricalV2
