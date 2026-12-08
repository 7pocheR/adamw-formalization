import AdamW.EmpiricalV2PassDecode

/-!
# Structural reader of the version-2 `Context` record

The typed record `EmpiricalV2.ContextRecord` holds every member of the `Context` schema of
section 5 of `spec/empirical/v2/format.md`:

  Context = {id:ID, argv:String[], options:{name:String, observation:O(LuaValue)}[],
             artifacts:{role:Role, ref:Ref}[], randomRecords:O(Ref)}

It is named `ContextRecord` so that it does not conflict with `Execution.Context`, and the
closed role set is named `ArtifactRole` so that it does not shadow `EmpiricalTensor.Role`.
Options reuse the record `EmpiricalV2.Field` (name and `Observation LuaValue`); unlike the
optimizer state names of `readField`, option names are unrestricted strings.

Successful domain (`readContextRecord_eq_some`): `readContextRecord v = some c` exactly when
`v = writeContextRecord c` and `ContextGrammar c`, that is: `v` is the canonical encoding
(keys `contextKeys` in canonical order, recursively canonical members) of a record whose
identifier satisfies the `ID` grammar, whose option names strictly increase in Unicode scalar
order (sorted, no duplicate), whose artifacts strictly increase in the order of
(role tag text, reference ID) (sorted, no duplicate pair) and carry `Ref` grammar, and whose
observed random-record reference carries `Ref` grammar. Every option, every artifact and
every argument is kept in its original position; every observation alternative is kept with
its site and reason; every binary64 word (NaN payloads, infinities, signed zeros) is kept
bit for bit, by exact re-encoding.

Generic readers reused: `readID`, `readString`, `readArray`, `readRef` (the candidate of the
exact `readRefExact`), `readObservation`, `readLuaValue` (through `readObservation_lua`),
`exactEncoding`, `keep`, `writeField`, `writeFieldList`, `FieldNamesStrict`. Added here, for
lack of an existing one: the canonical `N` writer `writeN` with `readN_writeN`, the canonical
`Ref` writer `writeRef` with `readRefExact_eq_some`.

Option lookup: `lookupOption` returns the observation of the unique entry with a name and
rejects absent and repeated names (`lookupOption_eq_some`, `lookupOption_absent`,
`lookupOption_duplicate`); on a decoded record every option is found under its name
(`readContextRecord_option_complete`) and a found option recovers its original syntax,
including site and number word, string or Boolean (`readContextRecord_option_*`).

Checks performed here: the structural and grammar part of stage 2 for this record. Checks NOT
performed by the reader, provided as separate decidable functions where they depend on the
Context alone:
* stage-2 tag applicability (`contextTagsApplicable`): options admit every alternative except
  `notApplicable`; `randomRecords` admits `observed`, `unobserved` and `unknown` only;
* stage-4 site association (`contextSitesCorrect`): options at `options_after_parse`,
  `randomRecords` at `rng_state`; a wrong known site is retained by the reader, as the
  format requires for the later association diagnostic;
* Expected-dependent requiredness of `randomRecords` (`randomRecordsRequirementHolds`, given
  the document-level decision whether attachment `randomness` applies to this Context).
Not checked at all: reference resolution, length and SHA-256 (stage 3), the identity of
repeated reference IDs, argv correspondence to a command line or parser, option values
against expectations (grid consumer), the association of a Context to segments, runs and
its containing document. A successful read is not document conformance.
-/

namespace AdamW.EmpiricalV2

/-- Artifact roles of format section 5, a closed tag set. -/
inductive ArtifactRole where
  | source | wrapper | environment | loadedOptimizer | modelArchitecture | initialModel
  | initialOptimizer | criterion | executionRecord
  deriving DecidableEq, Repr

/-- One `{role, ref}` member of `Context.artifacts`. A reference tagged `executionRecord` is
not an execution proof. -/
structure Artifact where
  role : ArtifactRole
  ref : Ref
  deriving DecidableEq, Repr

/-- The complete version-2 `Context` record: every wire member has a field. Options keep
missingness, nil and every observed value; no option is dropped. -/
structure ContextRecord where
  id : String
  argv : List String
  options : List Field
  artifacts : List Artifact
  randomRecords : Observation Ref
  deriving DecidableEq, Repr

end AdamW.EmpiricalV2

namespace AdamW.EmpiricalV2.Decode

open EmpiricalWire

/-! ## Canonical `N` text -/

/-- The ASCII character of a decimal digit. -/
def decimalChar (d : Fin 10) : Char := Char.ofNat (48 + d.val)

theorem decimalChar_value : ∀ d : Fin 10, (decimalChar d).toNat - 48 = d.val := by
  decide +kernel

theorem decimalChar_digit : ∀ d : Fin 10, DecimalDigit (decimalChar d) := by
  decide +kernel

theorem decimalChar_leading : ∀ d : Fin 10, d.val ≠ 0 →
    49 ≤ (decimalChar d).toNat ∧ (decimalChar d).toNat ≤ 57 := by
  decide +kernel

/-- Decimal digits of `n`, most significant first, placed before `acc`. The first argument
bounds the number of steps; `n < fuel` suffices (`natDigitsCore_value`). -/
def natDigitsCore : Nat → Nat → List (Fin 10) → List (Fin 10)
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
      if h : n < 10 then ⟨n, h⟩ :: acc
      else natDigitsCore fuel (n / 10) (⟨n % 10, Nat.mod_lt _ (by decide)⟩ :: acc)

/-- The canonical decimal digits of `n`: `[0]` for zero, otherwise without a leading zero. -/
def natDigits (n : Nat) : List (Fin 10) := natDigitsCore (n + 1) n []

/-- One positional step, most significant digit first, as in `decimalValue`. -/
def digitStep (a : Nat) (d : Fin 10) : Nat := 10 * a + d.val

/-- Positional value of digits, most significant first. -/
def natDigitsValue (ds : List (Fin 10)) : Nat := ds.foldl digitStep 0

theorem foldl_digitStep (ds : List (Fin 10)) (a : Nat) :
    ds.foldl digitStep a = a * 10 ^ ds.length + ds.foldl digitStep 0 := by
  induction ds generalizing a with
  | nil => simp
  | cons d ds ih =>
      rw [List.foldl_cons, List.foldl_cons, ih (digitStep a d), ih (digitStep 0 d)]
      simp only [digitStep, List.length_cons]
      ring

theorem natDigitsValue_cons (d : Fin 10) (ds : List (Fin 10)) :
    natDigitsValue (d :: ds) = d.val * 10 ^ ds.length + natDigitsValue ds := by
  unfold natDigitsValue
  rw [List.foldl_cons, foldl_digitStep ds (digitStep 0 d)]
  simp [digitStep]

theorem natDigitsCore_value (fuel n : Nat) (acc : List (Fin 10)) (hn : n < fuel) :
    natDigitsValue (natDigitsCore fuel n acc) = n * 10 ^ acc.length + natDigitsValue acc := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ fuel ih =>
      by_cases h : n < 10
      · have hd : natDigitsCore (fuel + 1) n acc = ⟨n, h⟩ :: acc := by
          simp only [natDigitsCore, dif_pos h]
        rw [hd, natDigitsValue_cons]
        try rfl
      · have hd : natDigitsCore (fuel + 1) n acc =
            natDigitsCore fuel (n / 10) (⟨n % 10, Nat.mod_lt _ (by decide)⟩ :: acc) := by
          simp only [natDigitsCore, dif_neg h]
        rw [hd, ih (n / 10) _ (by omega), natDigitsValue_cons, List.length_cons]
        show n / 10 * 10 ^ (acc.length + 1) + (n % 10 * 10 ^ acc.length + natDigitsValue acc) =
          n * 10 ^ acc.length + natDigitsValue acc
        have hdm : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
        calc n / 10 * 10 ^ (acc.length + 1) + (n % 10 * 10 ^ acc.length + natDigitsValue acc)
            = (10 * (n / 10) + n % 10) * 10 ^ acc.length + natDigitsValue acc := by ring
          _ = n * 10 ^ acc.length + natDigitsValue acc := by rw [hdm]

theorem natDigitsCore_head (fuel n : Nat) (acc : List (Fin 10)) (hn : n < fuel)
    (hpos : 0 < n) : ∃ d ds, natDigitsCore fuel n acc = d :: ds ∧ d.val ≠ 0 := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ fuel ih =>
      by_cases h : n < 10
      · refine ⟨⟨n, h⟩, acc, ?_, ?_⟩
        · simp only [natDigitsCore, dif_pos h]
        · show n ≠ 0
          omega
      · have hd : natDigitsCore (fuel + 1) n acc =
            natDigitsCore fuel (n / 10) (⟨n % 10, Nat.mod_lt _ (by decide)⟩ :: acc) := by
          simp only [natDigitsCore, dif_neg h]
        rw [hd]
        exact ih (n / 10) _ (by omega) (by omega)

/-- The characters of the canonical `N` text of `n`. -/
def natChars (n : Nat) : List Char := (natDigits n).map decimalChar

/-- Canonical `N` syntax: the decimal text of `n`, `0` or without a leading zero. -/
def writeN (n : Nat) : V := .string (String.ofList (natChars n))

theorem natText_natChars (n : Nat) : NatText (String.ofList (natChars n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · decide +kernel
  · obtain ⟨d, ds, hds, hd⟩ := natDigitsCore_head (n + 1) n [] (by omega) hpos
    have hc : natChars n = decimalChar d :: ds.map decimalChar := by
      simp only [natChars, natDigits, hds, List.map_cons]
    unfold NatText
    rw [String.toList_ofList, hc]
    exact Or.inr ⟨(decimalChar_leading d hd).1, (decimalChar_leading d hd).2,
      fun c hc' => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc'
        exact decimalChar_digit e⟩

theorem foldl_decimalChars (ds : List (Fin 10)) (a : Nat) :
    (ds.map decimalChar).foldl (fun n c => 10 * n + (c.toNat - 48)) a =
      ds.foldl digitStep a := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
      show List.foldl (fun n c => 10 * n + (c.toNat - 48))
          (10 * a + ((decimalChar d).toNat - 48)) (ds.map decimalChar) =
        List.foldl digitStep (digitStep a d) ds
      rw [decimalChar_value d]
      exact ih (10 * a + d.val)

theorem decimalValue_natChars (n : Nat) : decimalValue (String.ofList (natChars n)) = n := by
  have hv := natDigitsCore_value (n + 1) n [] (by omega)
  have h0 : n * 10 ^ ([] : List (Fin 10)).length + natDigitsValue [] = n := by
    simp [natDigitsValue]
  have hf := foldl_decimalChars (natDigits n) 0
  unfold decimalValue
  rw [String.toList_ofList]
  exact hf.trans (hv.trans h0)

/-- The `N` reader accepts the canonical text of every natural number. -/
theorem readN_writeN (n : Nat) : readN (writeN n) = some n :=
  (readN_eq_some _ _).mpr ⟨_, rfl, natText_natChars n, decimalValue_natChars n⟩

theorem canonical_writeN (n : Nat) : canonical (writeN n) = true := by
  simp [writeN, canonical]

/-! ## References -/

def refKeys : List String := ["bytes", "id", "sha256"]

theorem refKeys_strict : KeysStrict refKeys := by decide +kernel

/-- Canonical `Ref` syntax. -/
def writeRef (r : Ref) : V :=
  .object [("bytes", writeN r.bytes), ("id", .string r.id), ("sha256", .string r.sha256)]

theorem canonical_writeRef (r : Ref) : canonical (writeRef r) = true := by
  rw [writeRef]
  refine canonical_object_of ?_ ?_
  · exact refKeys_strict
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [canonical, writeN]

/-- The existing `readRef` accepts the canonical encoding of every grammatical reference. -/
theorem readRef_writeRef (r : Ref) (h : RefGrammar r) : readRef (writeRef r) = some r := by
  apply (readRef_eq_some _ _).mpr
  refine ⟨[("bytes", writeN r.bytes), ("id", .string r.id), ("sha256", .string r.sha256)],
    writeN r.bytes, .string r.id, .string r.sha256, rfl, rfl, canonical_writeRef r,
    ?_, readN_writeN r.bytes, ?_, (readID_eq_some _ _).mpr ⟨rfl, h.1⟩, ?_,
    (readH_eq_some _ _).mpr ⟨rfl, h.2⟩⟩
  all_goals simp [lookupMember]

/-- `readRef` with exact re-encoding of the complete original object. -/
def readRefExact (v : V) : Option Ref := exactEncoding writeRef v (readRef v)

/-- Exact accepted domain: canonical encodings of references with `ID` and `H` grammar. No
hash is evaluated and no identifier is resolved. -/
theorem readRefExact_eq_some (v : V) (r : Ref) :
    readRefExact v = some r ↔ v = writeRef r ∧ RefGrammar r := by
  rw [readRefExact, exactEncoding_eq_some]
  constructor
  · rintro ⟨hr, he⟩
    exact ⟨he.symm, readRef_grammar v r hr⟩
  · rintro ⟨rfl, hg⟩
    exact ⟨readRef_writeRef r hg, rfl⟩

/-- Reference observations: all five alternatives, sites and reasons, exactly. -/
theorem readObservation_ref (v : V) (o : Observation Ref) :
    readObservation readRefExact v = some o ↔
      v = writeObservation writeRef o ∧ ObservedGrammar RefGrammar o :=
  readObservation_exactGrammar readRefExact writeRef RefGrammar readRefExact_eq_some
    canonical_writeRef v o

/-! ## Artifact roles -/

def roleText : ArtifactRole → String
  | .source => "source"
  | .wrapper => "wrapper"
  | .environment => "environment"
  | .loadedOptimizer => "loadedOptimizer"
  | .modelArchitecture => "modelArchitecture"
  | .initialModel => "initialModel"
  | .initialOptimizer => "initialOptimizer"
  | .criterion => "criterion"
  | .executionRecord => "executionRecord"

def allRoles : List ArtifactRole :=
  [.source, .wrapper, .environment, .loadedOptimizer, .modelArchitecture, .initialModel,
   .initialOptimizer, .criterion, .executionRecord]

/-- Closed tag set: any other string, and any non-string, is rejected. -/
def readRole : V → Option ArtifactRole := readEnum allRoles roleText

theorem readRole_eq_some (v : V) (r : ArtifactRole) :
    readRole v = some r ↔ v = .string (roleText r) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases r <;> decide +kernel

/-! ## Artifacts -/

def artifactKeys : List String := ["ref", "role"]

theorem artifactKeys_strict : KeysStrict artifactKeys := by decide +kernel

def writeArtifact (a : Artifact) : V :=
  .object [("ref", writeRef a.ref), ("role", .string (roleText a.role))]

/-- Produces a candidate only; `readArtifact` compares its complete encoding. -/
def artifactCandidate (v : V) : Option Artifact := do
  let ref ← (field? v "ref").bind readRefExact
  let role ← (field? v "role").bind readRole
  some ⟨role, ref⟩

def readArtifact (v : V) : Option Artifact := exactEncoding writeArtifact v (artifactCandidate v)

theorem canonical_writeArtifact (a : Artifact) : canonical (writeArtifact a) = true := by
  rw [writeArtifact]
  refine canonical_object_of ?_ ?_
  · exact artifactKeys_strict
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact canonical_writeRef a.ref
    · simp [canonical]

theorem artifactCandidate_encoded (a : Artifact) (h : RefGrammar a.ref) :
    artifactCandidate (writeArtifact a) = some a := by
  have href : readRefExact (writeRef a.ref) = some a.ref :=
    (readRefExact_eq_some _ _).mpr ⟨rfl, h⟩
  have hrole : readRole (.string (roleText a.role)) = some a.role :=
    (readRole_eq_some _ _).mpr rfl
  simp [artifactCandidate, writeArtifact, field?, members?, lookupMember, href, hrole]

/-- An artifact is accepted exactly in its canonical encoding, with a closed role and a
grammatical reference. -/
theorem readArtifact_eq_some (v : V) (a : Artifact) :
    readArtifact v = some a ↔ v = writeArtifact a ∧ RefGrammar a.ref := by
  rw [readArtifact, exactEncoding_eq_some]
  constructor
  · rintro ⟨hc, he⟩
    refine ⟨he.symm, ?_⟩
    obtain ⟨ref, href, rest⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨role, _, hfinal⟩ := Option.bind_eq_some_iff.mp rest
    have ha : (⟨role, ref⟩ : Artifact) = a := Option.some.inj hfinal
    subst ha
    obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp href
    exact ((readRefExact_eq_some _ _).mp hr).2
  · rintro ⟨rfl, hg⟩
    exact ⟨artifactCandidate_encoded a hg, rfl⟩

/-- Strict lexicographic order of (role tag text, reference ID), both in Unicode scalar
order: the format sorts artifacts by (role, ref.id) and rejects duplicate pairs. -/
def artifactLess (a b : Artifact) : Bool :=
  scalarLess (roleText a.role).toList (roleText b.role).toList ||
    (roleText a.role == roleText b.role && scalarLess a.ref.id.toList b.ref.id.toList)

/-- Sorted by (role, ref.id) without a repeated pair. Repeated roles with different
reference IDs are admitted. -/
def ArtifactPairsStrict (artifacts : List Artifact) : Prop :=
  artifacts.Pairwise (fun a b => artifactLess a b = true)

instance (artifacts : List Artifact) : Decidable (ArtifactPairsStrict artifacts) := by
  unfold ArtifactPairsStrict
  infer_instance

def ArtifactListGrammar (artifacts : List Artifact) : Prop :=
  (∀ a ∈ artifacts, RefGrammar a.ref) ∧ ArtifactPairsStrict artifacts

theorem artifactPairs_nodup {artifacts : List Artifact} (h : ArtifactPairsStrict artifacts) :
    (artifacts.map fun a => (a.role, a.ref.id)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine h.imp ?_
  intro a b hab he
  simp only [Prod.mk.injEq] at he
  obtain ⟨hr, hi⟩ := he
  simp [artifactLess, hr, hi, scalarLess_irrefl] at hab

def writeArtifactList (artifacts : List Artifact) : V := .array (artifacts.map writeArtifact)

/-- Every position must decode; nothing is removed, merged or reordered. -/
def readArtifactList (v : V) : Option (List Artifact) :=
  keep ArtifactPairsStrict (readArray readArtifact v)

theorem readArtifactList_eq_some (v : V) (artifacts : List Artifact) :
    readArtifactList v = some artifacts ↔
      v = writeArtifactList artifacts ∧ ArtifactListGrammar artifacts := by
  rw [readArtifactList, keep_eq_some, readArray_eq_some]
  constructor
  · rintro ⟨⟨xs, rfl, hxs⟩, hs⟩
    have h := (forall₂_encode_iff writeArtifact (fun a => RefGrammar a.ref) xs artifacts).mp
      (hxs.imp (fun x a ha => (readArtifact_eq_some x a).mp ha))
    refine ⟨?_, h.2, hs⟩
    show Value.array xs = Value.array (artifacts.map writeArtifact)
    rw [h.1]
  · rintro ⟨rfl, hg⟩
    refine ⟨⟨artifacts.map writeArtifact, rfl, ?_⟩, hg.2⟩
    exact ((forall₂_encode_iff writeArtifact (fun a => RefGrammar a.ref)
      (artifacts.map writeArtifact) artifacts).mpr ⟨rfl, hg.1⟩).imp
      (fun x a ha => (readArtifact_eq_some x a).mpr ha)

theorem canonical_writeArtifactList (artifacts : List Artifact) :
    canonical (writeArtifactList artifacts) = true := by
  rw [writeArtifactList, canonical_array_iff]
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact canonical_writeArtifact a

/-! ## Options

An option entry has the shape of `Field` (`writeField` is its canonical encoding), but its
name is any string: `readField` and its closed `stateNames` set are not used. -/

/-- Produces a candidate only; `readContextOption` compares its complete encoding. -/
def contextOptionCandidate (v : V) : Option Field := do
  let name ← (field? v "name").bind readString
  let observation ← (field? v "observation").bind (readObservation readLuaValue)
  some ⟨name, observation⟩

def readContextOption (v : V) : Option Field :=
  exactEncoding writeField v (contextOptionCandidate v)

theorem contextOptionCandidate_encoded (f : Field) :
    contextOptionCandidate (writeField f) = some f := by
  have hname : readString (.string f.name) = some f.name := (readString_eq_some _ _).mpr rfl
  have hobs : readObservation readLuaValue (writeObservation writeLuaValue f.observation) =
      some f.observation := (readObservation_lua _ _).mpr rfl
  simp [contextOptionCandidate, writeField, field?, members?, lookupMember, hname, hobs]

/-- An option entry is accepted exactly in its canonical encoding, for every name. -/
theorem readContextOption_eq_some (v : V) (f : Field) :
    readContextOption v = some f ↔ v = writeField f := by
  rw [readContextOption, exactEncoding_eq_some]
  constructor
  · rintro ⟨_, he⟩
    exact he.symm
  · rintro rfl
    exact ⟨contextOptionCandidate_encoded f, rfl⟩

/-- Every position must decode; names must strictly increase (sorted, no duplicate name).
Nothing is removed, merged or reordered. -/
def readContextOptions (v : V) : Option (List Field) :=
  keep FieldNamesStrict (readArray readContextOption v)

theorem readArray_contextOption_encoded (options : List Field) :
    readArray readContextOption (writeFieldList options) = some options := by
  apply (readArray_eq_some _ _ _).mpr
  refine ⟨options.map writeField, rfl, ?_⟩
  exact ((forall₂_encode_iff writeField (fun _ => True) (options.map writeField) options).mpr
    ⟨rfl, fun _ _ => trivial⟩).imp (fun x f hf => (readContextOption_eq_some x f).mpr hf.1)

theorem readContextOptions_eq_some (v : V) (options : List Field) :
    readContextOptions v = some options ↔
      v = writeFieldList options ∧ FieldNamesStrict options := by
  rw [readContextOptions, keep_eq_some, readArray_eq_some]
  constructor
  · rintro ⟨⟨xs, rfl, hxs⟩, hs⟩
    have h := (forall₂_encode_iff writeField (fun _ => True) xs options).mp
      (hxs.imp (fun x f hf => ⟨(readContextOption_eq_some x f).mp hf, trivial⟩))
    refine ⟨?_, hs⟩
    show Value.array xs = Value.array (options.map writeField)
    rw [h.1]
  · rintro ⟨rfl, hs⟩
    exact ⟨(readArray_eq_some _ _ _).mp (readArray_contextOption_encoded options), hs⟩

/-- An unsorted or repeated option name rejects the list, whatever the observations. -/
theorem readContextOptions_rejects_order (options : List Field)
    (h : ¬ FieldNamesStrict options) : readContextOptions (writeFieldList options) = none := by
  rw [readContextOptions, readArray_contextOption_encoded]
  simp [keep, h]

theorem fieldNamesStrict_nodup {fields : List Field} (h : FieldNamesStrict fields) :
    (fields.map Field.name).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine h.imp ?_
  intro a b hab he
  rw [he, scalarLess_irrefl] at hab
  cases hab

/-! ## Argument strings -/

def writeStrings (xs : List String) : V := .array (xs.map Value.string)

/-- Verbatim, in order; a non-string position rejects. -/
def readStrings (v : V) : Option (List String) := readArray readString v

theorem readStrings_eq_some (v : V) (xs : List String) :
    readStrings v = some xs ↔ v = writeStrings xs := by
  rw [readStrings, readArray_eq_some]
  constructor
  · rintro ⟨ys, rfl, hys⟩
    have h := (forall₂_encode_iff Value.string (fun _ => True) ys xs).mp
      (hys.imp (fun y x hy => ⟨(readString_eq_some y x).mp hy, trivial⟩))
    show Value.array ys = Value.array (xs.map Value.string)
    rw [h.1]
  · rintro rfl
    refine ⟨xs.map Value.string, rfl, ?_⟩
    exact ((forall₂_encode_iff Value.string (fun _ => True) (xs.map Value.string) xs).mpr
      ⟨rfl, fun _ _ => trivial⟩).imp (fun y x hy => (readString_eq_some y x).mpr hy.1)

theorem canonical_writeStrings (xs : List String) : canonical (writeStrings xs) = true := by
  rw [writeStrings, canonical_array_iff]
  intro x hx
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
  simp [canonical]

/-! ## Context -/

/-- `Context` keys in canonical order. -/
def contextKeys : List String := ["argv", "artifacts", "id", "options", "randomRecords"]

theorem contextKeys_strict : KeysStrict contextKeys := by decide +kernel

/-- Canonical `Context` syntax. -/
def writeContextRecord (c : ContextRecord) : V :=
  .object [("argv", writeStrings c.argv), ("artifacts", writeArtifactList c.artifacts),
    ("id", .string c.id), ("options", writeFieldList c.options),
    ("randomRecords", writeObservation writeRef c.randomRecords)]

theorem field_writeContext_argv (c : ContextRecord) :
    field? (writeContextRecord c) "argv" = some (writeStrings c.argv) := by
  simp [writeContextRecord, field?, members?, lookupMember]

theorem field_writeContext_artifacts (c : ContextRecord) :
    field? (writeContextRecord c) "artifacts" = some (writeArtifactList c.artifacts) := by
  simp [writeContextRecord, field?, members?, lookupMember]

theorem field_writeContext_id (c : ContextRecord) :
    field? (writeContextRecord c) "id" = some (.string c.id) := by
  simp [writeContextRecord, field?, members?, lookupMember]

theorem field_writeContext_options (c : ContextRecord) :
    field? (writeContextRecord c) "options" = some (writeFieldList c.options) := by
  simp [writeContextRecord, field?, members?, lookupMember]

theorem field_writeContext_randomRecords (c : ContextRecord) :
    field? (writeContextRecord c) "randomRecords" =
      some (writeObservation writeRef c.randomRecords) := by
  simp [writeContextRecord, field?, members?, lookupMember]

/-- Produces a candidate only; `readContextRecord` compares its complete encoding. -/
def contextCandidate (v : V) : Option ContextRecord := do
  let argv ← (field? v "argv").bind readStrings
  let artifacts ← (field? v "artifacts").bind readArtifactList
  let ident ← (field? v "id").bind readID
  let options ← (field? v "options").bind readContextOptions
  let randomRecords ← (field? v "randomRecords").bind (readObservation readRefExact)
  some ⟨ident, argv, options, artifacts, randomRecords⟩

/-- The structural reader of a version-2 `Context`. Contextual applicability, sites and
Expected-dependent requirements are separate checks (see the module documentation). -/
def readContextRecord (v : V) : Option ContextRecord :=
  exactEncoding writeContextRecord v (contextCandidate v)

/-- The grammar conditions of an accepted `Context` beyond its canonical encoding. -/
def ContextGrammar (c : ContextRecord) : Prop :=
  IDText c.id ∧ FieldNamesStrict c.options ∧ ArtifactListGrammar c.artifacts ∧
    ObservedGrammar RefGrammar c.randomRecords

theorem canonical_writeContextRecord (c : ContextRecord) :
    canonical (writeContextRecord c) = true := by
  rw [writeContextRecord]
  refine canonical_object_of ?_ ?_
  · exact contextKeys_strict
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact canonical_writeStrings c.argv
    · exact canonical_writeArtifactList c.artifacts
    · simp [canonical]
    · exact canonical_writeFieldList c.options
    · exact canonical_writeObservation writeRef canonical_writeRef c.randomRecords

theorem contextCandidate_encoded (c : ContextRecord) (h : ContextGrammar c) :
    contextCandidate (writeContextRecord c) = some c := by
  obtain ⟨hid, hopts, harts, hrr⟩ := h
  have h1 : readStrings (writeStrings c.argv) = some c.argv := (readStrings_eq_some _ _).mpr rfl
  have h2 : readArtifactList (writeArtifactList c.artifacts) = some c.artifacts :=
    (readArtifactList_eq_some _ _).mpr ⟨rfl, harts⟩
  have h3 : readID (.string c.id) = some c.id := (readID_eq_some _ _).mpr ⟨rfl, hid⟩
  have h4 : readContextOptions (writeFieldList c.options) = some c.options :=
    (readContextOptions_eq_some _ _).mpr ⟨rfl, hopts⟩
  have h5 : readObservation readRefExact (writeObservation writeRef c.randomRecords) =
      some c.randomRecords := (readObservation_ref _ _).mpr ⟨rfl, hrr⟩
  unfold contextCandidate
  refine Option.bind_eq_some_iff.mpr
    ⟨c.argv, Option.bind_eq_some_iff.mpr ⟨_, field_writeContext_argv c, h1⟩, ?_⟩
  refine Option.bind_eq_some_iff.mpr
    ⟨c.artifacts, Option.bind_eq_some_iff.mpr ⟨_, field_writeContext_artifacts c, h2⟩, ?_⟩
  refine Option.bind_eq_some_iff.mpr
    ⟨c.id, Option.bind_eq_some_iff.mpr ⟨_, field_writeContext_id c, h3⟩, ?_⟩
  refine Option.bind_eq_some_iff.mpr
    ⟨c.options, Option.bind_eq_some_iff.mpr ⟨_, field_writeContext_options c, h4⟩, ?_⟩
  refine Option.bind_eq_some_iff.mpr
    ⟨c.randomRecords, Option.bind_eq_some_iff.mpr ⟨_, field_writeContext_randomRecords c, h5⟩,
      ?_⟩
  rfl

/-- Exact accepted domain of the `Context` reader: canonical encodings of grammatical
records, and nothing else. -/
theorem readContextRecord_eq_some (v : V) (c : ContextRecord) :
    readContextRecord v = some c ↔ v = writeContextRecord c ∧ ContextGrammar c := by
  rw [readContextRecord, exactEncoding_eq_some]
  constructor
  · rintro ⟨hc, he⟩
    refine ⟨he.symm, ?_⟩
    obtain ⟨argv, _, rest⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨artifacts, harts, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨ident, hid, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨options, hopts, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨randomRecords, hrr, hfinal⟩ := Option.bind_eq_some_iff.mp rest
    have hrec : (⟨ident, argv, options, artifacts, randomRecords⟩ : ContextRecord) = c :=
      Option.some.inj hfinal
    subst hrec
    obtain ⟨_, _, hid'⟩ := Option.bind_eq_some_iff.mp hid
    obtain ⟨_, _, hopts'⟩ := Option.bind_eq_some_iff.mp hopts
    obtain ⟨_, _, harts'⟩ := Option.bind_eq_some_iff.mp harts
    obtain ⟨_, _, hrr'⟩ := Option.bind_eq_some_iff.mp hrr
    exact ⟨((readID_eq_some _ _).mp hid').2, ((readContextOptions_eq_some _ _).mp hopts').2,
      ((readArtifactList_eq_some _ _).mp harts').2, ((readObservation_ref _ _).mp hrr').2⟩
  · rintro ⟨rfl, hg⟩
    exact ⟨contextCandidate_encoded c hg, rfl⟩

/-- Roundtrip: decoding the encoding of a grammatical record returns that record. -/
theorem readContextRecord_writeContextRecord (c : ContextRecord) (h : ContextGrammar c) :
    readContextRecord (writeContextRecord c) = some c :=
  (readContextRecord_eq_some _ _).mpr ⟨rfl, h⟩

/-- Roundtrip: re-encoding an accepted record gives back the complete original syntax. -/
theorem readContextRecord_reencode {v : V} {c : ContextRecord}
    (accepted : readContextRecord v = some c) : writeContextRecord c = v :=
  ((readContextRecord_eq_some v c).mp accepted).1.symm

theorem readContextRecord_canonical {v : V} {c : ContextRecord}
    (accepted : readContextRecord v = some c) : canonical v = true := by
  rw [← readContextRecord_reencode accepted]
  exact canonical_writeContextRecord c

/-- Distinct syntax never decodes to the same record. -/
theorem readContextRecord_injective {v v' : V} {c : ContextRecord}
    (h : readContextRecord v = some c) (h' : readContextRecord v' = some c) : v = v' :=
  (readContextRecord_reencode h).symm.trans (readContextRecord_reencode h')

/-- Every member of an accepted `Context` is the canonical encoding of the decoded field. -/
theorem readContextRecord_preserves {v : V} {c : ContextRecord}
    (accepted : readContextRecord v = some c) :
    (field? v "id" = some (.string c.id) ∧ IDText c.id) ∧
    field? v "argv" = some (writeStrings c.argv) ∧
    (field? v "options" = some (writeFieldList c.options) ∧ FieldNamesStrict c.options) ∧
    (field? v "artifacts" = some (writeArtifactList c.artifacts) ∧
      ArtifactListGrammar c.artifacts) ∧
    (field? v "randomRecords" = some (writeObservation writeRef c.randomRecords) ∧
      ObservedGrammar RefGrammar c.randomRecords) := by
  obtain ⟨rfl, hid, hopts, harts, hrr⟩ := (readContextRecord_eq_some v c).mp accepted
  exact ⟨⟨field_writeContext_id c, hid⟩, field_writeContext_argv c,
    ⟨field_writeContext_options c, hopts⟩, ⟨field_writeContext_artifacts c, harts⟩,
    ⟨field_writeContext_randomRecords c, hrr⟩⟩

/-- Closed keys: any other key list, in particular an extra or missing member, rejects. -/
theorem readContextRecord_rejects_keys {members : List (String × V)}
    (hk : members.map Prod.fst ≠ contextKeys) : readContextRecord (.object members) = none := by
  cases hc : readContextRecord (.object members) with
  | none => rfl
  | some c =>
      exfalso
      obtain ⟨hv, _⟩ := (readContextRecord_eq_some _ c).mp hc
      apply hk
      rw [writeContextRecord] at hv
      cases hv
      rfl

theorem readContextRecord_none_of_options {v x : V} (hx : field? v "options" = some x)
    (hr : readContextOptions x = none) : readContextRecord v = none := by
  cases hc : readContextRecord v with
  | none => rfl
  | some c =>
      exfalso
      obtain ⟨hv, hg⟩ := (readContextRecord_eq_some v c).mp hc
      subst hv
      have hx' : writeFieldList c.options = x :=
        Option.some.inj ((field_writeContext_options c).symm.trans hx)
      subst hx'
      rw [(readContextOptions_eq_some _ _).mpr ⟨rfl, hg.2.1⟩] at hr
      cases hr

theorem readContextRecord_none_of_artifacts {v x : V} (hx : field? v "artifacts" = some x)
    (hr : readArtifactList x = none) : readContextRecord v = none := by
  cases hc : readContextRecord v with
  | none => rfl
  | some c =>
      exfalso
      obtain ⟨hv, hg⟩ := (readContextRecord_eq_some v c).mp hc
      subst hv
      have hx' : writeArtifactList c.artifacts = x :=
        Option.some.inj ((field_writeContext_artifacts c).symm.trans hx)
      subst hx'
      rw [(readArtifactList_eq_some _ _).mpr ⟨rfl, hg.2.2.1⟩] at hr
      cases hr

/-- Unsorted or repeated option names reject the `Context`. -/
theorem readContextRecord_rejects_option_order (c : ContextRecord)
    (h : ¬ FieldNamesStrict c.options) : readContextRecord (writeContextRecord c) = none :=
  readContextRecord_none_of_options (field_writeContext_options c)
    (readContextOptions_rejects_order c.options h)

theorem readContextRecord_rejects_duplicate_options (c : ContextRecord)
    (hd : ¬ (c.options.map Field.name).Nodup) :
    readContextRecord (writeContextRecord c) = none :=
  readContextRecord_rejects_option_order c (fun h => hd (fieldNamesStrict_nodup h))

theorem readArray_artifact_encoded (artifacts : List Artifact)
    (h : ∀ a ∈ artifacts, RefGrammar a.ref) :
    readArray readArtifact (writeArtifactList artifacts) = some artifacts := by
  apply (readArray_eq_some _ _ _).mpr
  refine ⟨artifacts.map writeArtifact, rfl, ?_⟩
  exact ((forall₂_encode_iff writeArtifact (fun a => RefGrammar a.ref)
    (artifacts.map writeArtifact) artifacts).mpr ⟨rfl, h⟩).imp
    (fun x a ha => (readArtifact_eq_some x a).mpr ha)

/-- Unsorted artifacts or a repeated (role, ref.id) pair reject the `Context`. -/
theorem readContextRecord_rejects_artifact_order (c : ContextRecord)
    (hg : ∀ a ∈ c.artifacts, RefGrammar a.ref) (h : ¬ ArtifactPairsStrict c.artifacts) :
    readContextRecord (writeContextRecord c) = none := by
  apply readContextRecord_none_of_artifacts (field_writeContext_artifacts c)
  rw [readArtifactList, readArray_artifact_encoded c.artifacts hg]
  simp [keep, h]

theorem readContextRecord_rejects_duplicate_artifacts (c : ContextRecord)
    (hg : ∀ a ∈ c.artifacts, RefGrammar a.ref)
    (hd : ¬ (c.artifacts.map fun a => (a.role, a.ref.id)).Nodup) :
    readContextRecord (writeContextRecord c) = none :=
  readContextRecord_rejects_artifact_order c hg (fun h => hd (artifactPairs_nodup h))

/-! ## Option lookup -/

/-- The element of a one-element list. -/
def uniqueEntry? {α : Type} : List α → Option α
  | [] => none
  | [a] => some a
  | _ :: _ :: _ => none

theorem uniqueEntry?_eq_some {α : Type} (xs : List α) (a : α) :
    uniqueEntry? xs = some a ↔ xs = [a] := by
  cases xs with
  | nil => simp [uniqueEntry?]
  | cons b t =>
      cases t with
      | nil => simp [uniqueEntry?]
      | cons c rest => simp [uniqueEntry?]

/-- The observation of the unique option with this name. An absent name and a repeated name
both give `none`; nothing is merged, defaulted or selected by position. -/
def lookupOption (options : List Field) (name : String) : Option (Observation LuaValue) :=
  (uniqueEntry? (options.filter (fun f => f.name == name))).map Field.observation

theorem lookupOption_eq_some (options : List Field) (name : String) (o : Observation LuaValue) :
    lookupOption options name = some o ↔
      options.filter (fun f => f.name == name) = [⟨name, o⟩] := by
  unfold lookupOption
  constructor
  · intro h
    cases hu : uniqueEntry? (options.filter (fun f => f.name == name)) with
    | none =>
        rw [hu] at h
        simp at h
    | some f =>
        rw [hu] at h
        have hfo : f.observation = o := Option.some.inj h
        have hl := (uniqueEntry?_eq_some _ _).mp hu
        have hmem : f ∈ options.filter (fun f => f.name == name) := by
          rw [hl]
          exact List.mem_singleton.mpr rfl
        have hname : f.name = name := by
          simpa using (List.mem_filter.mp hmem).2
        have hf : f = ⟨name, o⟩ := by
          cases f
          simp only [Field.mk.injEq]
          exact ⟨hname, hfo⟩
        rw [hl, hf]
  · intro h
    rw [h]
    try rfl

theorem lookupOption_mem {options : List Field} {name : String} {o : Observation LuaValue}
    (h : lookupOption options name = some o) : (⟨name, o⟩ : Field) ∈ options := by
  have hf := (lookupOption_eq_some options name o).mp h
  have hm : (⟨name, o⟩ : Field) ∈ options.filter (fun f => f.name == name) := by
    rw [hf]
    exact List.mem_singleton.mpr rfl
  exact (List.mem_filter.mp hm).1

theorem filter_name_eq_nil {options : List Field} {name : String}
    (h : ∀ f ∈ options, f.name ≠ name) : options.filter (fun f => f.name == name) = [] := by
  induction options with
  | nil => rfl
  | cons f fs ih =>
      have hne : f.name ≠ name := h f List.mem_cons_self
      have hrest : ∀ g ∈ fs, g.name ≠ name := fun g hg => h g (List.mem_cons_of_mem f hg)
      have hc : ¬ ((f.name == name) = true) := by simpa using hne
      rw [List.filter_cons, if_neg hc]
      exact ih hrest

/-- Absent name: no option is looked up, and no default is supplied. -/
theorem lookupOption_absent (options : List Field) (name : String)
    (h : ∀ f ∈ options, f.name ≠ name) : lookupOption options name = none := by
  unfold lookupOption
  rw [filter_name_eq_nil h]
  try rfl

/-- Repeated name: no entry is selected. -/
theorem lookupOption_duplicate (options : List Field) (name : String)
    (h : 2 ≤ (options.filter (fun f => f.name == name)).length) :
    lookupOption options name = none := by
  unfold lookupOption
  cases hf : options.filter (fun f => f.name == name) with
  | nil =>
      rw [hf] at h
      simp at h
  | cons a t =>
      cases t with
      | nil =>
          rw [hf] at h
          simp at h
      | cons b rest => rfl

theorem filter_name_of_mem {options : List Field} {f : Field}
    (hnd : (options.map Field.name).Nodup) (hf : f ∈ options) :
    options.filter (fun g => g.name == f.name) = [f] := by
  induction options with
  | nil => cases hf
  | cons g gs ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hg, hgs⟩ := hnd
      cases List.mem_cons.mp hf with
      | inl he =>
          rw [he]
          have hnil : gs.filter (fun x => x.name == g.name) = [] :=
            filter_name_eq_nil (fun x hx hxe => hg (List.mem_map.mpr ⟨x, hx, hxe⟩))
          have hc : (g.name == g.name) = true := by simp
          rw [List.filter_cons, if_pos hc, hnil]
      | inr hmem =>
          have hne : g.name ≠ f.name := fun he => hg (List.mem_map.mpr ⟨f, hmem, he.symm⟩)
          have hc : ¬ ((g.name == f.name) = true) := by simpa using hne
          rw [List.filter_cons, if_neg hc]
          exact ih hgs hmem

/-- With distinct names, every entry is found under its own name. -/
theorem lookupOption_of_mem {options : List Field} {f : Field}
    (hnd : (options.map Field.name).Nodup) (hf : f ∈ options) :
    lookupOption options f.name = some f.observation := by
  apply (lookupOption_eq_some _ _ _).mpr
  exact filter_name_of_mem hnd hf

/-- Completeness on decoded records: every option, consumed or not, is found under its name
with its observation unchanged. -/
theorem readContextRecord_option_complete {v : V} {c : ContextRecord}
    (accepted : readContextRecord v = some c) {f : Field} (hf : f ∈ c.options) :
    lookupOption c.options f.name = some f.observation :=
  lookupOption_of_mem
    (fieldNamesStrict_nodup ((readContextRecord_eq_some v c).mp accepted).2.2.1) hf

/-! ## Original syntax of decoded options -/

/-- Every decoded option keeps its array position: the original syntax below that position
is that of the canonical encoding of the decoded entry. -/
theorem readContextRecord_option_path {v : V} {c : ContextRecord}
    (accepted : readContextRecord v = some c) (i : Nat) (f : Field)
    (hi : c.options[i]? = some f) (rest : List PathStep) :
    atPath v (.key "options" :: .index i :: rest) = atPath (writeField f) rest := by
  obtain ⟨rfl, _⟩ := (readContextRecord_eq_some v c).mp accepted
  have hidx : index? (writeFieldList c.options) i = some (writeField f) := by
    simp [writeFieldList, index?, elements?, hi]
  simp only [atPath]
  rw [field_writeContext_options]
  exact congrArg (fun x => Option.bind x (fun child => atPath child rest)) hidx

theorem readContextRecord_option_syntax {v : V} {c : ContextRecord}
    (accepted : readContextRecord v = some c) {name : String} {o : Observation LuaValue}
    (h : lookupOption c.options name = some o) :
    ∃ i, atPath v [.key "options", .index i] = some (writeField ⟨name, o⟩) ∧
      atPath v [.key "options", .index i, .key "observation"] =
        some (writeObservation writeLuaValue o) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (lookupOption_mem h)
  refine ⟨i, ?_, ?_⟩
  · rw [readContextRecord_option_path accepted i _ hi]
    try rfl
  · rw [readContextRecord_option_path accepted i _ hi]
    simp [atPath, writeField, field?, members?, lookupMember]

/-- A looked-up number option recovers its original name, site and binary64 bits; the bit
text decodes to the same word (`readWord64_eq_some`). -/
theorem readContextRecord_option_word {v : V} {c : ContextRecord}
    (accepted : readContextRecord v = some c) {name : String} {site : Site} {w : Scalar}
    (h : lookupOption c.options name = some (.observed site (.number w))) :
    ∃ i, atPath v [.key "options", .index i, .key "name"] = some (.string name) ∧
      atPath v [.key "options", .index i, .key "observation", .key "site"] =
        some (.string (siteText site)) ∧
      atPath v [.key "options", .index i, .key "observation", .key "value", .key "kind"] =
        some (.string "number") ∧
      atPath v [.key "options", .index i, .key "observation", .key "value", .key "value",
        .key "bits"] = some (.string (writeWord64 w)) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (lookupOption_mem h)
  refine ⟨i, ?_, ?_, ?_, ?_⟩ <;> rw [readContextRecord_option_path accepted i _ hi] <;>
    simp [atPath, writeField, writeObservation, observedV, writeLuaValue, writeM, field?,
      members?, lookupMember]

/-- A looked-up string option recovers its original name, site and string. -/
theorem readContextRecord_option_string {v : V} {c : ContextRecord}
    (accepted : readContextRecord v = some c) {name : String} {site : Site} {s : String}
    (h : lookupOption c.options name = some (.observed site (.string s))) :
    ∃ i, atPath v [.key "options", .index i, .key "name"] = some (.string name) ∧
      atPath v [.key "options", .index i, .key "observation", .key "site"] =
        some (.string (siteText site)) ∧
      atPath v [.key "options", .index i, .key "observation", .key "value", .key "kind"] =
        some (.string "string") ∧
      atPath v [.key "options", .index i, .key "observation", .key "value", .key "value"] =
        some (.string s) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (lookupOption_mem h)
  refine ⟨i, ?_, ?_, ?_, ?_⟩ <;> rw [readContextRecord_option_path accepted i _ hi] <;>
    simp [atPath, writeField, writeObservation, observedV, writeLuaValue, field?,
      members?, lookupMember]

/-- A looked-up Boolean option recovers its original name, site and Boolean. -/
theorem readContextRecord_option_boolean {v : V} {c : ContextRecord}
    (accepted : readContextRecord v = some c) {name : String} {site : Site} {b : Bool}
    (h : lookupOption c.options name = some (.observed site (.boolean b))) :
    ∃ i, atPath v [.key "options", .index i, .key "name"] = some (.string name) ∧
      atPath v [.key "options", .index i, .key "observation", .key "site"] =
        some (.string (siteText site)) ∧
      atPath v [.key "options", .index i, .key "observation", .key "value", .key "kind"] =
        some (.string "boolean") ∧
      atPath v [.key "options", .index i, .key "observation", .key "value", .key "value"] =
        some (.boolean b) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (lookupOption_mem h)
  refine ⟨i, ?_, ?_, ?_, ?_⟩ <;> rw [readContextRecord_option_path accepted i _ hi] <;>
    simp [atPath, writeField, writeObservation, observedV, writeLuaValue, field?,
      members?, lookupMember]

/-- A looked-up nil option is the original `observedNil` object with its site: nil is
neither false, zero nor a missing capture. -/
theorem readContextRecord_option_nil {v : V} {c : ContextRecord}
    (accepted : readContextRecord v = some c) {name : String} {site : Site}
    (h : lookupOption c.options name = some (.observedNil site)) :
    ∃ i, atPath v [.key "options", .index i, .key "observation"] = some (nilV site) := by
  obtain ⟨i, _, hobs⟩ := readContextRecord_option_syntax accepted h
  exact ⟨i, hobs⟩

/-! ## Values observed at `options_after_parse`

These accessors fail closed: an absent or repeated name, a missingness alternative, nil, a
different site or a different kind gives `none`. Consumers that must distinguish these cases
(for example the grid gates of format section 7.2) use `lookupOption` directly. -/

/-- The value of the unique option `name` when it is observed at `options_after_parse`. -/
def optionAfterParse (c : ContextRecord) (name : String) : Option LuaValue :=
  (lookupOption c.options name).bind (Observation.atSite .options_after_parse)

theorem optionAfterParse_eq_some (c : ContextRecord) (name : String) (x : LuaValue) :
    optionAfterParse c name = some x ↔
      lookupOption c.options name = some (.observed .options_after_parse x) := by
  unfold optionAfterParse
  constructor
  · intro h
    obtain ⟨o, ho, hs⟩ := Option.bind_eq_some_iff.mp h
    exact ho.trans (congrArg some ((Observation.atSite_eq_some _ _ _).mp hs))
  · intro h
    exact Option.bind_eq_some_iff.mpr ⟨_, h, (Observation.atSite_eq_some _ _ _).mpr rfl⟩

def luaNumber? : LuaValue → Option Scalar
  | .boolean _ => none
  | .string _ => none
  | .number w => some w

theorem luaNumber?_eq_some (x : LuaValue) (w : Scalar) : luaNumber? x = some w ↔ x = .number w := by
  cases x <;> simp [luaNumber?]

/-- The binary64 word of the unique option `name`, observed at `options_after_parse` as a Lua
number. Every bit pattern is returned unchanged; no conversion to a rational is made. -/
def optionWord (c : ContextRecord) (name : String) : Option Scalar :=
  (optionAfterParse c name).bind luaNumber?

theorem optionWord_eq_some (c : ContextRecord) (name : String) (w : Scalar) :
    optionWord c name = some w ↔
      lookupOption c.options name = some (.observed .options_after_parse (.number w)) := by
  unfold optionWord
  constructor
  · intro h
    obtain ⟨x, hx, hw⟩ := Option.bind_eq_some_iff.mp h
    rw [(luaNumber?_eq_some _ _).mp hw] at hx
    exact (optionAfterParse_eq_some _ _ _).mp hx
  · intro h
    exact Option.bind_eq_some_iff.mpr ⟨_, (optionAfterParse_eq_some _ _ _).mpr h, rfl⟩

/-- A word read from an accepted `Context` is the word of its original bit text. -/
theorem readContextRecord_optionWord {v : V} {c : ContextRecord}
    (accepted : readContextRecord v = some c) {name : String} {w : Scalar}
    (h : optionWord c name = some w) :
    ∃ i, atPath v [.key "options", .index i, .key "name"] = some (.string name) ∧
      atPath v [.key "options", .index i, .key "observation", .key "site"] =
        some (.string (siteText .options_after_parse)) ∧
      atPath v [.key "options", .index i, .key "observation", .key "value", .key "value",
        .key "bits"] = some (.string (writeWord64 w)) ∧
      readWord64 (writeWord64 w) = some w := by
  obtain ⟨i, hn, hs, _, hb⟩ :=
    readContextRecord_option_word accepted ((optionWord_eq_some c name w).mp h)
  exact ⟨i, hn, hs, hb, (readWord64_eq_some _ _).mpr rfl⟩

/-! ## Contextual checks not performed by the reader

The reader retains every alternative and every known site. The following decidable functions
state the context-local rules of format sections 6 and 7.2; they are not applied by
`readContextRecord`. -/

/-- Stage-2 tag applicability of an option observation: options admit `observedNil`, and no
`InapplicableReason` applies to an option. -/
def optionTagApplicable : Observation LuaValue → Bool
  | .observed _ _ => true
  | .observedNil _ => true
  | .unobserved _ => true
  | .unknown _ => true
  | .notApplicable _ => false

/-- Stage-2 tag applicability of `randomRecords`: only options and optimizer fields admit
`observedNil`, and no `InapplicableReason` applies to random records. -/
def randomRecordsTagApplicable : Observation Ref → Bool
  | .observed _ _ => true
  | .observedNil _ => false
  | .unobserved _ => true
  | .unknown _ => true
  | .notApplicable _ => false

/-- The context-local part of stage-2 tag applicability. -/
def contextTagsApplicable (c : ContextRecord) : Bool :=
  c.options.all (fun f => optionTagApplicable f.observation) &&
    randomRecordsTagApplicable c.randomRecords

theorem contextTagsApplicable_iff (c : ContextRecord) :
    contextTagsApplicable c = true ↔
      (∀ f ∈ c.options, optionTagApplicable f.observation = true) ∧
        randomRecordsTagApplicable c.randomRecords = true := by
  simp [contextTagsApplicable, List.all_eq_true]

/-- Whether an observed or observed-nil alternative carries the given site. Missingness
alternatives carry no site. -/
def siteIs {α : Type} (site : Site) : Observation α → Bool
  | .observed s _ => decide (s = site)
  | .observedNil s => decide (s = site)
  | .unobserved _ => true
  | .unknown _ => true
  | .notApplicable _ => true

/-- Stage-4 site association: options at `options_after_parse`, `randomRecords` at
`rng_state`. A wrong known site is an association error at the observation, so the reader
retains it. -/
def contextSitesCorrect (c : ContextRecord) : Bool :=
  c.options.all (fun f => siteIs .options_after_parse f.observation) &&
    siteIs .rng_state c.randomRecords

theorem contextSitesCorrect_iff (c : ContextRecord) :
    contextSitesCorrect c = true ↔
      (∀ f ∈ c.options, siteIs .options_after_parse f.observation = true) ∧
        siteIs .rng_state c.randomRecords = true := by
  simp [contextSitesCorrect, List.all_eq_true]

/-- Expected-dependent requiredness of `randomRecords` (attachment `randomness`): when
`required`, `notRequested` is not permitted; other missingness tags remain permitted.
Whether the attachment applies to this Context (some in-domain run whose segment names it
requests `randomness`, and Expected has no schema error) is a document-level relation that
is not computed here. -/
def randomRecordsRequirementHolds (required : Bool) (c : ContextRecord) : Bool :=
  !(required && decide (c.randomRecords = .unobserved .notRequested))

end AdamW.EmpiricalV2.Decode
