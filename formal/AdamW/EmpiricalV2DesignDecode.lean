import AdamW.EmpiricalV2ConditionsDecode

/-!
# Structural readers of the version-2 `Seed`, `Checkpoint`, `Rule` and `Design` records

Typed records and readers for four records of the independent Expected document (section 4 of
`spec/empirical/v2/format.md`):

    Seed       = {id:ID, generators:{name:ID, seed:N|null}[]}
    Checkpoint = {id:ID, budget:Q, epoch:N, updates:N}
    Design     = {unit:"epochs"|"updates"|"seconds", horizon:Q, checkpoints:Checkpoint[],
                  eligible:N[], rule:Rule, conditions:Conditions}
    Rule       = {kind:"finalEligible"} | {kind:"earliestBest", metric:Metric}

Existing types are reused: `ExperimentComparisons.BudgetUnit` for the unit, `ClassificationMetric`
for the metric, `ExperimentDesign.EndpointRule` for the rule, `RationalRecord` for every `Q`, and
`ExperimentDesign.DeclaredConditions`, read by the existing `readConditions`, for the conditions.
Members without a field in those types are kept in `GeneratorSeedRecord`, `SeedRecord`,
`CheckpointRecord` and `DesignRecord`: checkpoint identifiers, declared epochs and update counts,
both integer components of every `Q`, and the eligible list in declared order.

## Successful domains

* `readGeneratorSeedRecord`, `readSeedRecord`, `readCheckpointRecord`, `readDesignRecord`: a
  canonical object whose keys are exactly the declared keys in canonical order, every member
  accepted by its member reader (`*_eq_some`), stated member by member in terms of the original
  syntax by `*_iff_members`. Arrays are read position by position. Nothing is removed, merged,
  sorted or deduplicated (`List.Forall₂` in the characterizations and the `*_positions` theorems).
* `readNullableN`: `null` gives `none` and canonical `N` text gives `some` of its value
  (`readNullableN_eq_some`). A null seed is neither zero nor an assertion that the generator was
  unused.
* `readEndpointRule` accepts exactly the canonical encodings `writeEndpointRule r`
  (`readEndpointRule_eq_some`). `readBudgetUnit` and `readClassificationMetric` accept exactly the
  literal tag strings.
* Every `Q` member is read by `readRationalRecord`, which keeps both components and requires a
  positive denominator and coprime components. Its exact rational is `RationalRecord.value`.

## Separate consistency checks

The readers impose no relation between members. The relations of format section 4 are separate
decidable predicates:
* `SeedValid`: generator names strictly increase in Unicode scalar order, so they are sorted and
  unique.
* `SeedsValid`: seed identifiers are unique. Their declared order is kept and is not required to
  be sorted.
* `DesignValid`: checkpoint identifiers are unique (not sorted); the horizon and every budget are
  nonnegative; budgets are nondecreasing in array order and bounded by the horizon; eligible
  indices strictly increase and are below the number of checkpoints; the conditions satisfy
  `ConditionsValid`.
Empty checkpoint, eligible, seed and generator arrays satisfy these relations. No positivity of the
horizon, budgets, epochs or counts is required, and no relation between budget, epoch and updates
is imposed.

## Projection

For a valid design, `DesignRecord.toPlan` and `DesignRecord.toDesign` construct the existing
`CheckpointPlan d.unit d.checkpoints.length` and `ExperimentDesign.Design`; `toDesign?` exists
exactly for valid designs (`toDesign?_isSome_iff`, `toDesign?_of_readValid`). Budgets are the
declared exact rationals at each array position, and the declared record at a projected index is
the decoding of the original checkpoint object at that position (`checkpointAt_syntax`). The
horizon, rule and conditions are the declared ones. The eligible finite set contains exactly the
declared indices (`toDesign_eligible_iff`, `eligible_complete`), and the declared list is the
unique strictly increasing list with those members (`eligible_recovered`). An empty eligible list
gives no selected checkpoint (`selection_none_iff`). An endpoint under the projected design
addresses a declared eligible checkpoint, whose declared record `checkpointAt` keeps its
identifier, epoch and update count, and reports its declared budget (`endpoint_declared`).

Not performed here: the enclosing Experiment record and its training/conditions relation, stage-2
error pointers and codes, reference resolution, and any association with observed runs or
captures. Declarations are not observations of an execution.
-/

namespace AdamW.EmpiricalV2

open ExperimentComparisons ExperimentDesign

/-- One member of `Seed.generators`, `{name:ID, seed:N|null}`. `seed = none` is the explicit
`null`: the seed of that generator is unspecified. It is neither zero nor an assertion that the
generator was unused. An explicit `"0"` is `some 0`. -/
structure GeneratorSeedRecord where
  name : String
  seed : Option Nat
  deriving DecidableEq, Repr

/-- Every member of a version-2 `Seed`. Generators keep their array order and multiplicity. -/
structure SeedRecord where
  id : String
  generators : List GeneratorSeedRecord
  deriving DecidableEq, Repr

/-- Every member of a version-2 `Checkpoint`. `budget` keeps both supplied integer components;
its exact rational is `budget.value`. `epoch` and `updates` are independent declarations. -/
structure CheckpointRecord where
  id : String
  budget : RationalRecord
  epoch : Nat
  updates : Nat
  deriving DecidableEq, Repr

/-- Every member of a version-2 `Design`. Checkpoints keep their array order, which becomes the
chronological index order of the projected plan. `eligible` keeps its array order and
multiplicity; its consistency is checked separately. -/
structure DesignRecord where
  unit : BudgetUnit
  horizon : RationalRecord
  checkpoints : List CheckpointRecord
  eligible : List Nat
  rule : EndpointRule
  conditions : DeclaredConditions
  deriving DecidableEq, Repr

end AdamW.EmpiricalV2

namespace AdamW.EmpiricalV2.Decode

open EmpiricalWire ExperimentComparisons ExperimentDesign

/-! ## Members of a closed object -/

/-- A member is accepted by its reader exactly when the original member value is. -/
theorem readerMember_iff {α : Type} {v : V} {members : List (String × V)}
    (hv : v = .object members) (key : String) (reader : V → Option α) (a : α) :
    memberRead members key reader = some a ↔
      ∃ child, field? v key = some child ∧ reader child = some a :=
  ⟨fieldsRead hv, fun ⟨_, hc, hr⟩ => memberRead_of_field hv hc hr⟩

/-- A natural-number member: its exact decimal text and its value. -/
theorem natMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (n : Nat) :
    memberRead members key readN = some n ↔
      ∃ s, field? v key = some (.string s) ∧ NatText s ∧ decimalValue s = n := by
  constructor
  · intro h
    obtain ⟨child, hc, hr⟩ := fieldsRead hv h
    obtain ⟨s, hs, ht, hd⟩ := (readN_eq_some _ _).mp hr
    exact ⟨s, hc.trans (congrArg some hs), ht, hd⟩
  · rintro ⟨s, hc, ht, hd⟩
    exact memberRead_of_field hv hc ((readN_eq_some _ _).mpr ⟨s, rfl, ht, hd⟩)

/-- An array member: every original position is read in place. -/
theorem arrayMember_iff {α : Type} {v : V} {members : List (String × V)}
    (hv : v = .object members) (key : String) (reader : V → Option α) (ys : List α) :
    memberRead members key (readArray reader) = some ys ↔
      ∃ xs, field? v key = some (.array xs) ∧
        List.Forall₂ (fun x y => reader x = some y) xs ys := by
  constructor
  · intro h
    obtain ⟨child, hc, hr⟩ := fieldsRead hv h
    obtain ⟨xs, hx, hf⟩ := (readArray_eq_some _ _ _).mp hr
    exact ⟨xs, hc.trans (congrArg some hx), hf⟩
  · rintro ⟨xs, hc, hf⟩
    exact memberRead_of_field hv hc ((readArray_eq_some _ _ _).mpr ⟨xs, rfl, hf⟩)

/-- A `Q` member: both original components and the reduced-fraction condition. -/
theorem rationalMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (r : RationalRecord) :
    memberRead members key readRationalRecord = some r ↔
      ∃ child, field? v key = some child ∧ RationalFields child r ∧ r.Valid := by
  constructor
  · intro h
    obtain ⟨child, hc, hr⟩ := fieldsRead hv h
    exact ⟨child, hc, (readRationalRecord_eq_some _ _).mp hr⟩
  · rintro ⟨child, hc, hf, hvalid⟩
    exact memberRead_of_field hv hc ((readRationalRecord_eq_some _ _).mpr ⟨hf, hvalid⟩)

/-! ## Nullable natural numbers -/

/-- `N|null`. The JSON `null` gives `none`; canonical `N` text gives `some` of its value. Every
other value, including the string `"null"`, is rejected. -/
def readNullableN : V → Option (Option Nat)
  | .null => some none
  | .string text => (readN (.string text)).map some
  | .object _ => none
  | .array _ => none
  | .boolean _ => none

/-- Canonical `N|null` syntax. -/
def writeNullableN : Option Nat → V
  | none => .null
  | some n => writeN n

/-- The original syntax of a nullable natural number: exactly `null` for `none`, and `N` text with
value `n` for `some n`. -/
def NullableNText (v : V) : Option Nat → Prop
  | none => v = .null
  | some n => ∃ s, v = .string s ∧ NatText s ∧ decimalValue s = n

theorem readNullableN_string (text : String) :
    readNullableN (.string text) = (readN (.string text)).map some := rfl

theorem readNullableN_eq_some (v : V) (o : Option Nat) :
    readNullableN v = some o ↔ NullableNText v o := by
  cases v with
  | object _ => cases o <;> simp [readNullableN, NullableNText]
  | array _ => cases o <;> simp [readNullableN, NullableNText]
  | boolean _ => cases o <;> simp [readNullableN, NullableNText]
  | null => cases o <;> simp [readNullableN, NullableNText]
  | string text =>
      rw [readNullableN_string]
      cases o with
      | none =>
          constructor
          · intro h
            obtain ⟨m, _, hm⟩ := Option.map_eq_some_iff.mp h
            cases hm
          · intro h
            simp [NullableNText] at h
      | some n =>
          constructor
          · intro h
            obtain ⟨m, hr, hm⟩ := Option.map_eq_some_iff.mp h
            cases hm
            exact (readN_eq_some _ _).mp hr
          · intro h
            exact Option.map_eq_some_iff.mpr ⟨n, (readN_eq_some (.string text) n).mpr h, rfl⟩

theorem readNullableN_write (o : Option Nat) : readNullableN (writeNullableN o) = some o := by
  cases o with
  | none => rfl
  | some n =>
      have hw : writeNullableN (some n) = .string (String.ofList (natChars n)) := rfl
      rw [hw, readNullableN_string]
      exact congrArg (Option.map some) (readN_writeN n)

theorem canonical_writeNullableN (o : Option Nat) : canonical (writeNullableN o) = true := by
  cases o with
  | none => decide +kernel
  | some n => exact canonical_writeN n

/-! ## Generators -/

/-- Generator keys in canonical order. -/
def generatorSeedKeys : List String := ["name", "seed"]

theorem generatorSeedKeys_strict : KeysStrict generatorSeedKeys := by decide +kernel

/-- The structural reader of one `{name:ID, seed:N|null}` member. The order of a generator list
is the separate check `GeneratorNamesStrict`. -/
def readGeneratorSeedRecord (v : V) : Option GeneratorSeedRecord := do
  let members ← closedObject generatorSeedKeys v
  let name ← memberRead members "name" readID
  let seed ← memberRead members "seed" readNullableN
  some ⟨name, seed⟩

def GeneratorSeedFields (v : V) (g : GeneratorSeedRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = generatorSeedKeys ∧
    canonical v = true ∧
    memberRead members "name" readID = some g.name ∧
    memberRead members "seed" readNullableN = some g.seed

theorem readGeneratorSeedRecord_eq_some (v : V) (g : GeneratorSeedRecord) :
    readGeneratorSeedRecord v = some g ↔ GeneratorSeedFields v g := by
  constructor
  · intro h
    unfold readGeneratorSeedRecord at h
    obtain ⟨members, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h0, h1⟩
  · rintro ⟨members, hv, hk, hc, h0, h1⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    simp only [readGeneratorSeedRecord, Option.bind_eq_bind, hm, Option.bind_some, h0, h1]

/-- Member-by-member characterization in terms of the original syntax: `null` exactly for an
unspecified seed, and `N` text with the decoded value otherwise. -/
theorem readGeneratorSeedRecord_iff_members (v : V) (g : GeneratorSeedRecord) :
    readGeneratorSeedRecord v = some g ↔
      (∃ members, v = .object members ∧ members.map Prod.fst = generatorSeedKeys) ∧
      canonical v = true ∧
      (field? v "name" = some (.string g.name) ∧ IDText g.name) ∧
      (∃ child, field? v "seed" = some child ∧ NullableNText child g.seed) := by
  rw [readGeneratorSeedRecord_eq_some]
  constructor
  · rintro ⟨members, hv, hk, hc, h0, h1⟩
    obtain ⟨child, hchild, hr⟩ := fieldsRead hv h1
    exact ⟨⟨members, hv, hk⟩, hc, (idMember_iff hv _ _).mp h0,
      ⟨child, hchild, (readNullableN_eq_some _ _).mp hr⟩⟩
  · rintro ⟨⟨members, hv, hk⟩, hc, h0, ⟨child, hchild, hn⟩⟩
    exact ⟨members, hv, hk, hc, (idMember_iff hv _ _).mpr h0,
      memberRead_of_field hv hchild ((readNullableN_eq_some _ _).mpr hn)⟩

theorem readGeneratorSeedRecord_grammar {v : V} {g : GeneratorSeedRecord}
    (accepted : readGeneratorSeedRecord v = some g) : IDText g.name :=
  ((readGeneratorSeedRecord_iff_members v g).mp accepted).2.2.1.2

/-- Canonical generator syntax. -/
def writeGeneratorSeedRecord (g : GeneratorSeedRecord) : V :=
  .object [("name", .string g.name), ("seed", writeNullableN g.seed)]

theorem canonical_writeGeneratorSeedRecord (g : GeneratorSeedRecord) :
    canonical (writeGeneratorSeedRecord g) = true := by
  rw [writeGeneratorSeedRecord]
  refine canonical_object_of ?_ ?_
  · exact generatorSeedKeys_strict
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [canonical]
    · exact canonical_writeNullableN g.seed

theorem field_writeGeneratorSeedRecord (g : GeneratorSeedRecord) :
    field? (writeGeneratorSeedRecord g) "name" = some (.string g.name) ∧
    field? (writeGeneratorSeedRecord g) "seed" = some (writeNullableN g.seed) := by
  refine ⟨?_, ?_⟩ <;> simp [writeGeneratorSeedRecord, field?, members?, lookupMember]

/-- Non-vacuity: the canonical encoding of every generator with an `ID` name is accepted and
decodes to that generator, for a null and for an explicit seed. -/
theorem readGeneratorSeedRecord_write (g : GeneratorSeedRecord) (h : IDText g.name) :
    readGeneratorSeedRecord (writeGeneratorSeedRecord g) = some g := by
  obtain ⟨f1, f2⟩ := field_writeGeneratorSeedRecord g
  apply (readGeneratorSeedRecord_iff_members _ _).mpr
  exact ⟨⟨_, rfl, rfl⟩, canonical_writeGeneratorSeedRecord g, ⟨f1, h⟩,
    ⟨_, f2, (readNullableN_eq_some _ _).mp (readNullableN_write g.seed)⟩⟩

theorem readGeneratorSeedRecord_write_iff (g : GeneratorSeedRecord) :
    readGeneratorSeedRecord (writeGeneratorSeedRecord g) = some g ↔ IDText g.name :=
  ⟨readGeneratorSeedRecord_grammar, readGeneratorSeedRecord_write g⟩

/-! ## Seeds -/

/-- `Seed` keys in canonical order. -/
def seedKeys : List String := ["generators", "id"]

theorem seedKeys_strict : KeysStrict seedKeys := by decide +kernel

/-- The structural reader of a version-2 `Seed`. Generator order and uniqueness are the separate
check `SeedValid`. -/
def readSeedRecord (v : V) : Option SeedRecord := do
  let members ← closedObject seedKeys v
  let generators ← memberRead members "generators" (readArray readGeneratorSeedRecord)
  let ident ← memberRead members "id" readID
  some ⟨ident, generators⟩

def SeedFields (v : V) (s : SeedRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = seedKeys ∧
    canonical v = true ∧
    memberRead members "generators" (readArray readGeneratorSeedRecord) = some s.generators ∧
    memberRead members "id" readID = some s.id

theorem readSeedRecord_eq_some (v : V) (s : SeedRecord) :
    readSeedRecord v = some s ↔ SeedFields v s := by
  constructor
  · intro h
    unfold readSeedRecord at h
    obtain ⟨members, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h0, h1⟩
  · rintro ⟨members, hv, hk, hc, h0, h1⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    simp only [readSeedRecord, Option.bind_eq_bind, hm, Option.bind_some, h0, h1]

/-- Member-by-member characterization in terms of the original syntax. Generators correspond
position by position, keeping order and multiplicity. -/
theorem readSeedRecord_iff_members (v : V) (s : SeedRecord) :
    readSeedRecord v = some s ↔
      (∃ members, v = .object members ∧ members.map Prod.fst = seedKeys) ∧
      canonical v = true ∧
      (∃ xs, field? v "generators" = some (.array xs) ∧
        List.Forall₂ (fun x g => GeneratorSeedFields x g) xs s.generators) ∧
      (field? v "id" = some (.string s.id) ∧ IDText s.id) := by
  rw [readSeedRecord_eq_some]
  constructor
  · rintro ⟨members, hv, hk, hc, h0, h1⟩
    obtain ⟨xs, hx, hf⟩ := (arrayMember_iff hv _ _ _).mp h0
    exact ⟨⟨members, hv, hk⟩, hc,
      ⟨xs, hx, hf.imp (fun x g h => (readGeneratorSeedRecord_eq_some x g).mp h)⟩,
      (idMember_iff hv _ _).mp h1⟩
  · rintro ⟨⟨members, hv, hk⟩, hc, ⟨xs, hx, hf⟩, h1⟩
    exact ⟨members, hv, hk, hc,
      (arrayMember_iff hv _ _ _).mpr
        ⟨xs, hx, hf.imp (fun x g h => (readGeneratorSeedRecord_eq_some x g).mpr h)⟩,
      (idMember_iff hv _ _).mpr h1⟩

/-- Order and multiplicity of the generators: position `i` of the original array decodes to
position `i` of `generators`, and both have the same length. -/
theorem readSeedRecord_generator_positions {v : V} {s : SeedRecord}
    (accepted : readSeedRecord v = some s) :
    ∃ xs, field? v "generators" = some (.array xs) ∧ xs.length = s.generators.length ∧
      ∀ i (hx : i < xs.length) (hy : i < s.generators.length),
        readGeneratorSeedRecord (xs.get ⟨i, hx⟩) = some (s.generators.get ⟨i, hy⟩) := by
  obtain ⟨members, hv, _, _, h0, _⟩ := (readSeedRecord_eq_some v s).mp accepted
  obtain ⟨xs, hx, hf⟩ := (arrayMember_iff hv _ _ _).mp h0
  exact ⟨xs, hx, readArray_positions _ xs _ ((readArray_eq_some _ _ _).mpr ⟨xs, rfl, hf⟩)⟩

/-- The grammar of every decoded `Seed`. -/
def SeedGrammar (s : SeedRecord) : Prop := IDText s.id ∧ ∀ g ∈ s.generators, IDText g.name

instance (s : SeedRecord) : Decidable (SeedGrammar s) := by
  unfold SeedGrammar
  infer_instance

/-- A right-hand member of a pointwise relation has a related left-hand member. -/
theorem forall₂_right_mem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil =>
      intro y hy
      simp at hy
  | cons hr _ ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨_, List.mem_cons_self, hr⟩
      · obtain ⟨x, hx, hxy⟩ := ih y hy'
        exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem readSeedRecord_grammar {v : V} {s : SeedRecord} (accepted : readSeedRecord v = some s) :
    SeedGrammar s := by
  obtain ⟨_, _, ⟨xs, _, hf⟩, ⟨_, hid⟩⟩ := (readSeedRecord_iff_members v s).mp accepted
  refine ⟨hid, fun g hg => ?_⟩
  obtain ⟨x, _, hx⟩ := forall₂_right_mem hf g hg
  exact readGeneratorSeedRecord_grammar ((readGeneratorSeedRecord_eq_some x g).mpr hx)

/-- Canonical `Seed` syntax. -/
def writeSeedRecord (s : SeedRecord) : V :=
  .object [("generators", .array (s.generators.map writeGeneratorSeedRecord)),
    ("id", .string s.id)]

theorem canonical_generatorSeedArray (gs : List GeneratorSeedRecord) :
    canonical (.array (gs.map writeGeneratorSeedRecord)) = true := by
  rw [canonical_array_iff]
  intro x hx
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
  exact canonical_writeGeneratorSeedRecord g

theorem canonical_writeSeedRecord (s : SeedRecord) : canonical (writeSeedRecord s) = true := by
  rw [writeSeedRecord]
  refine canonical_object_of ?_ ?_
  · exact seedKeys_strict
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact canonical_generatorSeedArray s.generators
    · simp [canonical]

theorem field_writeSeedRecord (s : SeedRecord) :
    field? (writeSeedRecord s) "generators" =
      some (.array (s.generators.map writeGeneratorSeedRecord)) ∧
    field? (writeSeedRecord s) "id" = some (.string s.id) := by
  refine ⟨?_, ?_⟩ <;> simp [writeSeedRecord, field?, members?, lookupMember]

theorem forall₂_generatorSeedFields (gs : List GeneratorSeedRecord)
    (h : ∀ g ∈ gs, IDText g.name) :
    List.Forall₂ (fun x g => GeneratorSeedFields x g) (gs.map writeGeneratorSeedRecord) gs := by
  induction gs with
  | nil => exact List.Forall₂.nil
  | cons g gs ih =>
      exact List.Forall₂.cons
        ((readGeneratorSeedRecord_eq_some _ _).mp
          (readGeneratorSeedRecord_write g (h g List.mem_cons_self)))
        (ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')))

/-- Non-vacuity: the canonical encoding of every grammatical `Seed`, including one with no
generator, is accepted and decodes to that record. -/
theorem readSeedRecord_write (s : SeedRecord) (h : SeedGrammar s) :
    readSeedRecord (writeSeedRecord s) = some s := by
  obtain ⟨f1, f2⟩ := field_writeSeedRecord s
  apply (readSeedRecord_iff_members _ _).mpr
  exact ⟨⟨_, rfl, rfl⟩, canonical_writeSeedRecord s,
    ⟨_, f1, forall₂_generatorSeedFields s.generators h.2⟩, ⟨f2, h.1⟩⟩

theorem readSeedRecord_write_iff (s : SeedRecord) :
    readSeedRecord (writeSeedRecord s) = some s ↔ SeedGrammar s :=
  ⟨readSeedRecord_grammar, readSeedRecord_write s⟩

/-- An Experiment's `seeds` array: every position is read in place. -/
def readSeedRecords (v : V) : Option (List SeedRecord) := readArray readSeedRecord v

/-! ## Checkpoints -/

/-- `Checkpoint` keys in canonical order. -/
def checkpointKeys : List String := ["budget", "epoch", "id", "updates"]

theorem checkpointKeys_strict : KeysStrict checkpointKeys := by decide +kernel

/-- The structural reader of a version-2 `Checkpoint`. The budget keeps both components; its
sign, its order relative to other budgets and its bound by the horizon are checked by
`DesignValid`. -/
def readCheckpointRecord (v : V) : Option CheckpointRecord := do
  let members ← closedObject checkpointKeys v
  let budget ← memberRead members "budget" readRationalRecord
  let epoch ← memberRead members "epoch" readN
  let ident ← memberRead members "id" readID
  let updates ← memberRead members "updates" readN
  some ⟨ident, budget, epoch, updates⟩

def CheckpointFields (v : V) (c : CheckpointRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = checkpointKeys ∧
    canonical v = true ∧
    memberRead members "budget" readRationalRecord = some c.budget ∧
    memberRead members "epoch" readN = some c.epoch ∧
    memberRead members "id" readID = some c.id ∧
    memberRead members "updates" readN = some c.updates

theorem readCheckpointRecord_eq_some (v : V) (c : CheckpointRecord) :
    readCheckpointRecord v = some c ↔ CheckpointFields v c := by
  constructor
  · intro h
    unfold readCheckpointRecord at h
    obtain ⟨members, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h0, h1, h2, h3⟩
  · rintro ⟨members, hv, hk, hc, h0, h1, h2, h3⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    simp only [readCheckpointRecord, Option.bind_eq_bind, hm, Option.bind_some, h0, h1, h2, h3]

/-- Member-by-member characterization in terms of the original syntax. -/
theorem readCheckpointRecord_iff_members (v : V) (c : CheckpointRecord) :
    readCheckpointRecord v = some c ↔
      (∃ members, v = .object members ∧ members.map Prod.fst = checkpointKeys) ∧
      canonical v = true ∧
      (∃ b, field? v "budget" = some b ∧ RationalFields b c.budget ∧ c.budget.Valid) ∧
      (∃ s, field? v "epoch" = some (.string s) ∧ NatText s ∧ decimalValue s = c.epoch) ∧
      (field? v "id" = some (.string c.id) ∧ IDText c.id) ∧
      (∃ s, field? v "updates" = some (.string s) ∧ NatText s ∧ decimalValue s = c.updates) := by
  rw [readCheckpointRecord_eq_some]
  constructor
  · rintro ⟨members, hv, hk, hc, h0, h1, h2, h3⟩
    exact ⟨⟨members, hv, hk⟩, hc, (rationalMember_iff hv _ _).mp h0,
      (natMember_iff hv _ _).mp h1, (idMember_iff hv _ _).mp h2, (natMember_iff hv _ _).mp h3⟩
  · rintro ⟨⟨members, hv, hk⟩, hc, h0, h1, h2, h3⟩
    exact ⟨members, hv, hk, hc, (rationalMember_iff hv _ _).mpr h0,
      (natMember_iff hv _ _).mpr h1, (idMember_iff hv _ _).mpr h2, (natMember_iff hv _ _).mpr h3⟩

/-- The budget of a decoded checkpoint is the original pair of texts: the denominator text and
the signed numerator text, with the reduced-fraction condition. -/
theorem readCheckpointRecord_budget_syntax {v : V} {c : CheckpointRecord}
    (accepted : readCheckpointRecord v = some c) :
    ∃ b, field? v "budget" = some b ∧
      (∃ ds, field? b "den" = some (.string ds) ∧ NatText ds ∧
        decimalValue ds = c.budget.denominator) ∧
      (∃ ns, field? b "num" = some (.string ns) ∧ IntegerText ns c.budget.numerator) ∧
      c.budget.Valid := by
  obtain ⟨_, _, ⟨b, hb, hf, hvalid⟩, _⟩ := (readCheckpointRecord_iff_members v c).mp accepted
  obtain ⟨hd, hn⟩ :=
    readRationalRecord_preserves b c.budget ((readRationalRecord_eq_some _ _).mpr ⟨hf, hvalid⟩)
  exact ⟨b, hb, hd, hn, hvalid⟩

/-- The grammar of every decoded `Checkpoint`. -/
def CheckpointGrammar (c : CheckpointRecord) : Prop := IDText c.id ∧ c.budget.Valid

instance (c : CheckpointRecord) : Decidable (CheckpointGrammar c) := by
  unfold CheckpointGrammar
  infer_instance

theorem readCheckpointRecord_grammar {v : V} {c : CheckpointRecord}
    (accepted : readCheckpointRecord v = some c) : CheckpointGrammar c := by
  obtain ⟨_, _, ⟨_, _, _, hvalid⟩, _, ⟨_, hid⟩, _⟩ :=
    (readCheckpointRecord_iff_members v c).mp accepted
  exact ⟨hid, hvalid⟩

/-! ## Units, metrics and rules -/

def budgetUnitText : BudgetUnit → String
  | .epochs => "epochs"
  | .updates => "updates"
  | .seconds => "seconds"

/-- Closed tag set: any other string, and any non-string, is rejected. -/
def readBudgetUnit : V → Option BudgetUnit :=
  readEnum [.epochs, .updates, .seconds] budgetUnitText

theorem readBudgetUnit_eq_some (v : V) (u : BudgetUnit) :
    readBudgetUnit v = some u ↔ v = .string (budgetUnitText u) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases u <;> decide +kernel

def classificationMetricText : ClassificationMetric → String
  | .top1 => "top1"
  | .top5 => "top5"

/-- Closed tag set: any other string, and any non-string, is rejected. -/
def readClassificationMetric : V → Option ClassificationMetric :=
  readEnum [.top1, .top5] classificationMetricText

theorem readClassificationMetric_eq_some (v : V) (m : ClassificationMetric) :
    readClassificationMetric v = some m ↔ v = .string (classificationMetricText m) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases m <;> decide +kernel

/-- Canonical `Rule` syntax, one closed object per alternative. -/
def writeEndpointRule : EndpointRule → V
  | .finalEligible => .object [("kind", .string "finalEligible")]
  | .earliestBest metric =>
      .object [("kind", .string "earliestBest"),
        ("metric", .string (classificationMetricText metric))]

/-- Produces a candidate only; `readEndpointRule` compares its complete encoding. -/
def endpointRuleCandidate (v : V) : Option EndpointRule :=
  match field? v "kind" with
  | some (.string "finalEligible") => some .finalEligible
  | some (.string "earliestBest") =>
      ((field? v "metric").bind readClassificationMetric).map EndpointRule.earliestBest
  | _ => none

/-- The reader of a version-2 `Rule`. The selection metric of `earliestBest` is the format's
`metric` member. -/
def readEndpointRule (v : V) : Option EndpointRule :=
  exactEncoding writeEndpointRule v (endpointRuleCandidate v)

theorem endpointRuleCandidate_write (r : EndpointRule) :
    endpointRuleCandidate (writeEndpointRule r) = some r := by
  cases r with
  | finalEligible => decide +kernel
  | earliestBest metric => cases metric <;> decide +kernel

/-- Exact accepted domain: the canonical encodings of both alternatives, and nothing else. A
missing, extra, repeated or misordered member, an unknown kind or an unknown metric is
rejected. -/
theorem readEndpointRule_eq_some (v : V) (r : EndpointRule) :
    readEndpointRule v = some r ↔ v = writeEndpointRule r := by
  rw [readEndpointRule, exactEncoding_eq_some]
  constructor
  · rintro ⟨_, he⟩
    exact he.symm
  · rintro rfl
    exact ⟨endpointRuleCandidate_write r, rfl⟩

theorem canonical_writeEndpointRule (r : EndpointRule) :
    canonical (writeEndpointRule r) = true := by
  cases r with
  | finalEligible => decide +kernel
  | earliestBest metric => cases metric <;> decide +kernel

/-! ## Designs -/

/-- `Design` keys in canonical order. -/
def designKeys : List String :=
  ["checkpoints", "conditions", "eligible", "horizon", "rule", "unit"]

theorem designKeys_strict : KeysStrict designKeys := by decide +kernel

/-- The structural reader of a version-2 `Design`. The conditions are read by the existing
`readConditions`. Every relation between members is the separate check `DesignValid`. -/
def readDesignRecord (v : V) : Option DesignRecord := do
  let members ← closedObject designKeys v
  let checkpoints ← memberRead members "checkpoints" (readArray readCheckpointRecord)
  let conditions ← memberRead members "conditions" readConditions
  let eligible ← memberRead members "eligible" (readArray readN)
  let horizon ← memberRead members "horizon" readRationalRecord
  let rule ← memberRead members "rule" readEndpointRule
  let unit ← memberRead members "unit" readBudgetUnit
  some ⟨unit, horizon, checkpoints, eligible, rule, conditions⟩

def DesignFields (v : V) (d : DesignRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = designKeys ∧
    canonical v = true ∧
    memberRead members "checkpoints" (readArray readCheckpointRecord) = some d.checkpoints ∧
    memberRead members "conditions" readConditions = some d.conditions ∧
    memberRead members "eligible" (readArray readN) = some d.eligible ∧
    memberRead members "horizon" readRationalRecord = some d.horizon ∧
    memberRead members "rule" readEndpointRule = some d.rule ∧
    memberRead members "unit" readBudgetUnit = some d.unit

theorem readDesignRecord_eq_some (v : V) (d : DesignRecord) :
    readDesignRecord v = some d ↔ DesignFields v d := by
  constructor
  · intro h
    unfold readDesignRecord at h
    obtain ⟨members, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a4, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a5, h5, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨members, hv, hk, hc, h0, h1, h2, h3, h4, h5⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    simp only [readDesignRecord, Option.bind_eq_bind, hm, Option.bind_some,
      h0, h1, h2, h3, h4, h5]

/-- Member-by-member characterization in terms of the original syntax: checkpoints and eligible
indices position by position, the decoded Conditions, both components of the horizon, and the
canonical encodings of the rule and the unit. -/
theorem readDesignRecord_iff_members (v : V) (d : DesignRecord) :
    readDesignRecord v = some d ↔
      (∃ members, v = .object members ∧ members.map Prod.fst = designKeys) ∧
      canonical v = true ∧
      (∃ xs, field? v "checkpoints" = some (.array xs) ∧
        List.Forall₂ (fun x c => CheckpointFields x c) xs d.checkpoints) ∧
      (∃ cv, field? v "conditions" = some cv ∧ ConditionsFields cv d.conditions) ∧
      (∃ xs, field? v "eligible" = some (.array xs) ∧
        List.Forall₂ (fun (x : V) (n : Nat) => ∃ s, x = .string s ∧ NatText s ∧
          decimalValue s = n) xs d.eligible) ∧
      (∃ zv, field? v "horizon" = some zv ∧ RationalFields zv d.horizon ∧ d.horizon.Valid) ∧
      field? v "rule" = some (writeEndpointRule d.rule) ∧
      field? v "unit" = some (.string (budgetUnitText d.unit)) := by
  rw [readDesignRecord_eq_some]
  constructor
  · rintro ⟨members, hv, hk, hc, h0, h1, h2, h3, h4, h5⟩
    obtain ⟨xs, hx, hf⟩ := (arrayMember_iff hv _ _ _).mp h0
    obtain ⟨cv, hcv, hcr⟩ := (readerMember_iff hv _ _ _).mp h1
    obtain ⟨rv, hrv, hrr⟩ := (readerMember_iff hv _ _ _).mp h4
    obtain ⟨uv, huv, hur⟩ := (readerMember_iff hv _ _ _).mp h5
    exact ⟨⟨members, hv, hk⟩, hc,
      ⟨xs, hx, hf.imp (fun x c h => (readCheckpointRecord_eq_some x c).mp h)⟩,
      ⟨cv, hcv, (readConditions_eq_some _ _).mp hcr⟩,
      (naturalsMember_iff hv _ _).mp h2, (rationalMember_iff hv _ _).mp h3,
      hrv.trans (congrArg some ((readEndpointRule_eq_some _ _).mp hrr)),
      huv.trans (congrArg some ((readBudgetUnit_eq_some _ _).mp hur))⟩
  · rintro ⟨⟨members, hv, hk⟩, hc, ⟨xs, hx, hf⟩, ⟨cv, hcv, hcr⟩, h2, h3, h4, h5⟩
    exact ⟨members, hv, hk, hc,
      (arrayMember_iff hv _ _ _).mpr
        ⟨xs, hx, hf.imp (fun x c h => (readCheckpointRecord_eq_some x c).mpr h)⟩,
      memberRead_of_field hv hcv ((readConditions_eq_some _ _).mpr hcr),
      (naturalsMember_iff hv _ _).mpr h2, (rationalMember_iff hv _ _).mpr h3,
      memberRead_of_field hv h4 ((readEndpointRule_eq_some _ _).mpr rfl),
      memberRead_of_field hv h5 ((readBudgetUnit_eq_some _ _).mpr rfl)⟩

/-- Order and multiplicity of the checkpoints: position `i` of the original array decodes to
position `i` of `checkpoints`. -/
theorem readDesignRecord_checkpoint_positions {v : V} {d : DesignRecord}
    (accepted : readDesignRecord v = some d) :
    ∃ xs, field? v "checkpoints" = some (.array xs) ∧ xs.length = d.checkpoints.length ∧
      ∀ i (hx : i < xs.length) (hy : i < d.checkpoints.length),
        readCheckpointRecord (xs.get ⟨i, hx⟩) = some (d.checkpoints.get ⟨i, hy⟩) := by
  obtain ⟨members, hv, _, _, h0, _⟩ := (readDesignRecord_eq_some v d).mp accepted
  obtain ⟨xs, hx, hf⟩ := (arrayMember_iff hv _ _ _).mp h0
  exact ⟨xs, hx, readArray_positions _ xs _ ((readArray_eq_some _ _ _).mpr ⟨xs, rfl, hf⟩)⟩

/-- Order and multiplicity of the eligible indices: position `i` of the original array decodes
to position `i` of `eligible`. Repetitions and decreases are retained for `DesignValid` to
reject. -/
theorem readDesignRecord_eligible_positions {v : V} {d : DesignRecord}
    (accepted : readDesignRecord v = some d) :
    ∃ xs, field? v "eligible" = some (.array xs) ∧ xs.length = d.eligible.length ∧
      ∀ i (hx : i < xs.length) (hy : i < d.eligible.length),
        readN (xs.get ⟨i, hx⟩) = some (d.eligible.get ⟨i, hy⟩) := by
  obtain ⟨members, hv, _, _, _, _, h2, _⟩ := (readDesignRecord_eq_some v d).mp accepted
  obtain ⟨xs, hx, hf⟩ := (arrayMember_iff hv _ _ _).mp h2
  exact ⟨xs, hx, readArray_positions _ xs _ ((readArray_eq_some _ _ _).mpr ⟨xs, rfl, hf⟩)⟩

/-- The horizon of a decoded design is the original pair of texts with the reduced-fraction
condition. -/
theorem readDesignRecord_horizon_syntax {v : V} {d : DesignRecord}
    (accepted : readDesignRecord v = some d) :
    ∃ h, field? v "horizon" = some h ∧
      (∃ ds, field? h "den" = some (.string ds) ∧ NatText ds ∧
        decimalValue ds = d.horizon.denominator) ∧
      (∃ ns, field? h "num" = some (.string ns) ∧ IntegerText ns d.horizon.numerator) ∧
      d.horizon.Valid := by
  obtain ⟨_, _, _, _, _, ⟨h, hh, hf, hvalid⟩, _⟩ := (readDesignRecord_iff_members v d).mp accepted
  obtain ⟨hd, hn⟩ :=
    readRationalRecord_preserves h d.horizon ((readRationalRecord_eq_some _ _).mpr ⟨hf, hvalid⟩)
  exact ⟨h, hh, hd, hn, hvalid⟩

/-! ## Consistency of declarations (format section 4)

Each relation is a separate decidable predicate, so that a decoded record that fails one of them
is retained and identifiable. -/

/-- Generator names strictly increase in Unicode scalar order: sorted, with no repeated name. -/
def GeneratorNamesStrict (gs : List GeneratorSeedRecord) : Prop :=
  gs.Pairwise (fun a b => scalarLess a.name.toList b.name.toList = true)

instance (gs : List GeneratorSeedRecord) : Decidable (GeneratorNamesStrict gs) := by
  unfold GeneratorNamesStrict
  infer_instance

theorem generatorNamesStrict_nodup {gs : List GeneratorSeedRecord}
    (h : GeneratorNamesStrict gs) : (gs.map GeneratorSeedRecord.name).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine h.imp ?_
  intro a b hab he
  rw [he, scalarLess_irrefl] at hab
  cases hab

/-- Consistency of one `Seed`. An empty generator list is consistent. -/
def SeedValid (s : SeedRecord) : Prop := GeneratorNamesStrict s.generators

instance (s : SeedRecord) : Decidable (SeedValid s) := by
  unfold SeedValid
  infer_instance

/-- Seed identifiers are unique. Their declared order is kept and is not required to be
sorted. -/
def SeedIdsUnique (seeds : List SeedRecord) : Prop := (seeds.map SeedRecord.id).Nodup

instance (seeds : List SeedRecord) : Decidable (SeedIdsUnique seeds) := by
  unfold SeedIdsUnique
  infer_instance

/-- Consistency of an Experiment's `seeds` array. An empty array is consistent; it cannot yield a
nonempty selection. -/
def SeedsValid (seeds : List SeedRecord) : Prop := SeedIdsUnique seeds ∧ ∀ s ∈ seeds, SeedValid s

instance (seeds : List SeedRecord) : Decidable (SeedsValid seeds) := by
  unfold SeedsValid
  infer_instance

/-- The structural read of a `seeds` array followed by its consistency check. Nothing is
repaired. -/
def readValidSeedRecords (v : V) : Option (List SeedRecord) :=
  keep SeedsValid (readSeedRecords v)

theorem readValidSeedRecords_eq_some (v : V) (seeds : List SeedRecord) :
    readValidSeedRecords v = some seeds ↔ readSeedRecords v = some seeds ∧ SeedsValid seeds :=
  keep_eq_some SeedsValid (readSeedRecords v) seeds

/-- Checkpoint identifiers are unique. Their declared order is kept and is not required to be
sorted. -/
def CheckpointIdsUnique (d : DesignRecord) : Prop := (d.checkpoints.map CheckpointRecord.id).Nodup

instance (d : DesignRecord) : Decidable (CheckpointIdsUnique d) := by
  unfold CheckpointIdsUnique
  infer_instance

def HorizonNonneg (d : DesignRecord) : Prop := 0 ≤ d.horizon.value

instance (d : DesignRecord) : Decidable (HorizonNonneg d) := by
  unfold HorizonNonneg
  infer_instance

def BudgetsNonneg (d : DesignRecord) : Prop := ∀ c ∈ d.checkpoints, 0 ≤ c.budget.value

instance (d : DesignRecord) : Decidable (BudgetsNonneg d) := by
  unfold BudgetsNonneg
  infer_instance

/-- Budgets are nondecreasing in array order. Equal budgets are allowed; their array order is
kept as the chronological order of the plan. -/
def BudgetsNondecreasing (d : DesignRecord) : Prop :=
  d.checkpoints.Pairwise (fun a b => a.budget.value ≤ b.budget.value)

instance (d : DesignRecord) : Decidable (BudgetsNondecreasing d) := by
  unfold BudgetsNondecreasing
  infer_instance

def BudgetsWithinHorizon (d : DesignRecord) : Prop :=
  ∀ c ∈ d.checkpoints, c.budget.value ≤ d.horizon.value

instance (d : DesignRecord) : Decidable (BudgetsWithinHorizon d) := by
  unfold BudgetsWithinHorizon
  infer_instance

/-- Eligible indices form a set array: distinct members in increasing numeric order. -/
def EligibleIncreasing (d : DesignRecord) : Prop := d.eligible.Pairwise (· < ·)

instance (d : DesignRecord) : Decidable (EligibleIncreasing d) := by
  unfold EligibleIncreasing
  infer_instance

def EligibleInBounds (d : DesignRecord) : Prop := ∀ i ∈ d.eligible, i < d.checkpoints.length

instance (d : DesignRecord) : Decidable (EligibleInBounds d) := by
  unfold EligibleInBounds
  infer_instance

/-- Consistency of a `Design` (format section 4). The conjuncts are, in order: unique checkpoint
identifiers, nonnegative horizon, nonnegative budgets, nondecreasing budgets, budgets bounded by
the horizon, strictly increasing eligible indices, eligible indices in bounds, and
`ConditionsValid`. -/
def DesignValid (d : DesignRecord) : Prop :=
  CheckpointIdsUnique d ∧ HorizonNonneg d ∧ BudgetsNonneg d ∧ BudgetsNondecreasing d ∧
    BudgetsWithinHorizon d ∧ EligibleIncreasing d ∧ EligibleInBounds d ∧
    ConditionsValid d.conditions

instance (d : DesignRecord) : Decidable (DesignValid d) := by
  unfold DesignValid
  infer_instance

/-- The structural read followed by the consistency check. Nothing is repaired. -/
def readValidDesignRecord (v : V) : Option DesignRecord := keep DesignValid (readDesignRecord v)

theorem readValidDesignRecord_eq_some (v : V) (d : DesignRecord) :
    readValidDesignRecord v = some d ↔ readDesignRecord v = some d ∧ DesignValid d :=
  keep_eq_some DesignValid (readDesignRecord v) d

/-- Two strictly increasing lists of natural numbers with the same members are equal. -/
theorem strictNatList_ext : ∀ (xs ys : List ℕ), xs.Pairwise (· < ·) → ys.Pairwise (· < ·) →
    (∀ n, n ∈ xs ↔ n ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hm => by
      have h := (hm y).mpr List.mem_cons_self
      simp at h
  | x :: _, [], _, _, hm => by
      have h := (hm x).mp List.mem_cons_self
      simp at h
  | x :: xs, y :: ys, hx, hy, hm => by
      have hx' := List.pairwise_cons.mp hx
      have hy' := List.pairwise_cons.mp hy
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hm x).mp List.mem_cons_self) with h1 | h1
        · exact h1
        · rcases List.mem_cons.mp ((hm y).mpr List.mem_cons_self) with h2 | h2
          · exact h2.symm
          · have l1 : y < x := hy'.1 x h1
            have l2 : x < y := hx'.1 y h2
            omega
      subst y
      have htail : xs = ys := by
        apply strictNatList_ext xs ys hx'.2 hy'.2
        intro n
        constructor
        · intro hn
          have hlt : x < n := hx'.1 n hn
          rcases List.mem_cons.mp ((hm n).mp (List.mem_cons_of_mem x hn)) with h1 | h1
          · exfalso
            omega
          · exact h1
        · intro hn
          have hlt : x < n := hy'.1 n hn
          rcases List.mem_cons.mp ((hm n).mpr (List.mem_cons_of_mem x hn)) with h1 | h1
          · exfalso
            omega
          · exact h1
      rw [htail]

end AdamW.EmpiricalV2.Decode

namespace AdamW.EmpiricalV2

open Decode EmpiricalWire ExperimentComparisons ExperimentDesign

/-! ## Projection to the finite checkpoint plan and design -/

/-- The declared record at a checkpoint index, with its identifier, epoch and update count. -/
def DesignRecord.checkpointAt (d : DesignRecord) (i : Fin d.checkpoints.length) :
    CheckpointRecord :=
  d.checkpoints.get i

/-- The declared exact budget at a checkpoint index. -/
def DesignRecord.budgetAt (d : DesignRecord) (i : Fin d.checkpoints.length) : ℚ :=
  (d.checkpointAt i).budget.value

/-- The declared eligible indices as a finite set of checkpoint indices. -/
def DesignRecord.eligibleSet (d : DesignRecord) : Finset (Fin d.checkpoints.length) :=
  Finset.univ.filter (fun i => i.val ∈ d.eligible)

theorem DesignRecord.mem_eligibleSet (d : DesignRecord) (i : Fin d.checkpoints.length) :
    i ∈ d.eligibleSet ↔ i.val ∈ d.eligible := by
  simp [DesignRecord.eligibleSet]

theorem DesignRecord.budgetAt_nonneg (d : DesignRecord) (h : BudgetsNonneg d)
    (i : Fin d.checkpoints.length) : 0 ≤ d.budgetAt i :=
  h (d.checkpoints.get i) (List.get_mem d.checkpoints i)

theorem DesignRecord.budgetAt_monotone (d : DesignRecord) (h : BudgetsNondecreasing d) :
    Monotone d.budgetAt := by
  intro i j hij
  by_cases heq : i = j
  · subst heq
    exact le_refl _
  · have hle : i.val ≤ j.val := Fin.le_def.mp hij
    have hne : i.val ≠ j.val := fun he => heq (Fin.ext he)
    have hlt : i.val < j.val := by omega
    exact (List.pairwise_iff_getElem.mp h) i.val j.val i.isLt j.isLt hlt

theorem DesignRecord.budgetAt_le_horizon (d : DesignRecord) (h : BudgetsWithinHorizon d)
    (i : Fin d.checkpoints.length) : d.budgetAt i ≤ d.horizon.value :=
  h (d.checkpoints.get i) (List.get_mem d.checkpoints i)

/-- The finite checkpoint plan of a consistent design: the declared budgets in array order and
the declared eligible indices. The unit is a type index; no conversion between units occurs. -/
def DesignRecord.toPlan (d : DesignRecord) (h : DesignValid d) :
    CheckpointPlan d.unit d.checkpoints.length where
  budget := d.budgetAt
  budget_nonneg := d.budgetAt_nonneg h.2.2.1
  budget_monotone := d.budgetAt_monotone h.2.2.2.1
  eligible := d.eligibleSet

/-- The existing finite design of a consistent declaration. -/
def DesignRecord.toDesign (d : DesignRecord) (h : DesignValid d) :
    ExperimentDesign.Design d.unit d.checkpoints.length where
  plan := d.toPlan h
  horizon := d.horizon.value
  horizon_nonneg := h.2.1
  checkpoint_le_horizon := d.budgetAt_le_horizon h.2.2.2.2.1
  rule := d.rule
  conditions := d.conditions

/-- The projection exists exactly for consistent declarations. -/
def DesignRecord.toDesign? (d : DesignRecord) :
    Option (ExperimentDesign.Design d.unit d.checkpoints.length) :=
  if h : DesignValid d then some (d.toDesign h) else none

theorem DesignRecord.toDesign?_isSome_iff (d : DesignRecord) :
    d.toDesign?.isSome = true ↔ DesignValid d := by
  by_cases h : DesignValid d
  · simp [DesignRecord.toDesign?, h]
  · simp [DesignRecord.toDesign?, h]

theorem DesignRecord.toDesign_budget (d : DesignRecord) (h : DesignValid d)
    (i : Fin d.checkpoints.length) :
    (d.toDesign h).plan.budget i = (d.checkpointAt i).budget.value := rfl

theorem DesignRecord.toDesign_horizon (d : DesignRecord) (h : DesignValid d) :
    (d.toDesign h).horizon = d.horizon.value := rfl

theorem DesignRecord.toDesign_rule (d : DesignRecord) (h : DesignValid d) :
    (d.toDesign h).rule = d.rule := rfl

theorem DesignRecord.toDesign_conditions (d : DesignRecord) (h : DesignValid d) :
    (d.toDesign h).conditions = d.conditions := rfl

theorem DesignRecord.toDesign_eligible_iff (d : DesignRecord) (h : DesignValid d)
    (i : Fin d.checkpoints.length) :
    i ∈ (d.toDesign h).plan.eligible ↔ i.val ∈ d.eligible :=
  d.mem_eligibleSet i

/-- Every design accepted by the composed reader has a projection. -/
theorem DesignRecord.toDesign?_of_readValid {v : V} {d : DesignRecord}
    (accepted : readValidDesignRecord v = some d) : d.toDesign?.isSome = true :=
  (DesignRecord.toDesign?_isSome_iff d).mpr ((readValidDesignRecord_eq_some v d).mp accepted).2

/-- The declared record at a projected checkpoint index is the decoding of the original
checkpoint object at the same array position. With `readCheckpointRecord_iff_members` and
`readCheckpointRecord_budget_syntax`, this gives the original identifier, budget texts, epoch
and update count of the checkpoint whose budget is `(d.toDesign h).plan.budget i`. -/
theorem DesignRecord.checkpointAt_syntax {v : V} {d : DesignRecord}
    (accepted : readDesignRecord v = some d) (i : Fin d.checkpoints.length) :
    ∃ xs, field? v "checkpoints" = some (.array xs) ∧ ∃ hx : i.val < xs.length,
      readCheckpointRecord (xs.get ⟨i.val, hx⟩) = some (d.checkpointAt i) := by
  obtain ⟨xs, hxs, hlen, hpos⟩ := readDesignRecord_checkpoint_positions accepted
  have hx : i.val < xs.length := by
    rw [hlen]
    exact i.isLt
  exact ⟨xs, hxs, hx, hpos i.val hx i.isLt⟩

/-- Every declared eligible index is an index of the projected eligible set. -/
theorem DesignRecord.eligible_complete (d : DesignRecord) (h : DesignValid d) :
    ∀ n ∈ d.eligible, ∃ i ∈ (d.toDesign h).plan.eligible, i.val = n := by
  intro n hn
  exact ⟨⟨n, h.2.2.2.2.2.2.1 n hn⟩, (d.mem_eligibleSet _).mpr hn, rfl⟩

/-- No information about the eligible list is lost: the declared list is the unique strictly
increasing list whose members are the values of the projected eligible set. -/
theorem DesignRecord.eligible_recovered (d : DesignRecord) (h : DesignValid d) (xs : List ℕ)
    (hx : xs.Pairwise (· < ·))
    (hm : ∀ n, n ∈ xs ↔ ∃ i ∈ (d.toDesign h).plan.eligible, i.val = n) : xs = d.eligible := by
  apply strictNatList_ext xs d.eligible hx h.2.2.2.2.2.1
  intro n
  rw [hm n]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (d.toDesign_eligible_iff h i).mp hi
  · intro hn
    exact d.eligible_complete h n hn

theorem DesignRecord.toDesign_eligible_empty_iff (d : DesignRecord) (h : DesignValid d) :
    (d.toDesign h).plan.eligible = ∅ ↔ d.eligible = [] := by
  constructor
  · intro he
    cases hl : d.eligible with
    | nil => rfl
    | cons n rest =>
        exfalso
        have hn : n ∈ d.eligible := by
          rw [hl]
          exact List.mem_cons_self
        obtain ⟨i, hi, _⟩ := d.eligible_complete h n hn
        rw [he] at hi
        exact Finset.notMem_empty i hi
  · intro hl
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have hv := (d.toDesign_eligible_iff h i).mp hi
    rw [hl] at hv
    simp at hv

/-- An empty eligible array remains explicit: under the projected design, neither rule selects a
checkpoint, for every curve. -/
theorem DesignRecord.selection_none_iff {n classes : ℕ} {s : EvaluationSet n classes}
    (d : DesignRecord) (h : DesignValid d) (curve : Curve s (d.toDesign h).plan) :
    selectIndex d.rule curve = none ↔ d.eligible = [] :=
  (ExperimentDesign.selectIndex_none_iff d.rule curve).trans (d.toDesign_eligible_empty_iff h)

/-- An endpoint under the projected design and the declared rule addresses a declared eligible
checkpoint. Its budget is that checkpoint's declared budget, bounded by the declared horizon; its
identifier, epoch and update count are those of `d.checkpointAt r.checkpoint`. -/
theorem DesignRecord.endpoint_declared {n classes : ℕ} {s : EvaluationSet n classes}
    (d : DesignRecord) (h : DesignValid d) (metric : ClassificationMetric)
    (curve : Curve s (d.toDesign h).plan) {r : EndpointReport d.checkpoints.length}
    (hr : endpoint d.rule metric curve = some r) :
    r.checkpoint.val ∈ d.eligible ∧ r.budget = (d.checkpointAt r.checkpoint).budget.value ∧
      r.budget ≤ d.horizon.value := by
  obtain ⟨hs, hb, _, _⟩ := (ExperimentDesign.endpoint_eq_some_iff d.rule metric curve r).mp hr
  have he := ExperimentDesign.selectIndex_eligible d.rule curve hs
  refine ⟨(d.toDesign_eligible_iff h r.checkpoint).mp he, hb, ?_⟩
  rw [hb]
  exact d.budgetAt_le_horizon h.2.2.2.2.1 r.checkpoint

end AdamW.EmpiricalV2
