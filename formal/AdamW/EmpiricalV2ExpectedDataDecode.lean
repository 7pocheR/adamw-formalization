import AdamW.EmpiricalV2ObservedDecode
import AdamW.EmpiricalV2Projection

/-!
# Structural readers of the version-2 `Evaluation` and `Training` records

Typed records and closed-object readers for two records of the independent Expected document
(section 4 of `spec/empirical/v2/format.md`):

    Evaluation = {id:ID, dataset:Ref, preprocessing:Ref, split:"val", size:P, classes:P,
                  targets:N[]}
    Training   = {dataset:Ref, preprocessing:Ref, size:P, batchSize:P}

`EmpiricalV2.EvaluationRecord` declares an evaluation set. It is unrelated to the result record
`AdamW.EvaluationRecord` of `Evidence`, and it is written with its `EmpiricalV2` qualifier
wherever both names are visible.

## Successful domain

`readEvaluationRecord v = some ev` exactly when `v` is a canonical object (`closedObject`) whose
keys are `evaluationKeys` in canonical order and whose members are accepted by existing wire
readers: `readP` for `classes` and `size`, `readRefExact` (the `Ref` reader `readRef` followed by
exact re-encoding) for `dataset` and `preprocessing`, `readID` for `id`, `readLiteral "val"` for
`split`, and `readArray readN` for `targets` (`readEvaluationRecord_eq_some`).
`readEvaluationRecord_iff_members` states the same domain member by member, in terms of the
original syntax. `readTrainingRecord` is analogous, with `trainingKeys`.

Every decoded record satisfies `EvaluationGrammar` or `TrainingGrammar`: identifier and
reference grammar, the literal split, and positive counts. Conversely, the canonical encoding of
every grammatical record is accepted and decodes to that record (`readEvaluationRecord_write_iff`,
`readTrainingRecord_write_iff`). Neither reader is vacuous.

## Checks

The readers check that keys are closed and canonically ordered. A missing, extra, repeated or
misordered member is rejected (`readEvaluationRecord_rejects_keys`,
`readTrainingRecord_rejects_keys`). They also check recursive canonical form, the `ID`, `N`, `P`
and `H` grammars (in particular `0 < size`, `0 < classes` and `0 < batchSize`), the literal split
(`readEvaluationRecord_rejects_split`) and the shape of each `Ref`. Every target position is
decoded in place. Nothing is removed, merged, sorted or deduplicated
(`readEvaluationRecord_target_positions`).

`EvaluationValid` is a separate check: the consistency relation of format section 4. It requires
at least five classes, exactly `size` targets, and every target in `[1, classes]`. It needs a
decoded record, and format section 7.2 points its errors at the targets array or at its elements
rather than at the syntax of a member. Repeated labels are valid. `readValidEvaluationRecord`
composes the reader with this check.

Not performed here:
* reference resolution, byte length and SHA-256 (stage 3);
* order and uniqueness of the containing `evaluations` collection;
* resolution of `Experiment.evaluation`;
* consistency of an Experiment's training with its conditions.
Supplied declarations are not observations of an execution. Integrity of a reference is not
authenticity of the referenced bytes.

## Downstream values

`EvaluationSupplies` and `TrainingSupplies` state that an `Expected` subrecord carries exactly
the decoded values. `expectedOfRecords` constructs such a subrecord from the decoded records and
the members supplied by the rest of the document. For a decoded record, the members of `Expected`
consumed later are the original syntax (`suppliedEvaluation_original`,
`suppliedTraining_original`). `evaluationValid_iff_labels` shows that `EvaluationValid` is
exactly the class bound, the length condition, and success of the label reading that
`readEvaluation` performs. `labels_supplied`, `evaluationChecks_iff_supplied`,
`expectedGeometry_iff_conditions`, `geometry_supplied` and `evaluationId_supplied` carry these
facts to the consuming definitions.
-/

namespace AdamW.EmpiricalV2

/-- Every member of a version-2 `Evaluation`. `targets` keeps array order and multiplicity:
position `i` holds the declared one-based class of native example `i + 1`. `split` keeps the
literal text. -/
structure EvaluationRecord where
  id : String
  dataset : Ref
  preprocessing : Ref
  split : String
  size : Nat
  classes : Nat
  targets : List Nat
  deriving DecidableEq, Repr

/-- Every member of a version-2 `Training`. -/
structure TrainingRecord where
  dataset : Ref
  preprocessing : Ref
  size : Nat
  batchSize : Nat
  deriving DecidableEq, Repr

/-- Consistency of an Evaluation declaration (format section 4): at least five classes, exactly
one target per example, and every target a one-based class number. The order of the targets is
not constrained, and repeated labels are allowed. Positivity of `size` and `classes` belongs to
the `P` grammar and is checked by the reader. -/
def EvaluationValid (ev : EmpiricalV2.EvaluationRecord) : Prop :=
  5 ≤ ev.classes ∧ ev.targets.length = ev.size ∧ ∀ t ∈ ev.targets, 1 ≤ t ∧ t ≤ ev.classes

instance (ev : EmpiricalV2.EvaluationRecord) : Decidable (EvaluationValid ev) := by
  unfold EvaluationValid
  infer_instance

end AdamW.EmpiricalV2

namespace AdamW.EmpiricalV2.Decode

open EmpiricalWire

/-! ## Members of a closed object -/

/-- A member is read by applying its reader to the original member value. -/
theorem memberRead_of_field {α : Type} {v : V} {members : List (String × V)}
    (hv : v = .object members) {key : String} {child : V} (hc : field? v key = some child)
    {reader : V → Option α} {a : α} (hr : reader child = some a) :
    memberRead members key reader = some a := by
  subst hv
  exact (memberRead_eq_some _ _ _ _).mpr ⟨child, hc, hr⟩

/-- A positive count member: its exact decimal text and its value. -/
theorem positiveMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (n : Nat) :
    memberRead members key readP = some n ↔
      (∃ s, field? v key = some (.string s) ∧ NatText s ∧ decimalValue s = n) ∧ 0 < n := by
  constructor
  · intro h
    obtain ⟨child, hc, hr⟩ := fieldsRead hv h
    obtain ⟨hn, hpos⟩ := (readP_eq_some _ _).mp hr
    obtain ⟨s, hs, ht, hd⟩ := (readN_eq_some _ _).mp hn
    exact ⟨⟨s, hc.trans (congrArg some hs), ht, hd⟩, hpos⟩
  · rintro ⟨⟨s, hc, ht, hd⟩, hpos⟩
    exact memberRead_of_field hv hc
      ((readP_eq_some _ _).mpr ⟨(readN_eq_some _ _).mpr ⟨s, rfl, ht, hd⟩, hpos⟩)

/-- A reference member: the canonical encoding of the decoded reference, which has `ID` and `H`
grammar. -/
theorem refMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (r : Ref) :
    memberRead members key readRefExact = some r ↔
      field? v key = some (writeRef r) ∧ RefGrammar r := by
  constructor
  · intro h
    obtain ⟨child, hc, hr⟩ := fieldsRead hv h
    obtain ⟨hw, hg⟩ := (readRefExact_eq_some _ _).mp hr
    exact ⟨hc.trans (congrArg some hw), hg⟩
  · rintro ⟨hc, hg⟩
    exact memberRead_of_field hv hc ((readRefExact_eq_some _ _).mpr ⟨rfl, hg⟩)

/-- An identifier member. -/
theorem idMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key s : String) :
    memberRead members key readID = some s ↔ field? v key = some (.string s) ∧ IDText s := by
  constructor
  · intro h
    obtain ⟨child, hc, hr⟩ := fieldsRead hv h
    obtain ⟨hw, hg⟩ := (readID_eq_some _ _).mp hr
    exact ⟨hc.trans (congrArg some hw), hg⟩
  · rintro ⟨hc, hg⟩
    exact memberRead_of_field hv hc ((readID_eq_some _ _).mpr ⟨rfl, hg⟩)

/-- A literal member. -/
theorem literalMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key text s : String) :
    memberRead members key (readLiteral text) = some s ↔
      field? v key = some (.string text) ∧ s = text := by
  constructor
  · intro h
    obtain ⟨child, hc, hr⟩ := fieldsRead hv h
    obtain ⟨hw, hs⟩ := (readLiteral_eq_some _ _ _).mp hr
    exact ⟨hc.trans (congrArg some hw), hs⟩
  · rintro ⟨hc, hs⟩
    exact memberRead_of_field hv hc ((readLiteral_eq_some _ _ _).mpr ⟨rfl, hs⟩)

/-- A member that is an array of natural numbers: every position is kept, in order. -/
theorem naturalsMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (ns : List Nat) :
    memberRead members key (readArray readN) = some ns ↔
      ∃ xs, field? v key = some (.array xs) ∧
        List.Forall₂ (fun (x : V) (n : Nat) => ∃ s, x = .string s ∧ NatText s ∧
          decimalValue s = n) xs ns := by
  constructor
  · intro h
    obtain ⟨child, hc, hr⟩ := fieldsRead hv h
    obtain ⟨xs, hx, hf⟩ := (readArray_eq_some _ _ _).mp hr
    exact ⟨xs, hc.trans (congrArg some hx), hf.imp (fun x n hn => (readN_eq_some x n).mp hn)⟩
  · rintro ⟨xs, hc, hf⟩
    exact memberRead_of_field hv hc ((readArray_eq_some _ _ _).mpr
      ⟨xs, rfl, hf.imp (fun x n hn => (readN_eq_some x n).mpr hn)⟩)

/-! ## Evaluation -/

/-- `Evaluation` keys in canonical order. -/
def evaluationKeys : List String :=
  ["classes", "dataset", "id", "preprocessing", "size", "split", "targets"]

theorem evaluationKeys_strict : KeysStrict evaluationKeys := by decide +kernel

/-- The structural reader of a version-2 `Evaluation`. The consistency of `targets`, `size` and
`classes` is the separate check `EvaluationValid`. References are neither resolved nor
hashed. -/
def readEvaluationRecord (v : V) : Option EmpiricalV2.EvaluationRecord := do
  let members ← closedObject evaluationKeys v
  let classes ← memberRead members "classes" readP
  let dataset ← memberRead members "dataset" readRefExact
  let ident ← memberRead members "id" readID
  let preprocessing ← memberRead members "preprocessing" readRefExact
  let size ← memberRead members "size" readP
  let splitTag ← memberRead members "split" (readLiteral "val")
  let targets ← memberRead members "targets" (readArray readN)
  some ⟨ident, dataset, preprocessing, splitTag, size, classes, targets⟩

/-- Every `Evaluation` member, in canonical key order, read by its member reader. -/
def EvaluationFields (v : V) (ev : EmpiricalV2.EvaluationRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = evaluationKeys ∧
    canonical v = true ∧
    memberRead members "classes" readP = some ev.classes ∧
    memberRead members "dataset" readRefExact = some ev.dataset ∧
    memberRead members "id" readID = some ev.id ∧
    memberRead members "preprocessing" readRefExact = some ev.preprocessing ∧
    memberRead members "size" readP = some ev.size ∧
    memberRead members "split" (readLiteral "val") = some ev.split ∧
    memberRead members "targets" (readArray readN) = some ev.targets

/-- Exact characterization of a successful read of the `Evaluation` reader. -/
theorem readEvaluationRecord_eq_some (v : V) (ev : EmpiricalV2.EvaluationRecord) :
    readEvaluationRecord v = some ev ↔ EvaluationFields v ev := by
  constructor
  · intro accepted
    unfold readEvaluationRecord at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨classes, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨dataset, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨ident, h3, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨preprocessing, h4, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨size, h5, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨splitTag, h6, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨targets, h7, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst ev
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨members, hv, hk, hc, h1, h2, h3, h4, h5, h6, h7⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readEvaluationRecord
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨ev.classes, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨ev.dataset, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨ev.id, h3, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨ev.preprocessing, h4, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨ev.size, h5, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨ev.split, h6, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨ev.targets, h7, ?_⟩
    rfl

/-- Member-by-member characterization of a successful `Evaluation` read in terms of the original
syntax: the closed canonical key list, the decimal text and positivity of both counts, the exact
canonical encoding of both references, the identifier, the literal split, and every target text
in its original position. -/
theorem readEvaluationRecord_iff_members (v : V) (ev : EmpiricalV2.EvaluationRecord) :
    readEvaluationRecord v = some ev ↔
      (∃ members, v = .object members ∧ members.map Prod.fst = evaluationKeys) ∧
      canonical v = true ∧
      ((∃ s, field? v "classes" = some (.string s) ∧ NatText s ∧ decimalValue s = ev.classes) ∧
        0 < ev.classes) ∧
      (field? v "dataset" = some (writeRef ev.dataset) ∧ RefGrammar ev.dataset) ∧
      (field? v "id" = some (.string ev.id) ∧ IDText ev.id) ∧
      (field? v "preprocessing" = some (writeRef ev.preprocessing) ∧
        RefGrammar ev.preprocessing) ∧
      ((∃ s, field? v "size" = some (.string s) ∧ NatText s ∧ decimalValue s = ev.size) ∧
        0 < ev.size) ∧
      (field? v "split" = some (.string "val") ∧ ev.split = "val") ∧
      (∃ xs, field? v "targets" = some (.array xs) ∧
        List.Forall₂ (fun (x : V) (n : Nat) => ∃ s, x = .string s ∧ NatText s ∧
          decimalValue s = n) xs ev.targets) := by
  rw [readEvaluationRecord_eq_some]
  constructor
  · rintro ⟨members, hv, hk, hc, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨members, hv, hk⟩, hc, (positiveMember_iff hv _ _).mp h1,
      (refMember_iff hv _ _).mp h2, (idMember_iff hv _ _).mp h3,
      (refMember_iff hv _ _).mp h4, (positiveMember_iff hv _ _).mp h5,
      (literalMember_iff hv _ _ _).mp h6, (naturalsMember_iff hv _ _).mp h7⟩
  · rintro ⟨⟨members, hv, hk⟩, hc, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨members, hv, hk, hc, (positiveMember_iff hv _ _).mpr h1,
      (refMember_iff hv _ _).mpr h2, (idMember_iff hv _ _).mpr h3,
      (refMember_iff hv _ _).mpr h4, (positiveMember_iff hv _ _).mpr h5,
      (literalMember_iff hv _ _ _).mpr h6, (naturalsMember_iff hv _ _).mpr h7⟩

/-- The grammar of every decoded `Evaluation`. -/
def EvaluationGrammar (ev : EmpiricalV2.EvaluationRecord) : Prop :=
  IDText ev.id ∧ RefGrammar ev.dataset ∧ RefGrammar ev.preprocessing ∧ ev.split = "val" ∧
    0 < ev.size ∧ 0 < ev.classes

instance (ev : EmpiricalV2.EvaluationRecord) : Decidable (EvaluationGrammar ev) := by
  unfold EvaluationGrammar
  infer_instance

theorem readEvaluationRecord_grammar {v : V} {ev : EmpiricalV2.EvaluationRecord}
    (accepted : readEvaluationRecord v = some ev) : EvaluationGrammar ev := by
  obtain ⟨_, _, ⟨_, hcl⟩, ⟨_, hds⟩, ⟨_, hid⟩, ⟨_, hpp⟩, ⟨_, hsz⟩, ⟨_, hsp⟩, _⟩ :=
    (readEvaluationRecord_iff_members v ev).mp accepted
  exact ⟨hid, hds, hpp, hsp, hsz, hcl⟩

/-- Positivity of `size` and `classes` (the `P` grammar) for every decoded `Evaluation`. -/
theorem readEvaluationRecord_positive {v : V} {ev : EmpiricalV2.EvaluationRecord}
    (accepted : readEvaluationRecord v = some ev) : 0 < ev.size ∧ 0 < ev.classes :=
  ⟨(readEvaluationRecord_grammar accepted).2.2.2.2.1,
    (readEvaluationRecord_grammar accepted).2.2.2.2.2⟩

/-- Order and multiplicity of the targets: position `i` of the original array decodes to
position `i` of `targets`, and both have the same length. -/
theorem readEvaluationRecord_target_positions {v : V} {ev : EmpiricalV2.EvaluationRecord}
    (accepted : readEvaluationRecord v = some ev) :
    ∃ xs, field? v "targets" = some (.array xs) ∧ xs.length = ev.targets.length ∧
      ∀ i (hx : i < xs.length) (hy : i < ev.targets.length),
        readN (xs.get ⟨i, hx⟩) = some (ev.targets.get ⟨i, hy⟩) := by
  obtain ⟨members, hv, _, _, _, _, _, _, _, _, h7⟩ :=
    (readEvaluationRecord_eq_some v ev).mp accepted
  obtain ⟨child, hc, hr⟩ := fieldsRead hv h7
  obtain ⟨xs, hx, _⟩ := (readArray_eq_some _ _ _).mp hr
  subst hx
  exact ⟨xs, hc, readArray_positions readN xs ev.targets hr⟩

/-- Closed keys: any other key list rejects. This includes a missing, extra, repeated or
misordered member. -/
theorem readEvaluationRecord_rejects_keys {members : List (String × V)}
    (hk : members.map Prod.fst ≠ evaluationKeys) :
    readEvaluationRecord (.object members) = none := by
  cases h : readEvaluationRecord (.object members) with
  | none => rfl
  | some ev =>
      exfalso
      obtain ⟨ms, hv, hk', _⟩ := (readEvaluationRecord_eq_some _ ev).mp h
      cases hv
      exact hk hk'

/-- A `split` member other than the literal string `"val"` rejects. -/
theorem readEvaluationRecord_rejects_split {v child : V} (hc : field? v "split" = some child)
    (hs : child ≠ .string "val") : readEvaluationRecord v = none := by
  cases h : readEvaluationRecord v with
  | none => rfl
  | some ev =>
      exfalso
      obtain ⟨_, _, _, _, _, _, _, ⟨hsplit, _⟩, _⟩ :=
        (readEvaluationRecord_iff_members v ev).mp h
      exact hs (Option.some.inj (hc.symm.trans hsplit))

/-! ### Canonical `Evaluation` syntax -/

/-- Canonical `Evaluation` syntax. -/
def writeEvaluationRecord (ev : EmpiricalV2.EvaluationRecord) : V :=
  .object [("classes", writeN ev.classes), ("dataset", writeRef ev.dataset),
    ("id", .string ev.id), ("preprocessing", writeRef ev.preprocessing),
    ("size", writeN ev.size), ("split", .string ev.split),
    ("targets", .array (ev.targets.map writeN))]

theorem canonical_naturalsArray (ns : List Nat) :
    canonical (.array (ns.map writeN)) = true := by
  rw [canonical_array_iff]
  intro x hx
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
  exact canonical_writeN n

theorem canonical_writeEvaluationRecord (ev : EmpiricalV2.EvaluationRecord) :
    canonical (writeEvaluationRecord ev) = true := by
  rw [writeEvaluationRecord]
  refine canonical_object_of ?_ ?_
  · exact evaluationKeys_strict
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact canonical_writeN ev.classes
    · exact canonical_writeRef ev.dataset
    · simp [canonical]
    · exact canonical_writeRef ev.preprocessing
    · exact canonical_writeN ev.size
    · simp [canonical]
    · exact canonical_naturalsArray ev.targets

theorem field_writeEvaluationRecord (ev : EmpiricalV2.EvaluationRecord) :
    field? (writeEvaluationRecord ev) "classes" = some (writeN ev.classes) ∧
    field? (writeEvaluationRecord ev) "dataset" = some (writeRef ev.dataset) ∧
    field? (writeEvaluationRecord ev) "id" = some (.string ev.id) ∧
    field? (writeEvaluationRecord ev) "preprocessing" = some (writeRef ev.preprocessing) ∧
    field? (writeEvaluationRecord ev) "size" = some (writeN ev.size) ∧
    field? (writeEvaluationRecord ev) "split" = some (.string ev.split) ∧
    field? (writeEvaluationRecord ev) "targets" = some (.array (ev.targets.map writeN)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [writeEvaluationRecord, field?, members?, lookupMember]

/-- The canonical text of every natural number satisfies the `N` grammar with that value, at
every position. -/
theorem forall₂_writeN (ns : List Nat) :
    List.Forall₂ (fun (x : V) (n : Nat) => ∃ s, x = .string s ∧ NatText s ∧
      decimalValue s = n) (ns.map writeN) ns := by
  induction ns with
  | nil => exact List.Forall₂.nil
  | cons n ns ih =>
      exact List.Forall₂.cons
        ⟨String.ofList (natChars n), rfl, natText_natChars n, decimalValue_natChars n⟩ ih

/-- Non-vacuity: the canonical encoding of every grammatical record is accepted and decodes to
that record. -/
theorem readEvaluationRecord_write (ev : EmpiricalV2.EvaluationRecord)
    (h : EvaluationGrammar ev) : readEvaluationRecord (writeEvaluationRecord ev) = some ev := by
  obtain ⟨hid, hds, hpp, hsp, hsz, hcl⟩ := h
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := field_writeEvaluationRecord ev
  apply (readEvaluationRecord_iff_members _ _).mpr
  exact ⟨⟨_, rfl, rfl⟩, canonical_writeEvaluationRecord ev,
    ⟨⟨String.ofList (natChars ev.classes), f1, natText_natChars _, decimalValue_natChars _⟩,
      hcl⟩,
    ⟨f2, hds⟩, ⟨f3, hid⟩, ⟨f4, hpp⟩,
    ⟨⟨String.ofList (natChars ev.size), f5, natText_natChars _, decimalValue_natChars _⟩, hsz⟩,
    ⟨f6.trans (by rw [hsp]), hsp⟩, ⟨_, f7, forall₂_writeN ev.targets⟩⟩

/-- The canonical encoding of a record is accepted exactly when the record is grammatical. -/
theorem readEvaluationRecord_write_iff (ev : EmpiricalV2.EvaluationRecord) :
    readEvaluationRecord (writeEvaluationRecord ev) = some ev ↔ EvaluationGrammar ev :=
  ⟨readEvaluationRecord_grammar, readEvaluationRecord_write ev⟩

/-! ## Training -/

/-- `Training` keys in canonical order. -/
def trainingKeys : List String := ["batchSize", "dataset", "preprocessing", "size"]

theorem trainingKeys_strict : KeysStrict trainingKeys := by decide +kernel

/-- The structural reader of a version-2 `Training`. Its agreement with the Experiment's
conditions is checked elsewhere. References are neither resolved nor hashed. -/
def readTrainingRecord (v : V) : Option TrainingRecord := do
  let members ← closedObject trainingKeys v
  let batchSize ← memberRead members "batchSize" readP
  let dataset ← memberRead members "dataset" readRefExact
  let preprocessing ← memberRead members "preprocessing" readRefExact
  let size ← memberRead members "size" readP
  some ⟨dataset, preprocessing, size, batchSize⟩

/-- Every `Training` member, in canonical key order, read by its member reader. -/
def TrainingFields (v : V) (tr : TrainingRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = trainingKeys ∧
    canonical v = true ∧
    memberRead members "batchSize" readP = some tr.batchSize ∧
    memberRead members "dataset" readRefExact = some tr.dataset ∧
    memberRead members "preprocessing" readRefExact = some tr.preprocessing ∧
    memberRead members "size" readP = some tr.size

/-- Exact characterization of a successful read of the `Training` reader. -/
theorem readTrainingRecord_eq_some (v : V) (tr : TrainingRecord) :
    readTrainingRecord v = some tr ↔ TrainingFields v tr := by
  constructor
  · intro accepted
    unfold readTrainingRecord at accepted
    obtain ⟨members, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨batchSize, h1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨dataset, h2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨preprocessing, h3, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨size, h4, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have eq := Option.some.inj accepted
    subst tr
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h1, h2, h3, h4⟩
  · rintro ⟨members, hv, hk, hc, h1, h2, h3, h4⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readTrainingRecord
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨tr.batchSize, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨tr.dataset, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨tr.preprocessing, h3, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨tr.size, h4, ?_⟩
    rfl

/-- Member-by-member characterization of a successful `Training` read in terms of the original
syntax. -/
theorem readTrainingRecord_iff_members (v : V) (tr : TrainingRecord) :
    readTrainingRecord v = some tr ↔
      (∃ members, v = .object members ∧ members.map Prod.fst = trainingKeys) ∧
      canonical v = true ∧
      ((∃ s, field? v "batchSize" = some (.string s) ∧ NatText s ∧
        decimalValue s = tr.batchSize) ∧ 0 < tr.batchSize) ∧
      (field? v "dataset" = some (writeRef tr.dataset) ∧ RefGrammar tr.dataset) ∧
      (field? v "preprocessing" = some (writeRef tr.preprocessing) ∧
        RefGrammar tr.preprocessing) ∧
      ((∃ s, field? v "size" = some (.string s) ∧ NatText s ∧ decimalValue s = tr.size) ∧
        0 < tr.size) := by
  rw [readTrainingRecord_eq_some]
  constructor
  · rintro ⟨members, hv, hk, hc, h1, h2, h3, h4⟩
    exact ⟨⟨members, hv, hk⟩, hc, (positiveMember_iff hv _ _).mp h1,
      (refMember_iff hv _ _).mp h2, (refMember_iff hv _ _).mp h3,
      (positiveMember_iff hv _ _).mp h4⟩
  · rintro ⟨⟨members, hv, hk⟩, hc, h1, h2, h3, h4⟩
    exact ⟨members, hv, hk, hc, (positiveMember_iff hv _ _).mpr h1,
      (refMember_iff hv _ _).mpr h2, (refMember_iff hv _ _).mpr h3,
      (positiveMember_iff hv _ _).mpr h4⟩

/-- The grammar of every decoded `Training`. -/
def TrainingGrammar (tr : TrainingRecord) : Prop :=
  RefGrammar tr.dataset ∧ RefGrammar tr.preprocessing ∧ 0 < tr.size ∧ 0 < tr.batchSize

instance (tr : TrainingRecord) : Decidable (TrainingGrammar tr) := by
  unfold TrainingGrammar
  infer_instance

theorem readTrainingRecord_grammar {v : V} {tr : TrainingRecord}
    (accepted : readTrainingRecord v = some tr) : TrainingGrammar tr := by
  obtain ⟨_, _, ⟨_, hbs⟩, ⟨_, hds⟩, ⟨_, hpp⟩, ⟨_, hsz⟩⟩ :=
    (readTrainingRecord_iff_members v tr).mp accepted
  exact ⟨hds, hpp, hsz, hbs⟩

/-- Positivity of `size` and `batchSize` (the `P` grammar) for every decoded `Training`. -/
theorem readTrainingRecord_positive {v : V} {tr : TrainingRecord}
    (accepted : readTrainingRecord v = some tr) : 0 < tr.size ∧ 0 < tr.batchSize :=
  ⟨(readTrainingRecord_grammar accepted).2.2.1, (readTrainingRecord_grammar accepted).2.2.2⟩

/-- Closed keys: any other key list rejects. This includes a missing, extra, repeated or
misordered member. -/
theorem readTrainingRecord_rejects_keys {members : List (String × V)}
    (hk : members.map Prod.fst ≠ trainingKeys) :
    readTrainingRecord (.object members) = none := by
  cases h : readTrainingRecord (.object members) with
  | none => rfl
  | some tr =>
      exfalso
      obtain ⟨ms, hv, hk', _⟩ := (readTrainingRecord_eq_some _ tr).mp h
      cases hv
      exact hk hk'

/-- Canonical `Training` syntax. -/
def writeTrainingRecord (tr : TrainingRecord) : V :=
  .object [("batchSize", writeN tr.batchSize), ("dataset", writeRef tr.dataset),
    ("preprocessing", writeRef tr.preprocessing), ("size", writeN tr.size)]

theorem canonical_writeTrainingRecord (tr : TrainingRecord) :
    canonical (writeTrainingRecord tr) = true := by
  rw [writeTrainingRecord]
  refine canonical_object_of ?_ ?_
  · exact trainingKeys_strict
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact canonical_writeN tr.batchSize
    · exact canonical_writeRef tr.dataset
    · exact canonical_writeRef tr.preprocessing
    · exact canonical_writeN tr.size

theorem field_writeTrainingRecord (tr : TrainingRecord) :
    field? (writeTrainingRecord tr) "batchSize" = some (writeN tr.batchSize) ∧
    field? (writeTrainingRecord tr) "dataset" = some (writeRef tr.dataset) ∧
    field? (writeTrainingRecord tr) "preprocessing" = some (writeRef tr.preprocessing) ∧
    field? (writeTrainingRecord tr) "size" = some (writeN tr.size) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [writeTrainingRecord, field?, members?, lookupMember]

/-- Non-vacuity: the canonical encoding of every grammatical record is accepted and decodes to
that record. -/
theorem readTrainingRecord_write (tr : TrainingRecord) (h : TrainingGrammar tr) :
    readTrainingRecord (writeTrainingRecord tr) = some tr := by
  obtain ⟨hds, hpp, hsz, hbs⟩ := h
  obtain ⟨f1, f2, f3, f4⟩ := field_writeTrainingRecord tr
  apply (readTrainingRecord_iff_members _ _).mpr
  exact ⟨⟨_, rfl, rfl⟩, canonical_writeTrainingRecord tr,
    ⟨⟨String.ofList (natChars tr.batchSize), f1, natText_natChars _, decimalValue_natChars _⟩,
      hbs⟩,
    ⟨f2, hds⟩, ⟨f3, hpp⟩,
    ⟨⟨String.ofList (natChars tr.size), f4, natText_natChars _, decimalValue_natChars _⟩, hsz⟩⟩

theorem readTrainingRecord_write_iff (tr : TrainingRecord) :
    readTrainingRecord (writeTrainingRecord tr) = some tr ↔ TrainingGrammar tr :=
  ⟨readTrainingRecord_grammar, readTrainingRecord_write tr⟩

/-! ## The separate consistency check -/

/-- The structural read followed by the consistency check. Nothing is repaired. -/
def readValidEvaluationRecord (v : V) : Option EmpiricalV2.EvaluationRecord :=
  keep EvaluationValid (readEvaluationRecord v)

theorem readValidEvaluationRecord_eq_some (v : V) (ev : EmpiricalV2.EvaluationRecord) :
    readValidEvaluationRecord v = some ev ↔
      readEvaluationRecord v = some ev ∧ EvaluationValid ev :=
  keep_eq_some EvaluationValid (readEvaluationRecord v) ev

end AdamW.EmpiricalV2.Decode

namespace AdamW.EmpiricalV2

open EmpiricalWire Decode

/-! ## Values consumed downstream -/

/-- `e` carries exactly the values of a decoded `Evaluation`: its identifier, both references,
the size, the number of classes, and the targets in their original order. -/
def EvaluationSupplies (ev : EmpiricalV2.EvaluationRecord) (e : Expected) : Prop :=
  e.evaluation = ev.id ∧ e.dataset = ev.dataset ∧ e.preprocessing = ev.preprocessing ∧
    e.evaluationSize = ev.size ∧ e.classes = ev.classes ∧ e.targets = ev.targets

instance (ev : EmpiricalV2.EvaluationRecord) (e : Expected) :
    Decidable (EvaluationSupplies ev e) := by
  unfold EvaluationSupplies
  infer_instance

/-- `e` carries exactly the values of a decoded `Training`. -/
def TrainingSupplies (tr : TrainingRecord) (e : Expected) : Prop :=
  e.trainingDataset = tr.dataset ∧ e.trainingPreprocessing = tr.preprocessing ∧
    e.trainingSize = tr.size ∧ e.trainingBatchSize = tr.batchSize

instance (tr : TrainingRecord) (e : Expected) : Decidable (TrainingSupplies tr e) := by
  unfold TrainingSupplies
  infer_instance

/-- The `Expected` subrecord built from a decoded `Evaluation` and the decoded `Training` of one
Experiment. The other members come from other parts of the containing document and are
parameters here. -/
def expectedOfRecords (document : Ref) (purpose : Purpose) (experiment : String)
    (ev : EmpiricalV2.EvaluationRecord) (tr : TrainingRecord)
    (conditionTrainingExamples conditionBatchSize evaluationCrops : Nat) : Expected where
  document := document
  purpose := purpose
  experiment := experiment
  evaluation := ev.id
  dataset := ev.dataset
  preprocessing := ev.preprocessing
  evaluationSize := ev.size
  classes := ev.classes
  targets := ev.targets
  trainingDataset := tr.dataset
  trainingPreprocessing := tr.preprocessing
  trainingSize := tr.size
  trainingBatchSize := tr.batchSize
  conditionTrainingExamples := conditionTrainingExamples
  conditionBatchSize := conditionBatchSize
  evaluationCrops := evaluationCrops

theorem expectedOfRecords_supplies (document : Ref) (purpose : Purpose) (experiment : String)
    (ev : EmpiricalV2.EvaluationRecord) (tr : TrainingRecord) (n b c : Nat) :
    EvaluationSupplies ev (expectedOfRecords document purpose experiment ev tr n b c) ∧
      TrainingSupplies tr (expectedOfRecords document purpose experiment ev tr n b c) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- For a decoded `Evaluation`, the members of `Expected` consumed later are the original
syntax: the identifier text, the exact encodings of both references, the decimal texts of both
counts, and the target texts in their original positions. -/
theorem suppliedEvaluation_original {v : V} {ev : EmpiricalV2.EvaluationRecord} {e : Expected}
    (accepted : readEvaluationRecord v = some ev) (h : EvaluationSupplies ev e) :
    field? v "id" = some (.string e.evaluation) ∧
    field? v "dataset" = some (writeRef e.dataset) ∧
    field? v "preprocessing" = some (writeRef e.preprocessing) ∧
    (∃ s, field? v "size" = some (.string s) ∧ NatText s ∧ decimalValue s = e.evaluationSize) ∧
    (∃ s, field? v "classes" = some (.string s) ∧ NatText s ∧ decimalValue s = e.classes) ∧
    (∃ xs, field? v "targets" = some (.array xs) ∧
      List.Forall₂ (fun (x : V) (n : Nat) => ∃ s, x = .string s ∧ NatText s ∧
        decimalValue s = n) xs e.targets) := by
  obtain ⟨hid, hds, hpp, hsz, hcl, htg⟩ := h
  obtain ⟨_, _, ⟨hc, _⟩, ⟨hd, _⟩, ⟨hi, _⟩, ⟨hp, _⟩, ⟨hs, _⟩, _, ht⟩ :=
    (readEvaluationRecord_iff_members v ev).mp accepted
  rw [hid, hds, hpp, hsz, hcl, htg]
  exact ⟨hi, hd, hp, hs, hc, ht⟩

/-- For a decoded `Training`, the members of `Expected` consumed later are the original
syntax. -/
theorem suppliedTraining_original {v : V} {tr : TrainingRecord} {e : Expected}
    (accepted : readTrainingRecord v = some tr) (h : TrainingSupplies tr e) :
    field? v "dataset" = some (writeRef e.trainingDataset) ∧
    field? v "preprocessing" = some (writeRef e.trainingPreprocessing) ∧
    (∃ s, field? v "size" = some (.string s) ∧ NatText s ∧ decimalValue s = e.trainingSize) ∧
    (∃ s, field? v "batchSize" = some (.string s) ∧ NatText s ∧
      decimalValue s = e.trainingBatchSize) := by
  obtain ⟨hds, hpp, hsz, hbs⟩ := h
  obtain ⟨_, _, ⟨hb, _⟩, ⟨hd, _⟩, ⟨hp, _⟩, ⟨hs, _⟩⟩ :=
    (readTrainingRecord_iff_members v tr).mp accepted
  rw [hds, hpp, hsz, hbs]
  exact ⟨hd, hp, hs, hb⟩

/-- The derived example identifiers use the digest of the decoded dataset reference. Their
`"val"` component is the split that the reader requires. -/
theorem evaluationId_supplied {ev : EmpiricalV2.EvaluationRecord} {e : Expected}
    (h : EvaluationSupplies ev e) (i : Fin e.evaluationSize) :
    evaluationId e i =
      "[\"" ++ ev.dataset.sha256 ++ "\",\"val\",\"" ++ toString (i.val + 1) ++ "\"]" := by
  unfold evaluationId
  rw [h.2.1]

/-- Training geometry is the decoded size and batch size. The test pass has the decoded
evaluation size. -/
theorem geometry_supplied {ev : EmpiricalV2.EvaluationRecord} {tr : TrainingRecord}
    {e : Expected} (he : EvaluationSupplies ev e) (ht : TrainingSupplies tr e) :
    geometry e .train = ⟨tr.size, tr.batchSize, 1⟩ ∧ (geometry e .test).size = ev.size := by
  refine ⟨?_, he.2.2.2.1⟩
  show (⟨e.trainingSize, e.trainingBatchSize, 1⟩ : Geometry) = ⟨tr.size, tr.batchSize, 1⟩
  rw [ht.2.2.1, ht.2.2.2]

/-- With decoded records and a consistent Evaluation, the evaluation and training conjuncts of
`ExpectedGeometry` hold. What remains are exactly the Experiment-level conjuncts: training
against conditions, and crops. -/
theorem expectedGeometry_iff_conditions {ve vt : V} {ev : EmpiricalV2.EvaluationRecord}
    {tr : TrainingRecord} {e : Expected}
    (hev : readEvaluationRecord ve = some ev) (htr : readTrainingRecord vt = some tr)
    (valid : EvaluationValid ev) (he : EvaluationSupplies ev e) (ht : TrainingSupplies tr e) :
    ExpectedGeometry e ↔
      e.trainingSize = e.conditionTrainingExamples ∧ e.trainingBatchSize = e.conditionBatchSize ∧
        0 < e.evaluationCrops ∧ e.evaluationCrops ≤ e.conditionBatchSize := by
  have hepos := readEvaluationRecord_positive hev
  have htpos := readTrainingRecord_positive htr
  unfold ExpectedGeometry
  constructor
  · rintro ⟨_, _, _, _, h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_, h1, h2, h3, h4⟩
    · rw [ht.2.2.1]
      exact htpos.1
    · rw [ht.2.2.2]
      exact htpos.2
    · rw [he.2.2.2.1]
      exact hepos.1
    · rw [he.2.2.2.2.1]
      exact valid.1

/-- With a consistent supplied Evaluation, `EvaluationChecks` reduces to its identifier and
label conjuncts. -/
theorem evaluationChecks_iff_supplied {ev : EmpiricalV2.EvaluationRecord} {e : Expected}
    (valid : EvaluationValid ev) (h : EvaluationSupplies ev e)
    (s : EvaluationSet e.evaluationSize e.classes) :
    EvaluationChecks e s ↔
      s.exampleId = evaluationId e ∧ ∀ i, e.targets[i.val]? = some ((s.target i).val + 1) := by
  unfold EvaluationChecks
  constructor
  · rintro ⟨_, _, hid, hts⟩
    exact ⟨hid, hts⟩
  · rintro ⟨hid, hts⟩
    refine ⟨?_, ?_, hid, hts⟩
    · rw [h.2.2.2.2.1]
      exact valid.1
    · rw [h.2.2.2.2.2, h.2.2.2.1]
      exact valid.2.1

/-! ## The label reading of `readEvaluation` -/

/-- Every in-bounds position of a list holds a value. -/
theorem targetAt_exists : ∀ (xs : List Nat) (i : Nat), i < xs.length → ∃ t, xs[i]? = some t
  | [], _, h => by simp at h
  | x :: _, 0, _ => ⟨x, by first | rfl | simp⟩
  | _ :: xs, i + 1, h => by
      have hr := targetAt_exists xs i (by first | exact Nat.lt_of_succ_lt_succ h | simpa using h)
      first | exact hr | simpa using hr

/-- A position holding a value is in bounds. -/
theorem targetIndex_lt : ∀ (xs : List Nat) (i t : Nat), xs[i]? = some t → i < xs.length
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => by first | exact Nat.succ_pos _ | simp
  | _ :: xs, i + 1, t, h => by
      have hr := targetIndex_lt xs i t (by first | exact h | simpa using h)
      first | exact Nat.succ_lt_succ hr | simpa using hr

/-- `readLabel` accepts a one-based class number and returns the zero-based class. -/
theorem readLabel_of_range {classes t : Nat} (h : 1 ≤ t ∧ t ≤ classes) :
    readLabel classes t = some ⟨t - 1, by omega⟩ := by
  have hc : 0 < t ∧ t ≤ classes := ⟨by omega, h.2⟩
  simp only [readLabel, dif_pos hc]

/-- `readLabel` accepts only one-based class numbers, and the label is the number minus one. -/
theorem range_of_readLabel {classes t : Nat} {c : Fin classes}
    (h : readLabel classes t = some c) : (1 ≤ t ∧ t ≤ classes) ∧ c.val + 1 = t := by
  unfold readLabel at h
  by_cases hr : 0 < t ∧ t ≤ classes
  · rw [dif_pos hr] at h
    have hc := Option.some.inj h
    subst hc
    exact ⟨⟨by omega, hr.2⟩, by show t - 1 + 1 = t; omega⟩
  · rw [dif_neg hr] at h
    cases h

/-- If there is one target per position and every target is in range, then the label reading
succeeds at every position and returns the target minus one. -/
theorem collectLabels_of_range {size classes : Nat} {targets : List Nat}
    (hlen : targets.length = size) (hrange : ∀ t ∈ targets, 1 ≤ t ∧ t ≤ classes) :
    ∃ labels : Fin size → Fin classes,
      EmpiricalClassification.collectFin
          (fun i : Fin size => targets[i.val]?.bind (readLabel classes)) = some labels ∧
        ∀ i : Fin size, targets[i.val]? = some ((labels i).val + 1) := by
  have hget : ∀ i : Fin size, ∃ t, targets[i.val]? = some t ∧ 1 ≤ t ∧ t ≤ classes := by
    intro i
    obtain ⟨t, ht⟩ := targetAt_exists targets i.val (by have := i.isLt; omega)
    exact ⟨t, ht, hrange t (List.mem_iff_getElem?.mpr ⟨i.val, ht⟩)⟩
  choose t ht hr using hget
  refine ⟨fun i => ⟨t i - 1, by have := hr i; omega⟩, ?_, ?_⟩
  · apply (EmpiricalClassification.collectFin_eq_some _ _).mpr
    intro i
    exact (congrArg (fun (o : Option Nat) => o.bind (readLabel classes)) (ht i)).trans
      (readLabel_of_range (hr i))
  · intro i
    exact (ht i).trans (congrArg some (by have := hr i; show t i = t i - 1 + 1; omega))

/-- Conversely, if the label reading succeeds and there is one target per position, then every
target is in range. -/
theorem range_of_collectLabels {size classes : Nat} {targets : List Nat}
    (hlen : targets.length = size) {labels : Fin size → Fin classes}
    (h : EmpiricalClassification.collectFin
      (fun i : Fin size => targets[i.val]?.bind (readLabel classes)) = some labels) :
    ∀ t ∈ targets, 1 ≤ t ∧ t ≤ classes := by
  intro t ht
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
  have hlt : i < size := by
    have := targetIndex_lt targets i t hi
    omega
  have hf : targets[i]?.bind (readLabel classes) = some (labels ⟨i, hlt⟩) :=
    (EmpiricalClassification.collectFin_eq_some _ labels).mp h ⟨i, hlt⟩
  rw [hi] at hf
  have hr : readLabel classes t = some (labels ⟨i, hlt⟩) := hf
  exact (range_of_readLabel hr).1

/-- `EvaluationValid` is exactly the class bound, one target per example, and success of the
label reading of `readEvaluation`. -/
theorem evaluationValid_iff_labels (ev : EmpiricalV2.EvaluationRecord) :
    EvaluationValid ev ↔ 5 ≤ ev.classes ∧ ev.targets.length = ev.size ∧
      ∃ labels : Fin ev.size → Fin ev.classes,
        EmpiricalClassification.collectFin
          (fun i : Fin ev.size => ev.targets[i.val]?.bind (readLabel ev.classes)) =
          some labels := by
  constructor
  · rintro ⟨hc, hl, hr⟩
    obtain ⟨labels, hlabels, _⟩ := collectLabels_of_range hl hr
    exact ⟨hc, hl, labels, hlabels⟩
  · rintro ⟨hc, hl, labels, hlabels⟩
    exact ⟨hc, hl, range_of_collectLabels hl hlabels⟩

/-- For a supplied consistent Evaluation, the label reading of `readEvaluation` on `e` succeeds.
Each label is the declared target minus one, which is the last conjunct of
`EvaluationChecks`. -/
theorem labels_supplied {ev : EmpiricalV2.EvaluationRecord} {e : Expected}
    (valid : EvaluationValid ev) (h : EvaluationSupplies ev e) :
    ∃ labels : Fin e.evaluationSize → Fin e.classes,
      EmpiricalClassification.collectFin
          (fun i : Fin e.evaluationSize => e.targets[i.val]?.bind (readLabel e.classes)) =
        some labels ∧
      ∀ i : Fin e.evaluationSize, e.targets[i.val]? = some ((labels i).val + 1) :=
  collectLabels_of_range
    (by rw [h.2.2.2.2.2, h.2.2.2.1]; exact valid.2.1)
    (by rw [h.2.2.2.2.2, h.2.2.2.2.1]; exact valid.2.2)

end AdamW.EmpiricalV2
