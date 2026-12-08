import AdamW.EmpiricalV2QueryDecode
import AdamW.EmpiricalV2DeclaredRun

/-!
# Complete Expected document decoding

The document reader consumes the literal version and kind and every declared
collection, retaining order, multiplicity and all fields. The byte reader uses
the canonical JSON parser on the supplied bytes.

The separate validity predicate checks collection order, local consistency,
unique internal references and declared query/report bounds. It is an
acceptance predicate, not the full version-2 diagnostic procedure: error
locations, exhaustive independent errors, external artifact resolution and
Observed-dependent checks remain separate. Neither declarations nor decoding
establish actual execution, historical completeness or reference authenticity.
-/

namespace AdamW.EmpiricalV2

structure ExpectedRecord where
  evaluations : List EmpiricalV2.EvaluationRecord
  experiments : List ExperimentRecord
  format : String
  id : String
  kind : String
  purpose : Purpose
  queries : List QueryRecord
  reports : List ReportRequest
  revision : Nat
  unresolved : List ObligationRecord
  deriving DecidableEq, Repr

namespace Decode

open EmpiricalWire

def expectedKeys : List String :=
  ["evaluations", "experiments", "format", "id", "kind", "purpose", "queries",
    "reports", "revision", "unresolved"]

theorem expectedKeys_strict : KeysStrict expectedKeys := by decide +kernel

def readExpectedRecord (v : V) : Option ExpectedRecord := do
  let members ← closedObject expectedKeys v
  let a0 ← memberRead members "evaluations" (readArray readEvaluationRecord)
  let a1 ← memberRead members "experiments" (readArray readExperimentRecord)
  let a2 ← memberRead members "format" (readLiteral "adamw-empirical/2")
  let a3 ← memberRead members "id" readID
  let a4 ← memberRead members "kind" (readLiteral "expected")
  let a5 ← memberRead members "purpose" readPurpose
  let a6 ← memberRead members "queries" readQueryRecords
  let a7 ← memberRead members "reports" readReportRequests
  let a8 ← memberRead members "revision" readN
  let a9 ← memberRead members "unresolved" readObligationRecords
  some ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

def ExpectedRecordFields (v : V) (r : ExpectedRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = expectedKeys ∧
    canonical v = true ∧
    memberRead members "evaluations" (readArray readEvaluationRecord) = some r.evaluations ∧
    memberRead members "experiments" (readArray readExperimentRecord) = some r.experiments ∧
    memberRead members "format" (readLiteral "adamw-empirical/2") = some r.format ∧
    memberRead members "id" readID = some r.id ∧
    memberRead members "kind" (readLiteral "expected") = some r.kind ∧
    memberRead members "purpose" readPurpose = some r.purpose ∧
    memberRead members "queries" readQueryRecords = some r.queries ∧
    memberRead members "reports" readReportRequests = some r.reports ∧
    memberRead members "revision" readN = some r.revision ∧
    memberRead members "unresolved" readObligationRecords = some r.unresolved

theorem readExpectedRecord_eq_some (v : V) (r : ExpectedRecord) :
    readExpectedRecord v = some r ↔ ExpectedRecordFields v r := by
  constructor
  · intro h
    unfold readExpectedRecord at h
    obtain ⟨members, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a4, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a5, h5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a6, h6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a7, h7, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a8, h8, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a9, h9, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨members, hv, hk, hc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    unfold readExpectedRecord
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.evaluations, h0, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.experiments, h1, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.format, h2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.id, h3, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.kind, h4, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.purpose, h5, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.queries, h6, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.reports, h7, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.revision, h8, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.unresolved, h9, ?_⟩
    rfl

/-- Original collection positions, including duplicates before validity checking. -/
theorem readExpectedRecord_collections {v : V} {r : ExpectedRecord}
    (h : readExpectedRecord v = some r) :
    (∃ xs, field? v "evaluations" = some (.array xs) ∧
      List.Forall₂ (fun x e => readEvaluationRecord x = some e) xs r.evaluations) ∧
    (∃ xs, field? v "experiments" = some (.array xs) ∧
      List.Forall₂ (fun x e => readExperimentRecord x = some e) xs r.experiments) ∧
    (∃ xs, field? v "queries" = some (.array xs) ∧
      List.Forall₂ (fun x e => readQueryRecord x = some e) xs r.queries) ∧
    (∃ xs, field? v "reports" = some (.array xs) ∧
      List.Forall₂ (fun x e => readReportRequest x = some e) xs r.reports) ∧
    (∃ xs, field? v "unresolved" = some (.array xs) ∧
      List.Forall₂ (fun x e => readObligationRecord x = some e) xs r.unresolved) := by
  obtain ⟨members, hv, _, _, h0, h1, _, _, _, _, h6, h7, _, h9⟩ :=
    (readExpectedRecord_eq_some v r).mp h
  exact ⟨(arrayMember_iff hv _ _ _).mp h0, (arrayMember_iff hv _ _ _).mp h1,
    (arrayMember_iff hv _ _ _).mp h6, (arrayMember_iff hv _ _ _).mp h7,
    (arrayMember_iff hv _ _ _).mp h9⟩

theorem readExpectedRecord_metadata {v : V} {r : ExpectedRecord}
    (h : readExpectedRecord v = some r) :
    (field? v "format" = some (.string "adamw-empirical/2") ∧
      r.format = "adamw-empirical/2") ∧
    (field? v "id" = some (.string r.id) ∧ IDText r.id) ∧
    (field? v "kind" = some (.string "expected") ∧ r.kind = "expected") ∧
    field? v "purpose" = some (.string (purposeText r.purpose)) ∧
    (∃ s, field? v "revision" = some (.string s) ∧ NatText s ∧ decimalValue s = r.revision) := by
  obtain ⟨members, hv, _, _, _, _, h2, h3, h4, h5, _, _, h8, _⟩ :=
    (readExpectedRecord_eq_some v r).mp h
  refine ⟨(literalMember_iff hv _ _ _).mp h2, (idMember_iff hv _ _).mp h3,
    (literalMember_iff hv _ _ _).mp h4, ?_, (natMember_iff hv _ _).mp h8⟩
  obtain ⟨child, hc, hp⟩ := fieldsRead hv h5
  exact hc.trans (congrArg some ((readPurpose_eq_some _ _).mp hp))

def readExpectedBytes (bytes : List UInt8) : Option ExpectedRecord := do
  let tree ← EmpiricalWire.decode bytes
  readExpectedRecord tree

theorem readExpectedBytes_fields {bytes : List UInt8} {r : ExpectedRecord}
    (h : readExpectedBytes bytes = some r) :
    ∃ tree, EmpiricalWire.decode bytes = some tree ∧
      encodeDocument tree = bytes ∧ ExpectedRecordFields tree r := by
  obtain ⟨tree, ht, hr⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨tree, ht, EmpiricalWire.decode_preserves ht,
    (readExpectedRecord_eq_some tree r).mp hr⟩

end Decode

open Decode EmpiricalWire

def ExpectedRecord.findExperiment (d : ExpectedRecord) (ident : String) :
    Option ExperimentRecord :=
  uniqueBy (fun e => e.id == ident) d.experiments

/-- Resolves both identifiers uniquely. Different seeds do not prove independence. -/
def ExpectedRecord.resolveSide (d : ExpectedRecord) (side : SideRecord) :
    Option ExperimentRecord := do
  let e ← d.findExperiment side.experiment
  let _ ← uniqueBy (fun s => s.id == side.seed) e.seeds
  some e

theorem ExpectedRecord.resolveSide_fields {d : ExpectedRecord} {side : SideRecord}
    {e : ExperimentRecord} (h : d.resolveSide side = some e) :
    d.findExperiment side.experiment = some e ∧ e ∈ d.experiments ∧
      e.id = side.experiment ∧
      ∃ seed, uniqueBy (fun s => s.id == side.seed) e.seeds = some seed ∧ seed.id = side.seed := by
  unfold ExpectedRecord.resolveSide at h
  obtain ⟨e', he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨seed, hs, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  obtain ⟨hm, hi⟩ := uniqueBy_member he
  exact ⟨he, hm, by simpa only [beq_iff_eq] using hi, seed, hs,
    by simpa only [beq_iff_eq] using (uniqueBy_member hs).2⟩

def ExperimentRecord.cellDeclared (e : ExperimentRecord) (c : CellRecord) : Bool :=
  decide (c.rate < e.rates.length ∧ c.decay < e.decays.length)

def ExpectedRecord.atDeclared (d : ExpectedRecord) (a : At) : Bool :=
  (d.resolveSide a.side).any fun e =>
    e.cellDeclared a.cell && decide (a.key.checkpoint < e.design.checkpoints.length)

/-- Equality of evaluation identifiers, each resolved uniquely in the same document. -/
def ExpectedRecord.sameEvaluation (d : ExpectedRecord) (left right : ExperimentRecord) : Bool :=
  left.evaluation == right.evaluation &&
    (left.resolveEvaluation d.evaluations).isSome &&
    (right.resolveEvaluation d.evaluations).isSome

def ExpectedRecord.queryDeclared (d : ExpectedRecord) : QueryVariant → Bool
  | .counts request => d.atDeclared request
  | .selectedComparison baseline candidate _ _ _ _ =>
      (d.resolveSide baseline).any fun b =>
        (d.resolveSide candidate).any fun c => d.sameEvaluation b c
  | .slice side axis fixed _ =>
      (d.resolveSide side).any fun e =>
        match axis with
        | .rate => decide (fixed < e.decays.length)
        | .decay => decide (fixed < e.rates.length)
  | .coordinate side base rates decays _ =>
      (d.resolveSide side).any fun e =>
        e.cellDeclared base && rates.all (fun i => decide (i < e.rates.length)) &&
          decays.all (fun i => decide (i < e.decays.length))
  | .matchedLoss baseline candidate baselineCells candidateCells _ _ =>
      (d.resolveSide baseline).any fun b =>
        (d.resolveSide candidate).any fun c =>
          d.sameEvaluation b c && b.attachments.contains .loss && c.attachments.contains .loss &&
            baselineCells.all b.cellDeclared && candidateCells.all c.cellDeclared
  | .crossing side cell _ _ =>
      (d.resolveSide side).any fun e => e.cellDeclared cell
  | .normalization side decay _ _ =>
      (d.resolveSide side).any fun e => decide (decay < e.decays.length)

def ExpectedRecord.reportDeclared (d : ExpectedRecord) : ReportVariant → Bool
  | .grid experiment => (d.findExperiment experiment).isSome
  | .loss request => d.atDeclared request
  | .chronology run =>
      (d.resolveSide ⟨run.experiment, run.seed⟩).any fun e =>
        e.cellDeclared ⟨run.rate, run.decay⟩
  | .scoreBatch request _ => d.atDeclared request

/-- Successful-input collection constraints. Strictness combines nondecreasing
order with uniqueness; diagnostic construction must distinguish their errors. -/
def ExpectedRecord.CollectionsValid (d : ExpectedRecord) : Prop :=
  KeysStrict (d.evaluations.map EmpiricalV2.EvaluationRecord.id) ∧
  KeysStrict (d.experiments.map ExperimentRecord.id) ∧
  QueryIdsStrict d.queries ∧ ReportIdsStrict d.reports ∧ ObligationsStrict d.unresolved

instance (d : ExpectedRecord) : Decidable d.CollectionsValid := by
  unfold ExpectedRecord.CollectionsValid
  infer_instance

def ExpectedRecord.LocalValid (d : ExpectedRecord) : Prop :=
  (∀ ev ∈ d.evaluations, EvaluationValid ev) ∧
  (∀ e ∈ d.experiments, ExperimentValid e) ∧
  (∀ q ∈ d.queries, QueryValid q) ∧
  (∀ o ∈ d.unresolved, ObligationValid o)

instance (d : ExpectedRecord) : Decidable d.LocalValid := by
  unfold ExpectedRecord.LocalValid
  infer_instance

def ExpectedRecord.ReferencesValid (d : ExpectedRecord) : Prop :=
  (∀ e ∈ d.experiments, (e.resolveEvaluation d.evaluations).isSome = true) ∧
  (∀ q ∈ d.queries, d.queryDeclared q.body = true) ∧
  (∀ r ∈ d.reports, d.reportDeclared r.body = true)

instance (d : ExpectedRecord) : Decidable d.ReferencesValid := by
  unfold ExpectedRecord.ReferencesValid
  infer_instance

def ExpectedRecord.Valid (d : ExpectedRecord) : Prop :=
  d.CollectionsValid ∧ d.LocalValid ∧ d.ReferencesValid

instance (d : ExpectedRecord) : Decidable d.Valid := by
  unfold ExpectedRecord.Valid
  infer_instance

namespace Decode

def readValidExpectedRecord (v : V) : Option ExpectedRecord :=
  keep ExpectedRecord.Valid (readExpectedRecord v)

theorem readValidExpectedRecord_eq_some (v : V) (d : ExpectedRecord) :
    readValidExpectedRecord v = some d ↔ readExpectedRecord v = some d ∧ d.Valid :=
  keep_eq_some ExpectedRecord.Valid (readExpectedRecord v) d

def readValidExpectedBytes (bytes : List UInt8) : Option ExpectedRecord :=
  keep ExpectedRecord.Valid (readExpectedBytes bytes)

theorem readValidExpectedBytes_eq_some (bytes : List UInt8) (d : ExpectedRecord) :
    readValidExpectedBytes bytes = some d ↔ readExpectedBytes bytes = some d ∧ d.Valid :=
  keep_eq_some ExpectedRecord.Valid (readExpectedBytes bytes) d

theorem readValidExpectedBytes_fields {bytes : List UInt8} {d : ExpectedRecord}
    (h : readValidExpectedBytes bytes = some d) :
    d.Valid ∧ ∃ tree, EmpiricalWire.decode bytes = some tree ∧
      encodeDocument tree = bytes ∧ ExpectedRecordFields tree d := by
  obtain ⟨hr, hv⟩ := (readValidExpectedBytes_eq_some bytes d).mp h
  exact ⟨hv, readExpectedBytes_fields hr⟩

end Decode

/-- The caller supplies a document reference. This projection does not hash or
authenticate it; byte/reference agreement remains a separate resolver check. -/
def ExpectedRecord.project (d : ExpectedRecord) (document : Ref) (experiment : String) :
    Option Expected := do
  if d.Valid then
    let e ← d.findExperiment experiment
    e.resolveExpected document d.purpose d.evaluations
  else none

theorem ExpectedRecord.project_fields {d : ExpectedRecord} {document : Ref}
    {experiment : String} {out : Expected} (h : d.project document experiment = some out) :
    d.Valid ∧ ∃ e ev, d.findExperiment experiment = some e ∧
      e.resolveEvaluation d.evaluations = some ev ∧ ExperimentValid e ∧ EvaluationValid ev ∧
      e.id = experiment ∧ out = e.expectedSubrecord document d.purpose ev := by
  unfold ExpectedRecord.project at h
  split_ifs at h with valid
  · obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ev, hev, hex, hv, ho⟩ := (e.resolveExpected_eq_some _ _ _ _).mp h
    exact ⟨valid, e, ev, he, hev, hex, hv,
      by simpa only [beq_iff_eq] using (uniqueBy_member he).2, ho⟩

/-- Geometry follows from the exact decoded document, not from a replacement
expected record supplied as an unrelated premise. -/
theorem ExpectedRecord.project_geometry {v : V} {d : ExpectedRecord} {document : Ref}
    {experiment : String} {out : Expected} (read : readExpectedRecord v = some d)
    (h : d.project document experiment = some out) : ExpectedGeometry out := by
  obtain ⟨_, e, ev, he, hev, hex, hv, _, rfl⟩ := d.project_fields h
  obtain ⟨⟨ves, _, hves⟩, ⟨vexs, _, hvexs⟩, _⟩ := readExpectedRecord_collections read
  obtain ⟨ve, _, hve⟩ := forall₂_right_mem hves ev (e.resolveEvaluation_fields _ _ hev).1
  obtain ⟨vx, _, hvx⟩ := forall₂_right_mem hvexs e (uniqueBy_member he).1
  exact expectedSubrecord_geometry hve
    ((readValidExperimentRecord_eq_some _ _).mpr ⟨hvx, hex⟩) hv document d.purpose

/-- No global schema inconsistency is ignored because a selected experiment
happens not to use that record. -/
theorem ExpectedRecord.project_invalid {d : ExpectedRecord} (h : ¬ d.Valid)
    (document : Ref) (experiment : String) : d.project document experiment = none := by
  simp [ExpectedRecord.project, h]

end AdamW.EmpiricalV2
