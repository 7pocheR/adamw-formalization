import AdamW.EmpiricalV2DesignDecode

/-!
# Structural readers of version-2 `Query`, `ReportRequest` and `Obligation` records

Typed records and readers for the `queries`, `reports` and `unresolved` members of the
independent Expected document (sections 4, 7.1 and 8 of `spec/empirical/v2/format.md`):

    Cell  = {rate:N, decay:N}
    Side  = {experiment:ID, seed:ID}
    At    = {side:Side, cell:Cell, checkpoint:N, capture:N}
    Query = {id, kind:"counts", at:At}
          | {id, kind:"selectedComparison", baseline:Side, candidate:Side,
             baselineMetric:Metric, candidateMetric:Metric, reportedMetric:Metric, guard:Guard}
          | {id, kind:"slice", side:Side, axis:"rate"|"decay", fixed:N, metric:Metric}
          | {id, kind:"coordinate", side:Side, base:Cell, rates:N[], decays:N[], metric:Metric}
          | {id, kind:"matchedLoss", baseline:Side, candidate:Side, baselineCells:Cell[],
             candidateCells:Cell[], metric:Metric, tolerance:Q}
          | {id, kind:"crossing", side:Side, cell:Cell, metric:Metric, target:Q}
          | {id, kind:"normalization", side:Side, decay:N, batches:P, period:Q}
    ReportRequest = {id, kind:"grid", experiment:ID} | {id, kind:"loss", at:At}
          | {id, kind:"chronology", run:RunKey} | {id, kind:"scoreBatch", at:At, batch:N}
    Obligation = {census:N, reason:R, refs:Ref[]}

## Types

Existing types are reused: `At` and `EntryKey` for every `At`, `RunKey` for a chronology report,
`ClassificationMetric` for every `Metric`, `RationalRecord` for every `Q` (both reduced components
are retained), and `Ref`. The wire `At` nests `side` and `cell`; `atOf` states the exact
correspondence with the flat existing `At`: `side.experiment`, `side.seed`, `cell.rate`,
`cell.decay` and `checkpoint` are the five members of `key`, and `capture` is `capture`.
`At.side` and `At.cell` invert it (`atOf_parts`).

Every variant field is a concrete argument of a constructor of `QueryVariant` or
`ReportVariant`. `QueryRecord` and `ReportRequest` pair the identifier with the variant. The wire
member `at` is the constructor argument `request`.

## Successful domains

* `readCellRecord`, `readSideRecord` and `readAt` accept exactly the canonical encodings of
  grammatical records (`readCellRecord_eq_some`, `readSideRecord_eq_some`, `readAt_eq_some`). In
  particular `readAt_atOf` gives the exact nested syntax of every `atOf side cell checkpoint
  capture`.
* `readQueryRecord` and `readReportRequest` read the `kind` tag from a closed tag set, require a
  canonical object whose keys are exactly that variant's keys (`queryKeys`, `reportKeys`), and
  read every member of that variant. `readQueryRecord_eq_some` and `readQueryRecord_iff_syntax`
  characterize success through the member readers and through the original syntax; likewise for
  reports. The variant always agrees with the tag (`readQueryVariant_kind`). An unknown, missing
  or non-string tag (`readQueryRecord_rejects_tag`), and keys other than those of the tagged
  variant (`readQueryRecord_rejects_keys`), including members of another variant, reject.
* `readObligationRecord` accepts a closed canonical object with census text, a closed reason tag
  and the canonical encodings of grammatical references (`readObligationRecord_iff_members`).
* Arrays keep order and multiplicity: cell lists are exactly `.array (cells.map writeCellRecord)`,
  references exactly `.array (refs.map writeRef)`, and natural-number lists correspond position by
  position. No requested guard, metric, axis, subset, tolerance, target or period is defaulted.

## Separate local validity

`QueryValid` requires strictly increasing coordinate subsets, cell lists strictly increasing in
(rate, decay) order, a nonnegative matched-loss tolerance and a positive normalization period.
`ObligationValid` requires the census in 11..20 and references strictly increasing by ID.
`QueryIdsStrict`, `ReportIdsStrict` and `ObligationsStrict` state the collection orders.
`ReportRequest` has no local relation beyond its structure.

## Not established here

Resolution of experiment and seed identifiers in the Expected document; declared-domain bounds
of cells, checkpoints, fixed indices and coordinate subsets; capture and batch ranges, which
Observed supplies; the same-evaluation relation of two-sided queries; the matched-loss attachment
requirement; stage-2 diagnostic codes and pointers; and every mathematical query consumer. A
decoded query is a request, not evidence that a computation was performed. An Obligation records
unresolved scope; absence of an Obligation proves nothing about completeness.
-/

namespace AdamW.EmpiricalV2

/-! ## Records -/

/-- `Cell = {rate:N, decay:N}`: zero-based indices into the declared rate and decay axes. -/
structure CellRecord where
  rate : Nat
  decay : Nat
  deriving DecidableEq, Repr

/-- `Side = {experiment:ID, seed:ID}`. -/
structure SideRecord where
  experiment : String
  seed : String
  deriving DecidableEq, Repr

/-- The side of an addressed capture. -/
def At.side (a : At) : SideRecord := ⟨a.key.experiment, a.key.seed⟩

/-- The cell of an addressed capture. -/
def At.cell (a : At) : CellRecord := ⟨a.key.rate, a.key.decay⟩

/-- The existing flat `At` of a nested wire `At`: `side.experiment`, `side.seed`, `cell.rate`,
`cell.decay` and `checkpoint` are the members of `key`, and `capture` is `capture`. -/
def atOf (side : SideRecord) (cell : CellRecord) (checkpoint capture : Nat) : At :=
  ⟨⟨side.experiment, side.seed, cell.rate, cell.decay, checkpoint⟩, capture⟩

theorem atOf_parts (a : At) : atOf a.side a.cell a.key.checkpoint a.capture = a := rfl

theorem atOf_key (side : SideRecord) (cell : CellRecord) (checkpoint capture : Nat) :
    (atOf side cell checkpoint capture).key =
      ⟨side.experiment, side.seed, cell.rate, cell.decay, checkpoint⟩ := rfl

theorem atOf_capture (side : SideRecord) (cell : CellRecord) (checkpoint capture : Nat) :
    (atOf side cell checkpoint capture).capture = capture := rfl

theorem atOf_side (side : SideRecord) (cell : CellRecord) (checkpoint capture : Nat) :
    (atOf side cell checkpoint capture).side = side := rfl

theorem atOf_cell (side : SideRecord) (cell : CellRecord) (checkpoint capture : Nat) :
    (atOf side cell checkpoint capture).cell = cell := rfl

/-- The `Guard` of a `selectedComparison` query. `unguarded` is the tag `"none"`: no further check
is requested. The other tags request the named existing checks; decoding a tag performs none of
them. -/
inductive ComparisonGuard where
  | unguarded | sameHorizon | samePolicy | sameBudget | finalHorizon
  deriving DecidableEq, Repr

/-- The varied axis of a `slice` query; `fixed` indexes the other axis. -/
inductive SliceAxis where
  | rate | decay
  deriving DecidableEq, Repr

/-- The tag of a `Query` variant. -/
inductive QueryKind where
  | counts | selectedComparison | slice | coordinate | matchedLoss | crossing | normalization
  deriving DecidableEq, Repr

/-- The members of each `Query` variant. The wire member `at` is the argument `request`. -/
inductive QueryVariant where
  | counts (request : At)
  | selectedComparison (baseline candidate : SideRecord)
      (baselineMetric candidateMetric reportedMetric : ClassificationMetric)
      (guard : ComparisonGuard)
  | slice (side : SideRecord) (axis : SliceAxis) (fixed : Nat) (metric : ClassificationMetric)
  | coordinate (side : SideRecord) (base : CellRecord) (rates decays : List Nat)
      (metric : ClassificationMetric)
  | matchedLoss (baseline candidate : SideRecord) (baselineCells candidateCells : List CellRecord)
      (metric : ClassificationMetric) (tolerance : RationalRecord)
  | crossing (side : SideRecord) (cell : CellRecord) (metric : ClassificationMetric)
      (target : RationalRecord)
  | normalization (side : SideRecord) (decay batches : Nat) (period : RationalRecord)
  deriving DecidableEq, Repr

def QueryVariant.kind : QueryVariant → QueryKind
  | .counts _ => .counts
  | .selectedComparison .. => .selectedComparison
  | .slice .. => .slice
  | .coordinate .. => .coordinate
  | .matchedLoss .. => .matchedLoss
  | .crossing .. => .crossing
  | .normalization .. => .normalization

/-- A version-2 `Query`: its identifier and its variant. -/
structure QueryRecord where
  id : String
  body : QueryVariant
  deriving DecidableEq, Repr

/-- The tag of a `ReportRequest` variant. -/
inductive ReportKind where
  | grid | loss | chronology | scoreBatch
  deriving DecidableEq, Repr

/-- The members of each `ReportRequest` variant. The wire member `at` is the argument
`request`; a chronology request uses the existing `RunKey`. -/
inductive ReportVariant where
  | grid (experiment : String)
  | loss (request : At)
  | chronology (run : RunKey)
  | scoreBatch (request : At) (batch : Nat)
  deriving DecidableEq, Repr

def ReportVariant.kind : ReportVariant → ReportKind
  | .grid _ => .grid
  | .loss _ => .loss
  | .chronology _ => .chronology
  | .scoreBatch .. => .scoreBatch

/-- A version-2 `ReportRequest`: its identifier and its variant. -/
structure ReportRequest where
  id : String
  body : ReportVariant
  deriving DecidableEq, Repr

/-- The reason tag of an `Obligation`. -/
inductive ObligationReason where
  | historicalProtocol | scientificChoice | missingConsumer | missingData
  | sourceCorrespondence | assurance
  deriving DecidableEq, Repr

/-- A version-2 `Obligation`: unresolved scope, not a satisfied obligation. References keep
their array order and multiplicity. -/
structure ObligationRecord where
  census : Nat
  reason : ObligationReason
  refs : List Ref
  deriving DecidableEq, Repr

end AdamW.EmpiricalV2

namespace AdamW.EmpiricalV2.Decode

open EmpiricalWire

/-! ## Members with exact encodings -/

/-- A member read by a reader that accepts exactly the encodings of its values. -/
theorem encodedMember_iff {α : Type} {v : V} {members : List (String × V)}
    (hv : v = .object members) (key : String) (reader : V → Option α) (encode : α → V)
    (hread : ∀ x a, reader x = some a ↔ x = encode a) (a : α) :
    memberRead members key reader = some a ↔ field? v key = some (encode a) := by
  rw [readerMember_iff hv key reader a]
  constructor
  · rintro ⟨child, hc, hr⟩
    exact hc.trans (congrArg some ((hread child a).mp hr))
  · intro hc
    exact ⟨_, hc, (hread _ a).mpr rfl⟩

/-- A member read by a reader that accepts exactly the encodings of grammatical values. -/
theorem grammarMember_iff {α : Type} {v : V} {members : List (String × V)}
    (hv : v = .object members) (key : String) (reader : V → Option α) (encode : α → V)
    (G : α → Prop) (hread : ∀ x a, reader x = some a ↔ x = encode a ∧ G a) (a : α) :
    memberRead members key reader = some a ↔ field? v key = some (encode a) ∧ G a := by
  rw [readerMember_iff hv key reader a]
  constructor
  · rintro ⟨child, hc, hr⟩
    obtain ⟨he, hg⟩ := (hread child a).mp hr
    exact ⟨hc.trans (congrArg some he), hg⟩
  · rintro ⟨hc, hg⟩
    exact ⟨_, hc, (hread _ a).mpr ⟨rfl, hg⟩⟩

/-! ## Cell -/

/-- `Cell` keys in canonical order. -/
def cellKeys : List String := ["decay", "rate"]

theorem cellKeys_strict : KeysStrict cellKeys := by decide +kernel

/-- Canonical `Cell` syntax. -/
def writeCellRecord (c : CellRecord) : V :=
  .object [("decay", writeN c.decay), ("rate", writeN c.rate)]

theorem field_writeCellRecord (c : CellRecord) :
    field? (writeCellRecord c) "decay" = some (writeN c.decay) ∧
    field? (writeCellRecord c) "rate" = some (writeN c.rate) := by
  refine ⟨?_, ?_⟩ <;> simp [writeCellRecord, field?, members?, lookupMember]

theorem canonical_writeCellRecord (c : CellRecord) : canonical (writeCellRecord c) = true := by
  rw [writeCellRecord]
  refine canonical_object_of ?_ ?_
  · exact cellKeys_strict
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact canonical_writeN _

/-- Produces a candidate only; `readCellRecord` compares its complete encoding. -/
def cellCandidate (v : V) : Option CellRecord := do
  let decay ← (field? v "decay").bind readN
  let rate ← (field? v "rate").bind readN
  some ⟨rate, decay⟩

def readCellRecord (v : V) : Option CellRecord :=
  exactEncoding writeCellRecord v (cellCandidate v)

theorem cellCandidate_write (c : CellRecord) : cellCandidate (writeCellRecord c) = some c := by
  obtain ⟨f1, f2⟩ := field_writeCellRecord c
  unfold cellCandidate
  refine Option.bind_eq_some_iff.mpr
    ⟨c.decay, Option.bind_eq_some_iff.mpr ⟨_, f1, readN_writeN _⟩, ?_⟩
  refine Option.bind_eq_some_iff.mpr
    ⟨c.rate, Option.bind_eq_some_iff.mpr ⟨_, f2, readN_writeN _⟩, ?_⟩
  rfl

/-- Exact accepted domain: the canonical encodings of cells, and nothing else. -/
theorem readCellRecord_eq_some (v : V) (c : CellRecord) :
    readCellRecord v = some c ↔ v = writeCellRecord c := by
  rw [readCellRecord, exactEncoding_eq_some]
  constructor
  · rintro ⟨_, he⟩
    exact he.symm
  · rintro rfl
    exact ⟨cellCandidate_write c, rfl⟩

/-! ## Side -/

/-- `Side` keys in canonical order. -/
def sideKeys : List String := ["experiment", "seed"]

theorem sideKeys_strict : KeysStrict sideKeys := by decide +kernel

/-- Canonical `Side` syntax. -/
def writeSideRecord (s : SideRecord) : V :=
  .object [("experiment", .string s.experiment), ("seed", .string s.seed)]

/-- Both identifiers have `ID` grammar. -/
def SideGrammar (s : SideRecord) : Prop := IDText s.experiment ∧ IDText s.seed

instance (s : SideRecord) : Decidable (SideGrammar s) := by
  unfold SideGrammar
  infer_instance

theorem field_writeSideRecord (s : SideRecord) :
    field? (writeSideRecord s) "experiment" = some (.string s.experiment) ∧
    field? (writeSideRecord s) "seed" = some (.string s.seed) := by
  refine ⟨?_, ?_⟩ <;> simp [writeSideRecord, field?, members?, lookupMember]

theorem canonical_writeSideRecord (s : SideRecord) : canonical (writeSideRecord s) = true := by
  rw [writeSideRecord]
  refine canonical_object_of ?_ ?_
  · exact sideKeys_strict
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [canonical]

/-- Produces a candidate only; `readSideRecord` compares its complete encoding. -/
def sideCandidate (v : V) : Option SideRecord := do
  let experiment ← (field? v "experiment").bind readID
  let seed ← (field? v "seed").bind readID
  some ⟨experiment, seed⟩

def readSideRecord (v : V) : Option SideRecord :=
  exactEncoding writeSideRecord v (sideCandidate v)

theorem sideCandidate_write (s : SideRecord) (h : SideGrammar s) :
    sideCandidate (writeSideRecord s) = some s := by
  obtain ⟨f1, f2⟩ := field_writeSideRecord s
  unfold sideCandidate
  refine Option.bind_eq_some_iff.mpr ⟨s.experiment,
    Option.bind_eq_some_iff.mpr ⟨_, f1, (readID_eq_some _ _).mpr ⟨rfl, h.1⟩⟩, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨s.seed,
    Option.bind_eq_some_iff.mpr ⟨_, f2, (readID_eq_some _ _).mpr ⟨rfl, h.2⟩⟩, ?_⟩
  rfl

/-- Exact accepted domain: the canonical encodings of sides with `ID` grammar. -/
theorem readSideRecord_eq_some (v : V) (s : SideRecord) :
    readSideRecord v = some s ↔ v = writeSideRecord s ∧ SideGrammar s := by
  rw [readSideRecord, exactEncoding_eq_some]
  constructor
  · rintro ⟨hc, he⟩
    refine ⟨he.symm, ?_⟩
    obtain ⟨experiment, hexp, rest⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨seed, hseed, hfinal⟩ := Option.bind_eq_some_iff.mp rest
    have hs : (⟨experiment, seed⟩ : SideRecord) = s := Option.some.inj hfinal
    subst hs
    obtain ⟨_, _, he1⟩ := Option.bind_eq_some_iff.mp hexp
    obtain ⟨_, _, he2⟩ := Option.bind_eq_some_iff.mp hseed
    exact ⟨((readID_eq_some _ _).mp he1).2, ((readID_eq_some _ _).mp he2).2⟩
  · rintro ⟨rfl, hg⟩
    exact ⟨sideCandidate_write s hg, rfl⟩

/-! ## At -/

/-- `At` keys in canonical order. -/
def atKeys : List String := ["capture", "cell", "checkpoint", "side"]

theorem atKeys_strict : KeysStrict atKeys := by decide +kernel

/-- Canonical nested syntax of an existing `At`. -/
def writeAt (a : At) : V :=
  .object [("capture", writeN a.capture), ("cell", writeCellRecord a.cell),
    ("checkpoint", writeN a.key.checkpoint), ("side", writeSideRecord a.side)]

theorem field_writeAt (a : At) :
    field? (writeAt a) "capture" = some (writeN a.capture) ∧
    field? (writeAt a) "cell" = some (writeCellRecord a.cell) ∧
    field? (writeAt a) "checkpoint" = some (writeN a.key.checkpoint) ∧
    field? (writeAt a) "side" = some (writeSideRecord a.side) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [writeAt, field?, members?, lookupMember]

theorem canonical_writeAt (a : At) : canonical (writeAt a) = true := by
  rw [writeAt]
  refine canonical_object_of ?_ ?_
  · exact atKeys_strict
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact canonical_writeN _
    · exact canonical_writeCellRecord _
    · exact canonical_writeN _
    · exact canonical_writeSideRecord _

/-- Produces a candidate only; `readAt` compares its complete encoding. -/
def atCandidate (v : V) : Option At := do
  let capture ← (field? v "capture").bind readN
  let cell ← (field? v "cell").bind readCellRecord
  let checkpoint ← (field? v "checkpoint").bind readN
  let side ← (field? v "side").bind readSideRecord
  some (atOf side cell checkpoint capture)

/-- The reader of a nested wire `At`. It produces the existing flat `At` through `atOf`. -/
def readAt (v : V) : Option At := exactEncoding writeAt v (atCandidate v)

/-- The grammar of an `At`: both side identifiers have `ID` grammar. The checkpoint and capture
are only `N` here; their ranges belong to the declared and observed domains. -/
def AtGrammar (a : At) : Prop := SideGrammar a.side

instance (a : At) : Decidable (AtGrammar a) := by
  unfold AtGrammar
  infer_instance

theorem atCandidate_write (a : At) (h : AtGrammar a) : atCandidate (writeAt a) = some a := by
  obtain ⟨f1, f2, f3, f4⟩ := field_writeAt a
  unfold atCandidate
  refine Option.bind_eq_some_iff.mpr
    ⟨a.capture, Option.bind_eq_some_iff.mpr ⟨_, f1, readN_writeN _⟩, ?_⟩
  refine Option.bind_eq_some_iff.mpr
    ⟨a.cell, Option.bind_eq_some_iff.mpr ⟨_, f2, (readCellRecord_eq_some _ _).mpr rfl⟩, ?_⟩
  refine Option.bind_eq_some_iff.mpr
    ⟨a.key.checkpoint, Option.bind_eq_some_iff.mpr ⟨_, f3, readN_writeN _⟩, ?_⟩
  refine Option.bind_eq_some_iff.mpr
    ⟨a.side, Option.bind_eq_some_iff.mpr ⟨_, f4, (readSideRecord_eq_some _ _).mpr ⟨rfl, h⟩⟩, ?_⟩
  rfl

/-- Exact accepted domain: the canonical nested encoding of an `At` whose side identifiers have
`ID` grammar. -/
theorem readAt_eq_some (v : V) (a : At) : readAt v = some a ↔ v = writeAt a ∧ AtGrammar a := by
  rw [readAt, exactEncoding_eq_some]
  constructor
  · rintro ⟨hc, he⟩
    refine ⟨he.symm, ?_⟩
    obtain ⟨capture, _, rest⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨cell, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨checkpoint, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨side, hside, hfinal⟩ := Option.bind_eq_some_iff.mp rest
    have ha : atOf side cell checkpoint capture = a := Option.some.inj hfinal
    subst ha
    obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hside
    exact ((readSideRecord_eq_some _ _).mp hs).2
  · rintro ⟨rfl, hg⟩
    exact ⟨atCandidate_write a hg, rfl⟩

/-- The exact nested syntax of the existing `At` built from a side, a cell, a checkpoint and a
capture. -/
theorem readAt_atOf (v : V) (side : SideRecord) (cell : CellRecord) (checkpoint capture : Nat) :
    readAt v = some (atOf side cell checkpoint capture) ↔
      v = .object [("capture", writeN capture), ("cell", writeCellRecord cell),
        ("checkpoint", writeN checkpoint), ("side", writeSideRecord side)] ∧
      SideGrammar side :=
  readAt_eq_some v (atOf side cell checkpoint capture)

/-- Every member of a decoded `At`, and the field of the existing `At` that it supplies. -/
theorem readAt_fields {v : V} {a : At} (accepted : readAt v = some a) :
    field? v "side" = some (writeSideRecord ⟨a.key.experiment, a.key.seed⟩) ∧
    field? v "cell" = some (writeCellRecord ⟨a.key.rate, a.key.decay⟩) ∧
    field? v "checkpoint" = some (writeN a.key.checkpoint) ∧
    field? v "capture" = some (writeN a.capture) ∧ SideGrammar a.side := by
  obtain ⟨rfl, hg⟩ := (readAt_eq_some v a).mp accepted
  obtain ⟨f1, f2, f3, f4⟩ := field_writeAt a
  exact ⟨f4, f2, f3, f1, hg⟩

/-! ## Tags -/

def guardText : ComparisonGuard → String
  | .unguarded => "none"
  | .sameHorizon => "sameHorizon"
  | .samePolicy => "samePolicy"
  | .sameBudget => "sameBudget"
  | .finalHorizon => "finalHorizon"

/-- Closed tag set: any other string, and any non-string, is rejected. -/
def readComparisonGuard : V → Option ComparisonGuard :=
  readEnum [.unguarded, .sameHorizon, .samePolicy, .sameBudget, .finalHorizon] guardText

theorem readComparisonGuard_eq_some (v : V) (g : ComparisonGuard) :
    readComparisonGuard v = some g ↔ v = .string (guardText g) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases g <;> decide +kernel

def sliceAxisText : SliceAxis → String
  | .rate => "rate"
  | .decay => "decay"

def readSliceAxis : V → Option SliceAxis := readEnum [.rate, .decay] sliceAxisText

theorem readSliceAxis_eq_some (v : V) (a : SliceAxis) :
    readSliceAxis v = some a ↔ v = .string (sliceAxisText a) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases a <;> decide +kernel

def queryKindText : QueryKind → String
  | .counts => "counts"
  | .selectedComparison => "selectedComparison"
  | .slice => "slice"
  | .coordinate => "coordinate"
  | .matchedLoss => "matchedLoss"
  | .crossing => "crossing"
  | .normalization => "normalization"

def readQueryKind : V → Option QueryKind :=
  readEnum [.counts, .selectedComparison, .slice, .coordinate, .matchedLoss, .crossing,
    .normalization] queryKindText

theorem readQueryKind_eq_some (v : V) (k : QueryKind) :
    readQueryKind v = some k ↔ v = .string (queryKindText k) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases k <;> decide +kernel

theorem queryKindText_injective {a b : QueryKind} (h : queryKindText a = queryKindText b) :
    a = b := by
  have ha := (readQueryKind_eq_some (.string (queryKindText a)) a).mpr rfl
  have hb := (readQueryKind_eq_some (.string (queryKindText a)) b).mpr (by rw [h])
  exact Option.some.inj (ha.symm.trans hb)

def reportKindText : ReportKind → String
  | .grid => "grid"
  | .loss => "loss"
  | .chronology => "chronology"
  | .scoreBatch => "scoreBatch"

def readReportKind : V → Option ReportKind :=
  readEnum [.grid, .loss, .chronology, .scoreBatch] reportKindText

theorem readReportKind_eq_some (v : V) (k : ReportKind) :
    readReportKind v = some k ↔ v = .string (reportKindText k) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases k <;> decide +kernel

theorem reportKindText_injective {a b : ReportKind} (h : reportKindText a = reportKindText b) :
    a = b := by
  have ha := (readReportKind_eq_some (.string (reportKindText a)) a).mpr rfl
  have hb := (readReportKind_eq_some (.string (reportKindText a)) b).mpr (by rw [h])
  exact Option.some.inj (ha.symm.trans hb)

def obligationReasonText : ObligationReason → String
  | .historicalProtocol => "historicalProtocol"
  | .scientificChoice => "scientificChoice"
  | .missingConsumer => "missingConsumer"
  | .missingData => "missingData"
  | .sourceCorrespondence => "sourceCorrespondence"
  | .assurance => "assurance"

def readObligationReason : V → Option ObligationReason :=
  readEnum [.historicalProtocol, .scientificChoice, .missingConsumer, .missingData,
    .sourceCorrespondence, .assurance] obligationReasonText

theorem readObligationReason_eq_some (v : V) (r : ObligationReason) :
    readObligationReason v = some r ↔ v = .string (obligationReasonText r) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases r <;> decide +kernel

/-! ## Member characterizations in original syntax -/

theorem sideMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (s : SideRecord) :
    memberRead members key readSideRecord = some s ↔
      field? v key = some (writeSideRecord s) ∧ SideGrammar s :=
  grammarMember_iff hv key readSideRecord writeSideRecord SideGrammar readSideRecord_eq_some s

theorem cellMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (c : CellRecord) :
    memberRead members key readCellRecord = some c ↔ field? v key = some (writeCellRecord c) :=
  encodedMember_iff hv key readCellRecord writeCellRecord readCellRecord_eq_some c

theorem atMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (a : At) :
    memberRead members key readAt = some a ↔ field? v key = some (writeAt a) ∧ AtGrammar a :=
  grammarMember_iff hv key readAt writeAt AtGrammar readAt_eq_some a

theorem metricMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (m : ClassificationMetric) :
    memberRead members key readClassificationMetric = some m ↔
      field? v key = some (.string (classificationMetricText m)) :=
  encodedMember_iff hv key readClassificationMetric
    (fun m => .string (classificationMetricText m)) readClassificationMetric_eq_some m

theorem guardMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (g : ComparisonGuard) :
    memberRead members key readComparisonGuard = some g ↔
      field? v key = some (.string (guardText g)) :=
  encodedMember_iff hv key readComparisonGuard (fun g => .string (guardText g))
    readComparisonGuard_eq_some g

theorem axisMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (a : SliceAxis) :
    memberRead members key readSliceAxis = some a ↔
      field? v key = some (.string (sliceAxisText a)) :=
  encodedMember_iff hv key readSliceAxis (fun a => .string (sliceAxisText a))
    readSliceAxis_eq_some a

theorem reasonMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (r : ObligationReason) :
    memberRead members key readObligationReason = some r ↔
      field? v key = some (.string (obligationReasonText r)) :=
  encodedMember_iff hv key readObligationReason (fun r => .string (obligationReasonText r))
    readObligationReason_eq_some r

/-- A cell list is exactly the array of the canonical encodings of its cells, in order and with
multiplicity. -/
theorem cellsMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (cs : List CellRecord) :
    memberRead members key (readArray readCellRecord) = some cs ↔
      field? v key = some (.array (cs.map writeCellRecord)) := by
  rw [arrayMember_iff hv key readCellRecord cs]
  constructor
  · rintro ⟨xs, hx, hf⟩
    have h := (forall₂_encode_iff writeCellRecord (fun _ => True) xs cs).mp
      (hf.imp fun x c hc => ⟨(readCellRecord_eq_some x c).mp hc, trivial⟩)
    rw [hx, h.1]
  · intro hx
    refine ⟨_, hx, ?_⟩
    exact ((forall₂_encode_iff writeCellRecord (fun _ => True) _ cs).mpr
      ⟨rfl, fun _ _ => trivial⟩).imp fun x c hc => (readCellRecord_eq_some x c).mpr hc.1

/-- A reference list is exactly the array of the canonical encodings of its references, in order
and with multiplicity, each with `Ref` grammar. -/
theorem refsMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (rs : List Ref) :
    memberRead members key (readArray readRefExact) = some rs ↔
      field? v key = some (.array (rs.map writeRef)) ∧ ∀ r ∈ rs, RefGrammar r := by
  rw [arrayMember_iff hv key readRefExact rs]
  constructor
  · rintro ⟨xs, hx, hf⟩
    have h := (forall₂_encode_iff writeRef RefGrammar xs rs).mp
      (hf.imp fun x r hr => (readRefExact_eq_some x r).mp hr)
    refine ⟨?_, h.2⟩
    rw [hx, h.1]
  · rintro ⟨hx, hg⟩
    refine ⟨_, hx, ?_⟩
    exact ((forall₂_encode_iff writeRef RefGrammar _ rs).mpr ⟨rfl, hg⟩).imp
      fun x r hr => (readRefExact_eq_some x r).mpr hr

/-- A run key member: the original object and the existing `RunKey` characterization. -/
theorem runKeyMember_iff {v : V} {members : List (String × V)} (hv : v = .object members)
    (key : String) (run : RunKey) :
    memberRead members key readRunKey = some run ↔
      ∃ x, field? v key = some x ∧ RunKeyFields x run := by
  rw [readerMember_iff hv key readRunKey run]
  constructor
  · rintro ⟨x, hx, hr⟩
    exact ⟨x, hx, (readRunKey_eq_some x run).mp hr⟩
  · rintro ⟨x, hx, hr⟩
    exact ⟨x, hx, (readRunKey_eq_some x run).mpr hr⟩

/-! ## Queries -/

/-- Keys of each query variant, in canonical order; every variant has `id` and `kind`. -/
def queryKeys : QueryKind → List String
  | .counts => ["at", "id", "kind"]
  | .selectedComparison =>
      ["baseline", "baselineMetric", "candidate", "candidateMetric", "guard", "id", "kind",
        "reportedMetric"]
  | .slice => ["axis", "fixed", "id", "kind", "metric", "side"]
  | .coordinate => ["base", "decays", "id", "kind", "metric", "rates", "side"]
  | .matchedLoss =>
      ["baseline", "baselineCells", "candidate", "candidateCells", "id", "kind", "metric",
        "tolerance"]
  | .crossing => ["cell", "id", "kind", "metric", "side", "target"]
  | .normalization => ["batches", "decay", "id", "kind", "period", "side"]

theorem queryKeys_strict (k : QueryKind) : KeysStrict (queryKeys k) := by
  cases k <;> decide +kernel

def readCountsQuery (members : List (String × V)) : Option QueryVariant := do
  let request ← memberRead members "at" readAt
  some (.counts request)

def readSelectedComparisonQuery (members : List (String × V)) : Option QueryVariant := do
  let baseline ← memberRead members "baseline" readSideRecord
  let baselineMetric ← memberRead members "baselineMetric" readClassificationMetric
  let candidate ← memberRead members "candidate" readSideRecord
  let candidateMetric ← memberRead members "candidateMetric" readClassificationMetric
  let guard ← memberRead members "guard" readComparisonGuard
  let reportedMetric ← memberRead members "reportedMetric" readClassificationMetric
  some (.selectedComparison baseline candidate baselineMetric candidateMetric reportedMetric
    guard)

def readSliceQuery (members : List (String × V)) : Option QueryVariant := do
  let axis ← memberRead members "axis" readSliceAxis
  let fixed ← memberRead members "fixed" readN
  let metric ← memberRead members "metric" readClassificationMetric
  let side ← memberRead members "side" readSideRecord
  some (.slice side axis fixed metric)

def readCoordinateQuery (members : List (String × V)) : Option QueryVariant := do
  let base ← memberRead members "base" readCellRecord
  let decays ← memberRead members "decays" (readArray readN)
  let metric ← memberRead members "metric" readClassificationMetric
  let rates ← memberRead members "rates" (readArray readN)
  let side ← memberRead members "side" readSideRecord
  some (.coordinate side base rates decays metric)

def readMatchedLossQuery (members : List (String × V)) : Option QueryVariant := do
  let baseline ← memberRead members "baseline" readSideRecord
  let baselineCells ← memberRead members "baselineCells" (readArray readCellRecord)
  let candidate ← memberRead members "candidate" readSideRecord
  let candidateCells ← memberRead members "candidateCells" (readArray readCellRecord)
  let metric ← memberRead members "metric" readClassificationMetric
  let tolerance ← memberRead members "tolerance" readRationalRecord
  some (.matchedLoss baseline candidate baselineCells candidateCells metric tolerance)

def readCrossingQuery (members : List (String × V)) : Option QueryVariant := do
  let cell ← memberRead members "cell" readCellRecord
  let metric ← memberRead members "metric" readClassificationMetric
  let side ← memberRead members "side" readSideRecord
  let target ← memberRead members "target" readRationalRecord
  some (.crossing side cell metric target)

def readNormalizationQuery (members : List (String × V)) : Option QueryVariant := do
  let batches ← memberRead members "batches" readP
  let decay ← memberRead members "decay" readN
  let period ← memberRead members "period" readRationalRecord
  let side ← memberRead members "side" readSideRecord
  some (.normalization side decay batches period)

/-- The members of the variant selected by a tag. -/
def readQueryVariant : QueryKind → List (String × V) → Option QueryVariant
  | .counts => readCountsQuery
  | .selectedComparison => readSelectedComparisonQuery
  | .slice => readSliceQuery
  | .coordinate => readCoordinateQuery
  | .matchedLoss => readMatchedLossQuery
  | .crossing => readCrossingQuery
  | .normalization => readNormalizationQuery

/-- The structural reader of a version-2 `Query`. The tag selects the variant and its exact key
set; local validity is the separate `QueryValid`. -/
def readQueryRecord (v : V) : Option QueryRecord := do
  let kind ← (field? v "kind").bind readQueryKind
  let members ← closedObject (queryKeys kind) v
  let ident ← memberRead members "id" readID
  let body ← readQueryVariant kind members
  some ⟨ident, body⟩

/-! ### Each variant reader -/

theorem readCountsQuery_kind {members : List (String × V)} {body : QueryVariant}
    (h : readCountsQuery members = some body) : body.kind = .counts := by
  unfold readCountsQuery at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  rfl

theorem readSelectedComparisonQuery_kind {members : List (String × V)} {body : QueryVariant}
    (h : readSelectedComparisonQuery members = some body) : body.kind = .selectedComparison := by
  unfold readSelectedComparisonQuery at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  rfl

theorem readSliceQuery_kind {members : List (String × V)} {body : QueryVariant}
    (h : readSliceQuery members = some body) : body.kind = .slice := by
  unfold readSliceQuery at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  rfl

theorem readCoordinateQuery_kind {members : List (String × V)} {body : QueryVariant}
    (h : readCoordinateQuery members = some body) : body.kind = .coordinate := by
  unfold readCoordinateQuery at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  rfl

theorem readMatchedLossQuery_kind {members : List (String × V)} {body : QueryVariant}
    (h : readMatchedLossQuery members = some body) : body.kind = .matchedLoss := by
  unfold readMatchedLossQuery at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  rfl

theorem readCrossingQuery_kind {members : List (String × V)} {body : QueryVariant}
    (h : readCrossingQuery members = some body) : body.kind = .crossing := by
  unfold readCrossingQuery at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  rfl

theorem readNormalizationQuery_kind {members : List (String × V)} {body : QueryVariant}
    (h : readNormalizationQuery members = some body) : body.kind = .normalization := by
  unfold readNormalizationQuery at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  rfl

/-- A decoded variant is always the variant named by the tag that selected it. -/
theorem readQueryVariant_kind {k : QueryKind} {members : List (String × V)}
    {body : QueryVariant} (h : readQueryVariant k members = some body) : body.kind = k := by
  cases k with
  | counts => exact readCountsQuery_kind h
  | selectedComparison => exact readSelectedComparisonQuery_kind h
  | slice => exact readSliceQuery_kind h
  | coordinate => exact readCoordinateQuery_kind h
  | matchedLoss => exact readMatchedLossQuery_kind h
  | crossing => exact readCrossingQuery_kind h
  | normalization => exact readNormalizationQuery_kind h

theorem readCountsQuery_eq_some (members : List (String × V)) (request : At) :
    readCountsQuery members = some (.counts request) ↔
      memberRead members "at" readAt = some request := by
  constructor
  · intro h
    unfold readCountsQuery at h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact h0
  · intro h0
    simp only [readCountsQuery, Option.bind_eq_bind, h0, Option.bind_some]

theorem readSelectedComparisonQuery_eq_some (members : List (String × V))
    (baseline candidate : SideRecord)
    (baselineMetric candidateMetric reportedMetric : ClassificationMetric)
    (guard : ComparisonGuard) :
    readSelectedComparisonQuery members = some (.selectedComparison baseline candidate
        baselineMetric candidateMetric reportedMetric guard) ↔
      memberRead members "baseline" readSideRecord = some baseline ∧
      memberRead members "baselineMetric" readClassificationMetric = some baselineMetric ∧
      memberRead members "candidate" readSideRecord = some candidate ∧
      memberRead members "candidateMetric" readClassificationMetric = some candidateMetric ∧
      memberRead members "guard" readComparisonGuard = some guard ∧
      memberRead members "reportedMetric" readClassificationMetric = some reportedMetric := by
  constructor
  · intro h
    unfold readSelectedComparisonQuery at h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a4, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a5, h5, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [readSelectedComparisonQuery, Option.bind_eq_bind, h0, h1, h2, h3, h4, h5,
      Option.bind_some]

theorem readSliceQuery_eq_some (members : List (String × V)) (side : SideRecord)
    (axis : SliceAxis) (fixed : Nat) (metric : ClassificationMetric) :
    readSliceQuery members = some (.slice side axis fixed metric) ↔
      memberRead members "axis" readSliceAxis = some axis ∧
      memberRead members "fixed" readN = some fixed ∧
      memberRead members "metric" readClassificationMetric = some metric ∧
      memberRead members "side" readSideRecord = some side := by
  constructor
  · intro h
    unfold readSliceQuery at h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    simp only [readSliceQuery, Option.bind_eq_bind, h0, h1, h2, h3, Option.bind_some]

theorem readCoordinateQuery_eq_some (members : List (String × V)) (side : SideRecord)
    (base : CellRecord) (rates decays : List Nat) (metric : ClassificationMetric) :
    readCoordinateQuery members = some (.coordinate side base rates decays metric) ↔
      memberRead members "base" readCellRecord = some base ∧
      memberRead members "decays" (readArray readN) = some decays ∧
      memberRead members "metric" readClassificationMetric = some metric ∧
      memberRead members "rates" (readArray readN) = some rates ∧
      memberRead members "side" readSideRecord = some side := by
  constructor
  · intro h
    unfold readCoordinateQuery at h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a4, h4, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨h0, h1, h2, h3, h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    simp only [readCoordinateQuery, Option.bind_eq_bind, h0, h1, h2, h3, h4, Option.bind_some]

theorem readMatchedLossQuery_eq_some (members : List (String × V))
    (baseline candidate : SideRecord) (baselineCells candidateCells : List CellRecord)
    (metric : ClassificationMetric) (tolerance : RationalRecord) :
    readMatchedLossQuery members = some (.matchedLoss baseline candidate baselineCells
        candidateCells metric tolerance) ↔
      memberRead members "baseline" readSideRecord = some baseline ∧
      memberRead members "baselineCells" (readArray readCellRecord) = some baselineCells ∧
      memberRead members "candidate" readSideRecord = some candidate ∧
      memberRead members "candidateCells" (readArray readCellRecord) = some candidateCells ∧
      memberRead members "metric" readClassificationMetric = some metric ∧
      memberRead members "tolerance" readRationalRecord = some tolerance := by
  constructor
  · intro h
    unfold readMatchedLossQuery at h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a4, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a5, h5, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [readMatchedLossQuery, Option.bind_eq_bind, h0, h1, h2, h3, h4, h5,
      Option.bind_some]

theorem readCrossingQuery_eq_some (members : List (String × V)) (side : SideRecord)
    (cell : CellRecord) (metric : ClassificationMetric) (target : RationalRecord) :
    readCrossingQuery members = some (.crossing side cell metric target) ↔
      memberRead members "cell" readCellRecord = some cell ∧
      memberRead members "metric" readClassificationMetric = some metric ∧
      memberRead members "side" readSideRecord = some side ∧
      memberRead members "target" readRationalRecord = some target := by
  constructor
  · intro h
    unfold readCrossingQuery at h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    simp only [readCrossingQuery, Option.bind_eq_bind, h0, h1, h2, h3, Option.bind_some]

theorem readNormalizationQuery_eq_some (members : List (String × V)) (side : SideRecord)
    (decay batches : Nat) (period : RationalRecord) :
    readNormalizationQuery members = some (.normalization side decay batches period) ↔
      memberRead members "batches" readP = some batches ∧
      memberRead members "decay" readN = some decay ∧
      memberRead members "period" readRationalRecord = some period ∧
      memberRead members "side" readSideRecord = some side := by
  constructor
  · intro h
    unfold readNormalizationQuery at h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    simp only [readNormalizationQuery, Option.bind_eq_bind, h0, h1, h2, h3, Option.bind_some]

/-! ### Field characterizations -/

/-- Every member of each variant, read by its member reader. -/
def QueryVariantFields (members : List (String × V)) : QueryVariant → Prop
  | .counts request => memberRead members "at" readAt = some request
  | .selectedComparison baseline candidate baselineMetric candidateMetric reportedMetric guard =>
      memberRead members "baseline" readSideRecord = some baseline ∧
      memberRead members "baselineMetric" readClassificationMetric = some baselineMetric ∧
      memberRead members "candidate" readSideRecord = some candidate ∧
      memberRead members "candidateMetric" readClassificationMetric = some candidateMetric ∧
      memberRead members "guard" readComparisonGuard = some guard ∧
      memberRead members "reportedMetric" readClassificationMetric = some reportedMetric
  | .slice side axis fixed metric =>
      memberRead members "axis" readSliceAxis = some axis ∧
      memberRead members "fixed" readN = some fixed ∧
      memberRead members "metric" readClassificationMetric = some metric ∧
      memberRead members "side" readSideRecord = some side
  | .coordinate side base rates decays metric =>
      memberRead members "base" readCellRecord = some base ∧
      memberRead members "decays" (readArray readN) = some decays ∧
      memberRead members "metric" readClassificationMetric = some metric ∧
      memberRead members "rates" (readArray readN) = some rates ∧
      memberRead members "side" readSideRecord = some side
  | .matchedLoss baseline candidate baselineCells candidateCells metric tolerance =>
      memberRead members "baseline" readSideRecord = some baseline ∧
      memberRead members "baselineCells" (readArray readCellRecord) = some baselineCells ∧
      memberRead members "candidate" readSideRecord = some candidate ∧
      memberRead members "candidateCells" (readArray readCellRecord) = some candidateCells ∧
      memberRead members "metric" readClassificationMetric = some metric ∧
      memberRead members "tolerance" readRationalRecord = some tolerance
  | .crossing side cell metric target =>
      memberRead members "cell" readCellRecord = some cell ∧
      memberRead members "metric" readClassificationMetric = some metric ∧
      memberRead members "side" readSideRecord = some side ∧
      memberRead members "target" readRationalRecord = some target
  | .normalization side decay batches period =>
      memberRead members "batches" readP = some batches ∧
      memberRead members "decay" readN = some decay ∧
      memberRead members "period" readRationalRecord = some period ∧
      memberRead members "side" readSideRecord = some side

theorem readQueryVariant_eq_some (members : List (String × V)) (body : QueryVariant) :
    readQueryVariant body.kind members = some body ↔ QueryVariantFields members body := by
  cases body with
  | counts request => exact readCountsQuery_eq_some members request
  | selectedComparison b c bm cm rm g =>
      exact readSelectedComparisonQuery_eq_some members b c bm cm rm g
  | slice side axis fixed metric => exact readSliceQuery_eq_some members side axis fixed metric
  | coordinate side base rates decays metric =>
      exact readCoordinateQuery_eq_some members side base rates decays metric
  | matchedLoss b c bc cc metric tolerance =>
      exact readMatchedLossQuery_eq_some members b c bc cc metric tolerance
  | crossing side cell metric target =>
      exact readCrossingQuery_eq_some members side cell metric target
  | normalization side decay batches period =>
      exact readNormalizationQuery_eq_some members side decay batches period

/-- Every member of a `Query`: the tagged variant's exact key set, the tag, the identifier and
every variant member. -/
def QueryFields (v : V) (q : QueryRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = queryKeys q.body.kind ∧
    canonical v = true ∧
    field? v "kind" = some (.string (queryKindText q.body.kind)) ∧
    memberRead members "id" readID = some q.id ∧
    QueryVariantFields members q.body

theorem readQueryRecord_eq_some (v : V) (q : QueryRecord) :
    readQueryRecord v = some q ↔ QueryFields v q := by
  constructor
  · intro h
    unfold readQueryRecord at h
    obtain ⟨kind, hkind, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨members, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ident, hid, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨body, hbody, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    have hk := readQueryVariant_kind hbody
    subst hk
    obtain ⟨hv, hkeys, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    obtain ⟨child, hchild, hread⟩ := Option.bind_eq_some_iff.mp hkind
    exact ⟨members, hv, hkeys, hc,
      hchild.trans (congrArg some ((readQueryKind_eq_some _ _).mp hread)), hid,
      (readQueryVariant_eq_some members body).mp hbody⟩
  · rintro ⟨members, hv, hkeys, hc, hkind, hid, hbody⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hkeys, hc⟩
    unfold readQueryRecord
    refine Option.bind_eq_some_iff.mpr ⟨q.body.kind,
      Option.bind_eq_some_iff.mpr ⟨_, hkind, (readQueryKind_eq_some _ _).mpr rfl⟩, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨q.id, hid, ?_⟩
    refine Option.bind_eq_some_iff.mpr
      ⟨q.body, (readQueryVariant_eq_some members q.body).mpr hbody, ?_⟩
    rfl

/-- The original syntax of each variant's members: sides, cells and `At` values are the
canonical encodings of the decoded records; metric, guard and axis are their tag texts; cell
lists are the arrays of encoded cells in order; natural-number texts correspond position by
position; every `Q` keeps both components. -/
def QueryVariantSyntax (v : V) : QueryVariant → Prop
  | .counts request => field? v "at" = some (writeAt request) ∧ AtGrammar request
  | .selectedComparison baseline candidate baselineMetric candidateMetric reportedMetric guard =>
      (field? v "baseline" = some (writeSideRecord baseline) ∧ SideGrammar baseline) ∧
      field? v "baselineMetric" = some (.string (classificationMetricText baselineMetric)) ∧
      (field? v "candidate" = some (writeSideRecord candidate) ∧ SideGrammar candidate) ∧
      field? v "candidateMetric" = some (.string (classificationMetricText candidateMetric)) ∧
      field? v "guard" = some (.string (guardText guard)) ∧
      field? v "reportedMetric" = some (.string (classificationMetricText reportedMetric))
  | .slice side axis fixed metric =>
      field? v "axis" = some (.string (sliceAxisText axis)) ∧
      (∃ s, field? v "fixed" = some (.string s) ∧ NatText s ∧ decimalValue s = fixed) ∧
      field? v "metric" = some (.string (classificationMetricText metric)) ∧
      (field? v "side" = some (writeSideRecord side) ∧ SideGrammar side)
  | .coordinate side base rates decays metric =>
      field? v "base" = some (writeCellRecord base) ∧
      (∃ xs, field? v "decays" = some (.array xs) ∧
        List.Forall₂ (fun (x : V) (n : Nat) => ∃ s, x = .string s ∧ NatText s ∧
          decimalValue s = n) xs decays) ∧
      field? v "metric" = some (.string (classificationMetricText metric)) ∧
      (∃ xs, field? v "rates" = some (.array xs) ∧
        List.Forall₂ (fun (x : V) (n : Nat) => ∃ s, x = .string s ∧ NatText s ∧
          decimalValue s = n) xs rates) ∧
      (field? v "side" = some (writeSideRecord side) ∧ SideGrammar side)
  | .matchedLoss baseline candidate baselineCells candidateCells metric tolerance =>
      (field? v "baseline" = some (writeSideRecord baseline) ∧ SideGrammar baseline) ∧
      field? v "baselineCells" = some (.array (baselineCells.map writeCellRecord)) ∧
      (field? v "candidate" = some (writeSideRecord candidate) ∧ SideGrammar candidate) ∧
      field? v "candidateCells" = some (.array (candidateCells.map writeCellRecord)) ∧
      field? v "metric" = some (.string (classificationMetricText metric)) ∧
      (∃ x, field? v "tolerance" = some x ∧ RationalFields x tolerance ∧ tolerance.Valid)
  | .crossing side cell metric target =>
      field? v "cell" = some (writeCellRecord cell) ∧
      field? v "metric" = some (.string (classificationMetricText metric)) ∧
      (field? v "side" = some (writeSideRecord side) ∧ SideGrammar side) ∧
      (∃ x, field? v "target" = some x ∧ RationalFields x target ∧ target.Valid)
  | .normalization side decay batches period =>
      ((∃ s, field? v "batches" = some (.string s) ∧ NatText s ∧ decimalValue s = batches) ∧
        0 < batches) ∧
      (∃ s, field? v "decay" = some (.string s) ∧ NatText s ∧ decimalValue s = decay) ∧
      (∃ x, field? v "period" = some x ∧ RationalFields x period ∧ period.Valid) ∧
      (field? v "side" = some (writeSideRecord side) ∧ SideGrammar side)

theorem queryVariantFields_iff_syntax {v : V} {members : List (String × V)}
    (hv : v = .object members) (body : QueryVariant) :
    QueryVariantFields members body ↔ QueryVariantSyntax v body := by
  cases body with
  | counts request => exact atMember_iff hv _ request
  | selectedComparison b c bm cm rm g =>
      exact and_congr (sideMember_iff hv _ b) (and_congr (metricMember_iff hv _ bm)
        (and_congr (sideMember_iff hv _ c) (and_congr (metricMember_iff hv _ cm)
          (and_congr (guardMember_iff hv _ g) (metricMember_iff hv _ rm)))))
  | slice side axis fixed metric =>
      exact and_congr (axisMember_iff hv _ axis) (and_congr (natMember_iff hv _ fixed)
        (and_congr (metricMember_iff hv _ metric) (sideMember_iff hv _ side)))
  | coordinate side base rates decays metric =>
      exact and_congr (cellMember_iff hv _ base) (and_congr (naturalsMember_iff hv _ decays)
        (and_congr (metricMember_iff hv _ metric) (and_congr (naturalsMember_iff hv _ rates)
          (sideMember_iff hv _ side))))
  | matchedLoss b c bc cc metric tolerance =>
      exact and_congr (sideMember_iff hv _ b) (and_congr (cellsMember_iff hv _ bc)
        (and_congr (sideMember_iff hv _ c) (and_congr (cellsMember_iff hv _ cc)
          (and_congr (metricMember_iff hv _ metric) (rationalMember_iff hv _ tolerance)))))
  | crossing side cell metric target =>
      exact and_congr (cellMember_iff hv _ cell) (and_congr (metricMember_iff hv _ metric)
        (and_congr (sideMember_iff hv _ side) (rationalMember_iff hv _ target)))
  | normalization side decay batches period =>
      exact and_congr (positiveMember_iff hv _ batches) (and_congr (natMember_iff hv _ decay)
        (and_congr (rationalMember_iff hv _ period) (sideMember_iff hv _ side)))

/-- Member-by-member characterization of a successful `Query` read in terms of the original
syntax. -/
theorem readQueryRecord_iff_syntax (v : V) (q : QueryRecord) :
    readQueryRecord v = some q ↔
      (∃ members, v = .object members ∧ members.map Prod.fst = queryKeys q.body.kind) ∧
      canonical v = true ∧
      field? v "kind" = some (.string (queryKindText q.body.kind)) ∧
      (field? v "id" = some (.string q.id) ∧ IDText q.id) ∧
      QueryVariantSyntax v q.body := by
  rw [readQueryRecord_eq_some]
  constructor
  · rintro ⟨members, hv, hkeys, hc, hkind, hid, hbody⟩
    exact ⟨⟨members, hv, hkeys⟩, hc, hkind, (idMember_iff hv _ _).mp hid,
      (queryVariantFields_iff_syntax hv q.body).mp hbody⟩
  · rintro ⟨⟨members, hv, hkeys⟩, hc, hkind, hid, hbody⟩
    exact ⟨members, hv, hkeys, hc, hkind, (idMember_iff hv _ _).mpr hid,
      (queryVariantFields_iff_syntax hv q.body).mpr hbody⟩

/-- An unknown, missing or non-string tag rejects. -/
theorem readQueryRecord_rejects_tag {v : V} (h : (field? v "kind").bind readQueryKind = none) :
    readQueryRecord v = none := by
  simp only [readQueryRecord, Option.bind_eq_bind, h, Option.bind_none]

/-- Keys other than exactly those of the tagged variant reject. This includes a missing, extra,
repeated or misordered member and the members of another variant. -/
theorem readQueryRecord_rejects_keys {members : List (String × V)} {k : QueryKind}
    (hk : field? (.object members) "kind" = some (.string (queryKindText k)))
    (hkeys : members.map Prod.fst ≠ queryKeys k) :
    readQueryRecord (.object members) = none := by
  cases h : readQueryRecord (.object members) with
  | none => rfl
  | some q =>
      exfalso
      obtain ⟨ms, hv, hk', _, hkind, _⟩ := (readQueryRecord_eq_some _ q).mp h
      cases hv
      have ht : queryKindText q.body.kind = queryKindText k :=
        Value.string.inj (Option.some.inj (hkind.symm.trans hk))
      rw [queryKindText_injective ht] at hk'
      exact hkeys hk'

/-! ## Report requests -/

/-- Keys of each report variant, in canonical order; every variant has `id` and `kind`. -/
def reportKeys : ReportKind → List String
  | .grid => ["experiment", "id", "kind"]
  | .loss => ["at", "id", "kind"]
  | .chronology => ["id", "kind", "run"]
  | .scoreBatch => ["at", "batch", "id", "kind"]

theorem reportKeys_strict (k : ReportKind) : KeysStrict (reportKeys k) := by
  cases k <;> decide +kernel

def readGridReport (members : List (String × V)) : Option ReportVariant := do
  let experiment ← memberRead members "experiment" readID
  some (.grid experiment)

def readLossReport (members : List (String × V)) : Option ReportVariant := do
  let request ← memberRead members "at" readAt
  some (.loss request)

def readChronologyReport (members : List (String × V)) : Option ReportVariant := do
  let run ← memberRead members "run" readRunKey
  some (.chronology run)

def readScoreBatchReport (members : List (String × V)) : Option ReportVariant := do
  let request ← memberRead members "at" readAt
  let batch ← memberRead members "batch" readN
  some (.scoreBatch request batch)

/-- The members of the variant selected by a tag. -/
def readReportVariant : ReportKind → List (String × V) → Option ReportVariant
  | .grid => readGridReport
  | .loss => readLossReport
  | .chronology => readChronologyReport
  | .scoreBatch => readScoreBatchReport

/-- The structural reader of a version-2 `ReportRequest`. Capture indices and `batch` are only
`N` here; their ranges are supplied by Observed. -/
def readReportRequest (v : V) : Option ReportRequest := do
  let kind ← (field? v "kind").bind readReportKind
  let members ← closedObject (reportKeys kind) v
  let ident ← memberRead members "id" readID
  let body ← readReportVariant kind members
  some ⟨ident, body⟩

theorem readGridReport_kind {members : List (String × V)} {body : ReportVariant}
    (h : readGridReport members = some body) : body.kind = .grid := by
  unfold readGridReport at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  rfl

theorem readLossReport_kind {members : List (String × V)} {body : ReportVariant}
    (h : readLossReport members = some body) : body.kind = .loss := by
  unfold readLossReport at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  rfl

theorem readChronologyReport_kind {members : List (String × V)} {body : ReportVariant}
    (h : readChronologyReport members = some body) : body.kind = .chronology := by
  unfold readChronologyReport at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  rfl

theorem readScoreBatchReport_kind {members : List (String × V)} {body : ReportVariant}
    (h : readScoreBatchReport members = some body) : body.kind = .scoreBatch := by
  unfold readScoreBatchReport at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  rfl

/-- A decoded variant is always the variant named by the tag that selected it. -/
theorem readReportVariant_kind {k : ReportKind} {members : List (String × V)}
    {body : ReportVariant} (h : readReportVariant k members = some body) : body.kind = k := by
  cases k with
  | grid => exact readGridReport_kind h
  | loss => exact readLossReport_kind h
  | chronology => exact readChronologyReport_kind h
  | scoreBatch => exact readScoreBatchReport_kind h

theorem readGridReport_eq_some (members : List (String × V)) (experiment : String) :
    readGridReport members = some (.grid experiment) ↔
      memberRead members "experiment" readID = some experiment := by
  constructor
  · intro h
    unfold readGridReport at h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact h0
  · intro h0
    simp only [readGridReport, Option.bind_eq_bind, h0, Option.bind_some]

theorem readLossReport_eq_some (members : List (String × V)) (request : At) :
    readLossReport members = some (.loss request) ↔
      memberRead members "at" readAt = some request := by
  constructor
  · intro h
    unfold readLossReport at h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact h0
  · intro h0
    simp only [readLossReport, Option.bind_eq_bind, h0, Option.bind_some]

theorem readChronologyReport_eq_some (members : List (String × V)) (run : RunKey) :
    readChronologyReport members = some (.chronology run) ↔
      memberRead members "run" readRunKey = some run := by
  constructor
  · intro h
    unfold readChronologyReport at h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact h0
  · intro h0
    simp only [readChronologyReport, Option.bind_eq_bind, h0, Option.bind_some]

theorem readScoreBatchReport_eq_some (members : List (String × V)) (request : At)
    (batch : Nat) :
    readScoreBatchReport members = some (.scoreBatch request batch) ↔
      memberRead members "at" readAt = some request ∧
      memberRead members "batch" readN = some batch := by
  constructor
  · intro h
    unfold readScoreBatchReport at h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    simp only [readScoreBatchReport, Option.bind_eq_bind, h0, h1, Option.bind_some]

/-- Every member of each report variant, read by its member reader. -/
def ReportVariantFields (members : List (String × V)) : ReportVariant → Prop
  | .grid experiment => memberRead members "experiment" readID = some experiment
  | .loss request => memberRead members "at" readAt = some request
  | .chronology run => memberRead members "run" readRunKey = some run
  | .scoreBatch request batch =>
      memberRead members "at" readAt = some request ∧ memberRead members "batch" readN = some batch

theorem readReportVariant_eq_some (members : List (String × V)) (body : ReportVariant) :
    readReportVariant body.kind members = some body ↔ ReportVariantFields members body := by
  cases body with
  | grid experiment => exact readGridReport_eq_some members experiment
  | loss request => exact readLossReport_eq_some members request
  | chronology run => exact readChronologyReport_eq_some members run
  | scoreBatch request batch => exact readScoreBatchReport_eq_some members request batch

/-- Every member of a `ReportRequest`. -/
def ReportFields (v : V) (r : ReportRequest) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = reportKeys r.body.kind ∧
    canonical v = true ∧
    field? v "kind" = some (.string (reportKindText r.body.kind)) ∧
    memberRead members "id" readID = some r.id ∧
    ReportVariantFields members r.body

theorem readReportRequest_eq_some (v : V) (r : ReportRequest) :
    readReportRequest v = some r ↔ ReportFields v r := by
  constructor
  · intro h
    unfold readReportRequest at h
    obtain ⟨kind, hkind, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨members, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ident, hid, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨body, hbody, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    have hk := readReportVariant_kind hbody
    subst hk
    obtain ⟨hv, hkeys, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    obtain ⟨child, hchild, hread⟩ := Option.bind_eq_some_iff.mp hkind
    exact ⟨members, hv, hkeys, hc,
      hchild.trans (congrArg some ((readReportKind_eq_some _ _).mp hread)), hid,
      (readReportVariant_eq_some members body).mp hbody⟩
  · rintro ⟨members, hv, hkeys, hc, hkind, hid, hbody⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hkeys, hc⟩
    unfold readReportRequest
    refine Option.bind_eq_some_iff.mpr ⟨r.body.kind,
      Option.bind_eq_some_iff.mpr ⟨_, hkind, (readReportKind_eq_some _ _).mpr rfl⟩, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨members, hm, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨r.id, hid, ?_⟩
    refine Option.bind_eq_some_iff.mpr
      ⟨r.body, (readReportVariant_eq_some members r.body).mpr hbody, ?_⟩
    rfl

/-- The original syntax of each report variant's members. A chronology request is
characterized by the existing `RunKey` reader. -/
def ReportVariantSyntax (v : V) : ReportVariant → Prop
  | .grid experiment => field? v "experiment" = some (.string experiment) ∧ IDText experiment
  | .loss request => field? v "at" = some (writeAt request) ∧ AtGrammar request
  | .chronology run => ∃ x, field? v "run" = some x ∧ RunKeyFields x run
  | .scoreBatch request batch =>
      (field? v "at" = some (writeAt request) ∧ AtGrammar request) ∧
      (∃ s, field? v "batch" = some (.string s) ∧ NatText s ∧ decimalValue s = batch)

theorem reportVariantFields_iff_syntax {v : V} {members : List (String × V)}
    (hv : v = .object members) (body : ReportVariant) :
    ReportVariantFields members body ↔ ReportVariantSyntax v body := by
  cases body with
  | grid experiment => exact idMember_iff hv _ experiment
  | loss request => exact atMember_iff hv _ request
  | chronology run => exact runKeyMember_iff hv _ run
  | scoreBatch request batch =>
      exact and_congr (atMember_iff hv _ request) (natMember_iff hv _ batch)

/-- Member-by-member characterization of a successful `ReportRequest` read in terms of the
original syntax. -/
theorem readReportRequest_iff_syntax (v : V) (r : ReportRequest) :
    readReportRequest v = some r ↔
      (∃ members, v = .object members ∧ members.map Prod.fst = reportKeys r.body.kind) ∧
      canonical v = true ∧
      field? v "kind" = some (.string (reportKindText r.body.kind)) ∧
      (field? v "id" = some (.string r.id) ∧ IDText r.id) ∧
      ReportVariantSyntax v r.body := by
  rw [readReportRequest_eq_some]
  constructor
  · rintro ⟨members, hv, hkeys, hc, hkind, hid, hbody⟩
    exact ⟨⟨members, hv, hkeys⟩, hc, hkind, (idMember_iff hv _ _).mp hid,
      (reportVariantFields_iff_syntax hv r.body).mp hbody⟩
  · rintro ⟨⟨members, hv, hkeys⟩, hc, hkind, hid, hbody⟩
    exact ⟨members, hv, hkeys, hc, hkind, (idMember_iff hv _ _).mpr hid,
      (reportVariantFields_iff_syntax hv r.body).mpr hbody⟩

/-- An unknown, missing or non-string tag rejects. -/
theorem readReportRequest_rejects_tag {v : V}
    (h : (field? v "kind").bind readReportKind = none) : readReportRequest v = none := by
  simp only [readReportRequest, Option.bind_eq_bind, h, Option.bind_none]

/-- Keys other than exactly those of the tagged variant reject. -/
theorem readReportRequest_rejects_keys {members : List (String × V)} {k : ReportKind}
    (hk : field? (.object members) "kind" = some (.string (reportKindText k)))
    (hkeys : members.map Prod.fst ≠ reportKeys k) :
    readReportRequest (.object members) = none := by
  cases h : readReportRequest (.object members) with
  | none => rfl
  | some r =>
      exfalso
      obtain ⟨ms, hv, hk', _, hkind, _⟩ := (readReportRequest_eq_some _ r).mp h
      cases hv
      have ht : reportKindText r.body.kind = reportKindText k :=
        Value.string.inj (Option.some.inj (hkind.symm.trans hk))
      rw [reportKindText_injective ht] at hk'
      exact hkeys hk'

/-! ## Obligations -/

/-- `Obligation` keys in canonical order. -/
def obligationKeys : List String := ["census", "reason", "refs"]

theorem obligationKeys_strict : KeysStrict obligationKeys := by decide +kernel

/-- The structural reader of a version-2 `Obligation`. The census range and the order of the
references are the separate `ObligationValid`. -/
def readObligationRecord (v : V) : Option ObligationRecord := do
  let members ← closedObject obligationKeys v
  let census ← memberRead members "census" readN
  let reason ← memberRead members "reason" readObligationReason
  let refs ← memberRead members "refs" (readArray readRefExact)
  some ⟨census, reason, refs⟩

def ObligationFields (v : V) (o : ObligationRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = obligationKeys ∧
    canonical v = true ∧
    memberRead members "census" readN = some o.census ∧
    memberRead members "reason" readObligationReason = some o.reason ∧
    memberRead members "refs" (readArray readRefExact) = some o.refs

theorem readObligationRecord_eq_some (v : V) (o : ObligationRecord) :
    readObligationRecord v = some o ↔ ObligationFields v o := by
  constructor
  · intro h
    unfold readObligationRecord at h
    obtain ⟨members, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h0, h1, h2⟩
  · rintro ⟨members, hv, hk, hc, h0, h1, h2⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    simp only [readObligationRecord, Option.bind_eq_bind, hm, Option.bind_some, h0, h1, h2]

/-- Member-by-member characterization in terms of the original syntax: the census text, the
reason tag, and the references as the array of their canonical encodings in order. -/
theorem readObligationRecord_iff_members (v : V) (o : ObligationRecord) :
    readObligationRecord v = some o ↔
      (∃ members, v = .object members ∧ members.map Prod.fst = obligationKeys) ∧
      canonical v = true ∧
      (∃ s, field? v "census" = some (.string s) ∧ NatText s ∧ decimalValue s = o.census) ∧
      field? v "reason" = some (.string (obligationReasonText o.reason)) ∧
      (field? v "refs" = some (.array (o.refs.map writeRef)) ∧ ∀ r ∈ o.refs, RefGrammar r) := by
  rw [readObligationRecord_eq_some]
  constructor
  · rintro ⟨members, hv, hk, hc, h0, h1, h2⟩
    exact ⟨⟨members, hv, hk⟩, hc, (natMember_iff hv _ _).mp h0, (reasonMember_iff hv _ _).mp h1,
      (refsMember_iff hv _ _).mp h2⟩
  · rintro ⟨⟨members, hv, hk⟩, hc, h0, h1, h2⟩
    exact ⟨members, hv, hk, hc, (natMember_iff hv _ _).mpr h0, (reasonMember_iff hv _ _).mpr h1,
      (refsMember_iff hv _ _).mpr h2⟩

/-- Canonical `Obligation` syntax. -/
def writeObligationRecord (o : ObligationRecord) : V :=
  .object [("census", writeN o.census), ("reason", .string (obligationReasonText o.reason)),
    ("refs", .array (o.refs.map writeRef))]

theorem canonical_refsArray (rs : List Ref) : canonical (.array (rs.map writeRef)) = true := by
  rw [canonical_array_iff]
  intro x hx
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
  exact canonical_writeRef r

theorem canonical_writeObligationRecord (o : ObligationRecord) :
    canonical (writeObligationRecord o) = true := by
  rw [writeObligationRecord]
  refine canonical_object_of ?_ ?_
  · exact obligationKeys_strict
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact canonical_writeN _
    · simp [canonical]
    · exact canonical_refsArray o.refs

theorem field_writeObligationRecord (o : ObligationRecord) :
    field? (writeObligationRecord o) "census" = some (writeN o.census) ∧
    field? (writeObligationRecord o) "reason" =
      some (.string (obligationReasonText o.reason)) ∧
    field? (writeObligationRecord o) "refs" = some (.array (o.refs.map writeRef)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [writeObligationRecord, field?, members?, lookupMember]

/-- Non-vacuity: the canonical encoding of every Obligation with grammatical references is
accepted and decodes to that record, for every census, reason and reference list. -/
theorem readObligationRecord_write (o : ObligationRecord) (h : ∀ r ∈ o.refs, RefGrammar r) :
    readObligationRecord (writeObligationRecord o) = some o := by
  obtain ⟨f1, f2, f3⟩ := field_writeObligationRecord o
  apply (readObligationRecord_iff_members _ _).mpr
  exact ⟨⟨_, rfl, rfl⟩, canonical_writeObligationRecord o,
    ⟨String.ofList (natChars o.census), f1, natText_natChars _, decimalValue_natChars _⟩,
    f2, ⟨f3, h⟩⟩

theorem readObligationRecord_write_iff (o : ObligationRecord) :
    readObligationRecord (writeObligationRecord o) = some o ↔ ∀ r ∈ o.refs, RefGrammar r :=
  ⟨fun h => ((readObligationRecord_iff_members _ _).mp h).2.2.2.2.2,
    readObligationRecord_write o⟩

/-! ## Collections -/

/-- The `queries` array: every position is read in place. -/
def readQueryRecords (v : V) : Option (List QueryRecord) := readArray readQueryRecord v

/-- The `reports` array: every position is read in place. -/
def readReportRequests (v : V) : Option (List ReportRequest) := readArray readReportRequest v

/-- The `unresolved` array: every position is read in place. -/
def readObligationRecords (v : V) : Option (List ObligationRecord) :=
  readArray readObligationRecord v

/-! ## Local validity (separate from structural reading) -/

/-- A cell list in strictly increasing (rate, decay) order: sorted, without duplicates. -/
def CellsStrict (cs : List CellRecord) : Prop :=
  cs.Pairwise (fun a b => a.rate < b.rate ∨ (a.rate = b.rate ∧ a.decay < b.decay))

instance (cs : List CellRecord) : Decidable (CellsStrict cs) := by
  unfold CellsStrict
  infer_instance

theorem cellsStrict_nodup {cs : List CellRecord} (h : CellsStrict cs) : cs.Nodup := by
  rw [List.Nodup]
  refine h.imp ?_
  intro a b hab he
  subst he
  rcases hab with h1 | ⟨_, h2⟩
  · exact (Nat.lt_irrefl _) h1
  · exact (Nat.lt_irrefl _) h2

/-- Local consistency of a query variant. Coordinate subsets and cell lists are set arrays:
distinct members in increasing order. The matched-loss tolerance is nonnegative and the
normalization period positive. No other variant has a local relation. -/
def QueryVariantValid : QueryVariant → Prop
  | .counts _ => True
  | .selectedComparison .. => True
  | .slice .. => True
  | .coordinate _ _ rates decays _ => rates.Pairwise (· < ·) ∧ decays.Pairwise (· < ·)
  | .matchedLoss _ _ baselineCells candidateCells _ tolerance =>
      CellsStrict baselineCells ∧ CellsStrict candidateCells ∧ 0 ≤ tolerance.value
  | .crossing .. => True
  | .normalization _ _ _ period => 0 < period.value

instance (body : QueryVariant) : Decidable (QueryVariantValid body) := by
  cases body <;> unfold QueryVariantValid <;> infer_instance

def QueryValid (q : QueryRecord) : Prop := QueryVariantValid q.body

instance (q : QueryRecord) : Decidable (QueryValid q) := by
  unfold QueryValid
  infer_instance

/-- The structural read followed by the local check. Nothing is repaired. -/
def readValidQueryRecord (v : V) : Option QueryRecord := keep QueryValid (readQueryRecord v)

theorem readValidQueryRecord_eq_some (v : V) (q : QueryRecord) :
    readValidQueryRecord v = some q ↔ readQueryRecord v = some q ∧ QueryValid q :=
  keep_eq_some QueryValid (readQueryRecord v) q

/-- Local consistency of an Obligation: census in 11..20 and references strictly increasing by
ID. -/
def ObligationValid (o : ObligationRecord) : Prop :=
  11 ≤ o.census ∧ o.census ≤ 20 ∧ KeysStrict (o.refs.map Ref.id)

instance (o : ObligationRecord) : Decidable (ObligationValid o) := by
  unfold ObligationValid
  infer_instance

def readValidObligationRecord (v : V) : Option ObligationRecord :=
  keep ObligationValid (readObligationRecord v)

theorem readValidObligationRecord_eq_some (v : V) (o : ObligationRecord) :
    readValidObligationRecord v = some o ↔
      readObligationRecord v = some o ∧ ObligationValid o :=
  keep_eq_some ObligationValid (readObligationRecord v) o

/-- Strictly increasing text in Unicode scalar order has no repeated member. -/
theorem keysStrict_nodup {ks : List String} (h : KeysStrict ks) : ks.Nodup := by
  unfold KeysStrict at h
  rw [List.Nodup]
  refine h.imp ?_
  intro a b hab he
  rw [he, scalarLess_irrefl] at hab
  cases hab

/-! ## Collection orders -/

/-- Query identifiers strictly increase: ID-sorted and ID-unique. -/
def QueryIdsStrict (qs : List QueryRecord) : Prop := KeysStrict (qs.map QueryRecord.id)

instance (qs : List QueryRecord) : Decidable (QueryIdsStrict qs) := by
  unfold QueryIdsStrict
  infer_instance

/-- Report identifiers strictly increase, independently of query identifiers. -/
def ReportIdsStrict (rs : List ReportRequest) : Prop := KeysStrict (rs.map ReportRequest.id)

instance (rs : List ReportRequest) : Decidable (ReportIdsStrict rs) := by
  unfold ReportIdsStrict
  infer_instance

/-- The (census, reason) order of Obligations: census numerically, then the reason tag text in
Unicode scalar order. -/
def obligationLess (a b : ObligationRecord) : Prop :=
  a.census < b.census ∨
    (a.census = b.census ∧
      scalarLess (obligationReasonText a.reason).toList (obligationReasonText b.reason).toList =
        true)

instance (a b : ObligationRecord) : Decidable (obligationLess a b) := by
  unfold obligationLess
  infer_instance

/-- Obligations sorted by (census, reason) without a repeated pair. -/
def ObligationsStrict (os : List ObligationRecord) : Prop := os.Pairwise obligationLess

instance (os : List ObligationRecord) : Decidable (ObligationsStrict os) := by
  unfold ObligationsStrict
  infer_instance

theorem obligationsStrict_nodup {os : List ObligationRecord} (h : ObligationsStrict os) :
    (os.map fun o => (o.census, o.reason)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine h.imp ?_
  intro a b hab he
  simp only [Prod.mk.injEq] at he
  obtain ⟨hc, hr⟩ := he
  rcases hab with h1 | ⟨_, h2⟩
  · rw [hc] at h1
    exact (Nat.lt_irrefl _) h1
  · rw [hr, scalarLess_irrefl] at h2
    cases h2

end AdamW.EmpiricalV2.Decode
