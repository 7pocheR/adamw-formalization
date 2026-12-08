import AdamW.EmpiricalV2QueryDecode

/-!
# Checks of the `Query`, `ReportRequest` and `Obligation` readers

Kernel-checked evaluations on explicit syntax values, and instances of the general theorems. The
counts query and the grid, loss and chronology reports are transcribed member by member from
`queries[0]` and `reports` of `spec/empirical/v2/example-expected.json`. All inputs are synthetic
declarations: none is a measurement, and decoding a query does not perform it.

* Nested `At`: the wire side, cell, checkpoint and capture map to the existing flat `At`, shown
  with distinct values.
* Every Query variant, every guard, both axes, every ReportRequest variant and every Obligation
  reason decode to independently written typed records.
* Rejections: unknown, missing and non-string tags; missing, extra, repeated and misordered
  members; members of another variant; invalid identifiers, counts, tags, rationals and nested
  records.
* Local validity is separate: unsorted or repeated coordinate subsets and cell lists, a negative
  tolerance, a nonpositive period, a census outside 11..20 and unsorted or repeated references are
  decoded, then rejected. Empty subsets and cell lists are retained.
* Collection orders of queries, reports and obligations.
-/

namespace AdamW.EmpiricalV2.QueryDecodeChecks

open EmpiricalWire Decode

/-! ## Syntax builders -/

/-- A `Q` object, members in canonical key order. -/
def q (num den : String) : V := .object [("den", .string den), ("num", .string num)]

def naturals (texts : List String) : V := .array (texts.map Value.string)

/-- Replaces the value of one member; all other members keep their values and order. -/
def setMember (key : String) (value : V) : V → V
  | .object members => .object (members.map fun p => if p.1 = key then (key, value) else p)
  | v => v

def dropMember (key : String) : V → V
  | .object members => .object (members.filter fun p => p.1 != key)
  | v => v

def appendMember (key : String) (value : V) : V → V
  | .object members => .object (members ++ [(key, value)])
  | v => v

/-- Repeats one member in place: the key then occurs twice with the same value. -/
def duplicateMember (key : String) : V → V
  | .object members => .object (members.flatMap fun p => if p.1 = key then [p, p] else [p])
  | v => v

def swapFirstTwo : V → V
  | .object (a :: b :: rest) => .object (b :: a :: rest)
  | v => v

def sideV (experiment seed : String) : V :=
  .object [("experiment", .string experiment), ("seed", .string seed)]

def cellV (rate decay : String) : V := .object [("decay", .string decay), ("rate", .string rate)]

/-- A nested `At`, arguments in the order of `atOf`. -/
def atV (side cell : V) (checkpoint capture : String) : V :=
  .object [("capture", .string capture), ("cell", cell), ("checkpoint", .string checkpoint),
    ("side", side)]

def countsV (ident : String) (request : V) : V :=
  .object [("at", request), ("id", .string ident), ("kind", .string "counts")]

def comparisonV (ident guard : String) (baseline candidate : V)
    (baselineMetric candidateMetric reportedMetric : String) : V :=
  .object [("baseline", baseline), ("baselineMetric", .string baselineMetric),
    ("candidate", candidate), ("candidateMetric", .string candidateMetric),
    ("guard", .string guard), ("id", .string ident), ("kind", .string "selectedComparison"),
    ("reportedMetric", .string reportedMetric)]

def sliceV (ident axis fixed metric : String) (side : V) : V :=
  .object [("axis", .string axis), ("fixed", .string fixed), ("id", .string ident),
    ("kind", .string "slice"), ("metric", .string metric), ("side", side)]

def coordinateV (ident : String) (side base : V) (rates decays : List String)
    (metric : String) : V :=
  .object [("base", base), ("decays", naturals decays), ("id", .string ident),
    ("kind", .string "coordinate"), ("metric", .string metric), ("rates", naturals rates),
    ("side", side)]

def matchedLossV (ident : String) (baseline candidate : V) (baselineCells candidateCells : List V)
    (metric : String) (tolerance : V) : V :=
  .object [("baseline", baseline), ("baselineCells", .array baselineCells),
    ("candidate", candidate), ("candidateCells", .array candidateCells), ("id", .string ident),
    ("kind", .string "matchedLoss"), ("metric", .string metric), ("tolerance", tolerance)]

def crossingV (ident : String) (side cell : V) (metric : String) (target : V) : V :=
  .object [("cell", cell), ("id", .string ident), ("kind", .string "crossing"),
    ("metric", .string metric), ("side", side), ("target", target)]

def normalizationV (ident : String) (side : V) (decay batches : String) (period : V) : V :=
  .object [("batches", .string batches), ("decay", .string decay), ("id", .string ident),
    ("kind", .string "normalization"), ("period", period), ("side", side)]

def gridV (ident experiment : String) : V :=
  .object [("experiment", .string experiment), ("id", .string ident), ("kind", .string "grid")]

def lossV (ident : String) (request : V) : V :=
  .object [("at", request), ("id", .string ident), ("kind", .string "loss")]

def chronologyV (ident : String) (run : V) : V :=
  .object [("id", .string ident), ("kind", .string "chronology"), ("run", run)]

def scoreBatchV (ident : String) (request : V) (batch : String) : V :=
  .object [("at", request), ("batch", .string batch), ("id", .string ident),
    ("kind", .string "scoreBatch")]

def runKeyV (experiment seed rate decay : String) : V :=
  .object [("decay", .string decay), ("experiment", .string experiment),
    ("rate", .string rate), ("seed", .string seed)]

/-- SHA-256 of the empty byte sequence. No resolver is consulted by these checks. -/
def emptyDigest : String := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

/-- A grammatical digest text standing for no particular bytes. -/
def otherDigest : String := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"

def refV (ident bytes digest : String) : V :=
  .object [("bytes", .string bytes), ("id", .string ident), ("sha256", .string digest)]

def obligationV (census reason : String) (refs : List V) : V :=
  .object [("census", .string census), ("reason", .string reason), ("refs", .array refs)]

/-! ## The base `At`, member by member -/

def baseSideV : V := sideV "experiment" "seed"

def baseSide : SideRecord := ⟨"experiment", "seed"⟩

/-- `queries[0].at` of the base declaration. -/
def baseAtV : V := atV baseSideV (cellV "0" "0") "0" "0"

def baseAt : At := ⟨⟨"experiment", "seed", 0, 0, 0⟩, 0⟩

/-! ## Nested `At`, cells and sides -/

theorem base_at_decodes : readAt baseAtV = some baseAt := by decide +kernel

/-- Distinct values show the mapping: `side.experiment`, `side.seed`, `cell.rate`, `cell.decay`
and `checkpoint` become the members of `key` in that order, and `capture` stays `capture`. -/
theorem at_mapping :
    readAt (atV (sideV "exp2" "s3") (cellV "2" "1") "4" "3") =
      some ⟨⟨"exp2", "s3", 2, 1, 4⟩, 3⟩ ∧
    atOf ⟨"exp2", "s3"⟩ ⟨2, 1⟩ 4 3 = ⟨⟨"exp2", "s3", 2, 1, 4⟩, 3⟩ := by decide +kernel

/-- The general nested-syntax theorem, instantiated. -/
theorem base_at_syntax : readAt baseAtV = some (atOf baseSide ⟨0, 0⟩ 0 0) :=
  (readAt_atOf _ _ _ _ _).mpr ⟨by decide +kernel, by decide +kernel⟩

theorem cells_and_sides_decoded :
    readCellRecord (cellV "2" "1") = some ⟨2, 1⟩ ∧
    readSideRecord (sideV "adamw" "s0") = some ⟨"adamw", "s0"⟩ := by decide +kernel

/-- Malformed counts and identifiers, misordered, extra, missing and repeated members, and a
malformed nested member of `At`. -/
theorem cell_side_at_rejections :
    readCellRecord (cellV "01" "0") = none ∧
    readCellRecord (.object [("rate", .string "0"), ("decay", .string "0")]) = none ∧
    readCellRecord (appendMember "seed" (.string "s") (cellV "0" "0")) = none ∧
    readCellRecord (dropMember "rate" (cellV "0" "0")) = none ∧
    readSideRecord (sideV "1exp" "seed") = none ∧
    readSideRecord (sideV "experiment" "") = none ∧
    readSideRecord (duplicateMember "seed" (sideV "experiment" "seed")) = none ∧
    readAt (atV baseSideV (cellV "0" "0") "0" "-1") = none ∧
    readAt (atV (sideV "experiment" "1seed") (cellV "0" "0") "0" "0") = none ∧
    readAt (atV baseSideV (appendMember "x" .null (cellV "0" "0")) "0" "0") = none ∧
    readAt (dropMember "checkpoint" baseAtV) = none ∧
    readAt (swapFirstTwo baseAtV) = none := by decide +kernel

/-! ## Every Query variant -/

/-- `queries[0]` of the base declaration. -/
theorem counts_decoded :
    readQueryRecord (countsV "counts" baseAtV) = some ⟨"counts", .counts baseAt⟩ := by
  decide +kernel

theorem selected_comparison_decoded :
    readQueryRecord (comparisonV "cmp" "sameBudget" (sideV "adam" "s1") (sideV "adamw" "s1")
      "top1" "top5" "top1") =
      some ⟨"cmp", .selectedComparison ⟨"adam", "s1"⟩ ⟨"adamw", "s1"⟩ .top1 .top5 .top1
        .sameBudget⟩ := by decide +kernel

/-- Every guard tag, including `"none"`, is retained. -/
theorem guards_decoded :
    (["none", "sameHorizon", "samePolicy", "sameBudget", "finalHorizon"].map fun g =>
      (readQueryRecord (comparisonV "cmp" g baseSideV baseSideV "top1" "top1" "top1")).map
        QueryRecord.body) =
      [some (QueryVariant.selectedComparison baseSide baseSide .top1 .top1 .top1
          ComparisonGuard.unguarded),
        some (QueryVariant.selectedComparison baseSide baseSide .top1 .top1 .top1
          ComparisonGuard.sameHorizon),
        some (QueryVariant.selectedComparison baseSide baseSide .top1 .top1 .top1
          ComparisonGuard.samePolicy),
        some (QueryVariant.selectedComparison baseSide baseSide .top1 .top1 .top1
          ComparisonGuard.sameBudget),
        some (QueryVariant.selectedComparison baseSide baseSide .top1 .top1 .top1
          ComparisonGuard.finalHorizon)] := by decide +kernel

theorem slice_decoded :
    readQueryRecord (sliceV "s" "decay" "2" "top5" baseSideV) =
      some ⟨"s", .slice baseSide .decay 2 .top5⟩ ∧
    readQueryRecord (sliceV "r" "rate" "0" "top1" baseSideV) =
      some ⟨"r", .slice baseSide .rate 0 .top1⟩ := by decide +kernel

theorem coordinate_decoded :
    readQueryRecord (coordinateV "c" baseSideV (cellV "1" "0") ["0", "1"] ["0", "2"] "top1") =
      some ⟨"c", .coordinate baseSide ⟨1, 0⟩ [0, 1] [0, 2] .top1⟩ := by decide +kernel

def matchedLossBaseV : V :=
  matchedLossV "m" baseSideV (sideV "adamw" "seed") [cellV "0" "0"]
    [cellV "0" "0", cellV "1" "0"] "top1" (q "1" "100")

theorem matched_loss_decoded :
    readQueryRecord matchedLossBaseV =
      some ⟨"m", .matchedLoss baseSide ⟨"adamw", "seed"⟩ [⟨0, 0⟩] [⟨0, 0⟩, ⟨1, 0⟩] .top1
        ⟨1, 100⟩⟩ := by decide +kernel

theorem crossing_decoded :
    readQueryRecord (crossingV "x" baseSideV (cellV "0" "1") "top5" (q "1" "4")) =
      some ⟨"x", .crossing baseSide ⟨0, 1⟩ .top5 ⟨1, 4⟩⟩ := by decide +kernel

theorem normalization_decoded :
    readQueryRecord (normalizationV "n" baseSideV "1" "391" (q "200" "1")) =
      some ⟨"n", .normalization baseSide 1 391 ⟨200, 1⟩⟩ := by decide +kernel

/-- The general syntax theorem, instantiated: the candidate cell list is exactly the array of
the encodings of the decoded cells, in order. -/
theorem matched_loss_cells_syntax :
    field? matchedLossBaseV "candidateCells" =
      some (.array (([⟨0, 0⟩, ⟨1, 0⟩] : List CellRecord).map writeCellRecord)) := by
  obtain ⟨_, _, _, _, hbody⟩ := (readQueryRecord_iff_syntax _ _).mp matched_loss_decoded
  exact hbody.2.2.2.1

/-! ## Every ReportRequest variant -/

/-- `reports` of the base declaration, and a score-batch request. -/
theorem reports_decoded :
    readReportRequest (gridV "grid" "experiment") = some ⟨"grid", .grid "experiment"⟩ ∧
    readReportRequest (lossV "loss" baseAtV) = some ⟨"loss", .loss baseAt⟩ ∧
    readReportRequest (chronologyV "chronology" (runKeyV "experiment" "seed" "0" "0")) =
      some ⟨"chronology", .chronology ⟨0, "experiment", 0, "seed"⟩⟩ ∧
    readReportRequest (scoreBatchV "sb" baseAtV "3") = some ⟨"sb", .scoreBatch baseAt 3⟩ := by
  decide +kernel

/-! ## Obligations -/

theorem obligations_decoded :
    readObligationRecord (obligationV "11" "missingData" []) = some ⟨11, .missingData, []⟩ ∧
    readObligationRecord (obligationV "20" "assurance"
      [refV "a" "0" emptyDigest, refV "b" "7" otherDigest]) =
      some ⟨20, .assurance, [⟨"a", 0, emptyDigest⟩, ⟨"b", 7, otherDigest⟩]⟩ := by
  decide +kernel

/-- Every reason tag. -/
theorem reasons_decoded :
    (["historicalProtocol", "scientificChoice", "missingConsumer", "missingData",
      "sourceCorrespondence", "assurance"].map fun r =>
        (readObligationRecord (obligationV "11" r [])).map ObligationRecord.reason) =
      [some ObligationReason.historicalProtocol, some ObligationReason.scientificChoice,
        some ObligationReason.missingConsumer, some ObligationReason.missingData,
        some ObligationReason.sourceCorrespondence, some ObligationReason.assurance] := by
  decide +kernel

/-- The general roundtrip, instantiated. -/
theorem obligation_roundtrip :
    readObligationRecord (writeObligationRecord ⟨12, .sourceCorrespondence,
      [⟨"a", 0, emptyDigest⟩]⟩) = some ⟨12, .sourceCorrespondence, [⟨"a", 0, emptyDigest⟩]⟩ :=
  readObligationRecord_write _ (by decide +kernel)

/-! ## Rejections -/

/-- Unknown, missing, non-string and miscased tags, and a non-object value. -/
theorem tag_rejections :
    readQueryRecord (.object [("id", .string "q"), ("kind", .string "histogram")]) = none ∧
    readQueryRecord (dropMember "kind" (countsV "q" baseAtV)) = none ∧
    readQueryRecord (setMember "kind" .null (countsV "q" baseAtV)) = none ∧
    readQueryRecord (setMember "kind" (.string "Counts") (countsV "q" baseAtV)) = none ∧
    readQueryRecord (.array [countsV "q" baseAtV]) = none ∧
    readReportRequest (.object [("id", .string "r"), ("kind", .string "histogram")]) = none ∧
    readReportRequest (dropMember "kind" (gridV "grid" "experiment")) = none := by
  decide +kernel

/-- The general tag theorem, instantiated. -/
theorem unknown_tag_rejected_generally :
    readQueryRecord (.object [("id", .string "q"), ("kind", .string "histogram")]) = none :=
  readQueryRecord_rejects_tag (by decide +kernel)

/-- Extra, missing, repeated and misordered members. -/
theorem member_rejections :
    readQueryRecord (appendMember "zz" .null (countsV "q" baseAtV)) = none ∧
    readQueryRecord (.object [("at", baseAtV), ("id", .string "q"), ("kind", .string "counts"),
      ("metric", .string "top1")]) = none ∧
    readQueryRecord (dropMember "at" (countsV "q" baseAtV)) = none ∧
    readQueryRecord (dropMember "id" (countsV "q" baseAtV)) = none ∧
    readQueryRecord (duplicateMember "id" (countsV "q" baseAtV)) = none ∧
    readQueryRecord (duplicateMember "kind" (countsV "q" baseAtV)) = none ∧
    readQueryRecord (swapFirstTwo (countsV "q" baseAtV)) = none ∧
    readQueryRecord (dropMember "guard"
      (comparisonV "cmp" "none" baseSideV baseSideV "top1" "top1" "top1")) = none ∧
    readQueryRecord (dropMember "tolerance" matchedLossBaseV) = none ∧
    readReportRequest (appendMember "zz" .null (gridV "grid" "experiment")) = none ∧
    readReportRequest (duplicateMember "experiment" (gridV "grid" "experiment")) = none ∧
    readReportRequest (dropMember "batch" (scoreBatchV "sb" baseAtV "0")) = none := by
  decide +kernel

/-- The general key theorem, instantiated: a counts query with a member of another variant. -/
theorem extra_variant_member_rejected_generally :
    readQueryRecord (.object [("at", baseAtV), ("id", .string "q"), ("kind", .string "counts"),
      ("metric", .string "top1")]) = none :=
  readQueryRecord_rejects_keys (k := .counts) (by decide +kernel) (by decide +kernel)

/-- Members of another variant under a tag, and a query read as a report or conversely. -/
theorem mixed_variant_rejections :
    readQueryRecord (setMember "kind" (.string "slice") (countsV "q" baseAtV)) = none ∧
    readQueryRecord (setMember "kind" (.string "counts")
      (sliceV "s" "rate" "0" "top1" baseSideV)) = none ∧
    readQueryRecord (setMember "kind" (.string "crossing") matchedLossBaseV) = none ∧
    readQueryRecord (setMember "kind" (.string "matchedLoss")
      (comparisonV "cmp" "none" baseSideV baseSideV "top1" "top1" "top1")) = none ∧
    readReportRequest (setMember "kind" (.string "loss") (scoreBatchV "sb" baseAtV "0")) = none ∧
    readReportRequest (setMember "kind" (.string "scoreBatch") (lossV "loss" baseAtV)) = none ∧
    readReportRequest (countsV "q" baseAtV) = none ∧
    readQueryRecord (lossV "loss" baseAtV) = none := by decide +kernel

/-- Invalid identifiers, counts, tags, rationals and nested records. -/
theorem scalar_rejections :
    readQueryRecord (countsV "1q" baseAtV) = none ∧
    readQueryRecord (countsV "q" (atV baseSideV (cellV "0" "0") "0" "-1")) = none ∧
    readQueryRecord (countsV "q" (atV (sideV "experiment" "1seed") (cellV "0" "0") "0" "0")) =
      none ∧
    readQueryRecord (comparisonV "cmp" "None" baseSideV baseSideV "top1" "top1" "top1") = none ∧
    readQueryRecord (comparisonV "cmp" "none" baseSideV baseSideV "top3" "top1" "top1") = none ∧
    readQueryRecord (sliceV "s" "rates" "0" "top1" baseSideV) = none ∧
    readQueryRecord (sliceV "s" "rate" "01" "top1" baseSideV) = none ∧
    readQueryRecord (coordinateV "c" baseSideV (cellV "0" "0") ["0", "x"] [] "top1") = none ∧
    readQueryRecord (normalizationV "n" baseSideV "0" "0" (q "1" "1")) = none ∧
    readQueryRecord (normalizationV "n" baseSideV "0" "1" (q "1" "0")) = none ∧
    readQueryRecord (matchedLossV "m" baseSideV baseSideV [] [] "top1" (q "2" "200")) = none ∧
    readQueryRecord (setMember "baselineCells" (cellV "0" "0") matchedLossBaseV) = none ∧
    readQueryRecord (crossingV "x" baseSideV (cellV "0" "0") "top1" (.string "1/4")) = none ∧
    readReportRequest (gridV "grid" "1experiment") = none ∧
    readReportRequest (chronologyV "chronology"
      (dropMember "seed" (runKeyV "experiment" "seed" "0" "0"))) = none ∧
    readReportRequest (chronologyV "chronology" (runKeyV "experiment" "seed" "00" "0")) = none ∧
    readReportRequest (scoreBatchV "sb" baseAtV "x") = none := by decide +kernel

theorem obligation_rejections :
    readObligationRecord (obligationV "11" "other" []) = none ∧
    readObligationRecord (obligationV "011" "missingData" []) = none ∧
    readObligationRecord (obligationV "-1" "missingData" []) = none ∧
    readObligationRecord (setMember "refs" (refV "a" "0" emptyDigest)
      (obligationV "11" "missingData" [])) = none ∧
    readObligationRecord (obligationV "11" "missingData" [refV "a" "0" "e3b0"]) = none ∧
    readObligationRecord (appendMember "status" .null (obligationV "11" "missingData" [])) =
      none ∧
    readObligationRecord (dropMember "refs" (obligationV "11" "missingData" [])) = none ∧
    readObligationRecord (duplicateMember "census" (obligationV "11" "missingData" [])) =
      none := by decide +kernel

/-! ## Local validity: decoded, then checked separately -/

def queryValidity (v : V) : Option Bool := (readQueryRecord v).map fun q => decide (QueryValid q)

/-- Each record is structurally accepted. Unsorted or repeated subsets and cell lists, a
negative tolerance and a nonpositive period fail the local check; empty subsets and cell lists,
lexicographically increasing cells, a zero tolerance and a negative crossing target pass. -/
theorem query_validity_is_separate :
    queryValidity (coordinateV "c" baseSideV (cellV "0" "0") ["1", "0"] [] "top1") =
      some false ∧
    queryValidity (coordinateV "c" baseSideV (cellV "0" "0") ["0", "0"] [] "top1") =
      some false ∧
    queryValidity (coordinateV "c" baseSideV (cellV "0" "0") [] ["2", "0"] "top1") =
      some false ∧
    queryValidity (coordinateV "c" baseSideV (cellV "0" "0") [] [] "top1") = some true ∧
    queryValidity (matchedLossV "m" baseSideV baseSideV [cellV "1" "0", cellV "0" "0"] []
      "top1" (q "0" "1")) = some false ∧
    queryValidity (matchedLossV "m" baseSideV baseSideV [] [cellV "0" "0", cellV "0" "0"]
      "top1" (q "0" "1")) = some false ∧
    queryValidity (matchedLossV "m" baseSideV baseSideV [cellV "0" "1", cellV "1" "0"]
      [cellV "0" "0", cellV "0" "1"] "top1" (q "0" "1")) = some true ∧
    queryValidity (matchedLossV "m" baseSideV baseSideV [] [] "top1" (q "-1" "100")) =
      some false ∧
    queryValidity (normalizationV "n" baseSideV "1" "391" (q "0" "1")) = some false ∧
    queryValidity (normalizationV "n" baseSideV "1" "391" (q "-1" "2")) = some false ∧
    queryValidity (normalizationV "n" baseSideV "1" "391" (q "1" "2")) = some true ∧
    queryValidity (crossingV "x" baseSideV (cellV "0" "0") "top1" (q "-1" "4")) =
      some true := by decide +kernel

theorem query_validity_rejections :
    readValidQueryRecord (coordinateV "c" baseSideV (cellV "0" "0") ["1", "0"] [] "top1") =
      none ∧
    readValidQueryRecord (normalizationV "n" baseSideV "1" "391" (q "0" "1")) = none ∧
    readValidQueryRecord (countsV "counts" baseAtV) = some ⟨"counts", .counts baseAt⟩ := by
  decide +kernel

def obligationValidity (v : V) : Option Bool :=
  (readObligationRecord v).map fun o => decide (ObligationValid o)

/-- Census bounds 11 and 20 pass and 10 and 21 fail; unsorted or repeated reference IDs fail,
including two identical references. -/
theorem obligation_validity_is_separate :
    obligationValidity (obligationV "10" "missingData" []) = some false ∧
    obligationValidity (obligationV "21" "missingData" []) = some false ∧
    obligationValidity (obligationV "11" "missingData" []) = some true ∧
    obligationValidity (obligationV "20" "missingData" []) = some true ∧
    obligationValidity (obligationV "15" "missingData"
      [refV "b" "0" emptyDigest, refV "a" "0" emptyDigest]) = some false ∧
    obligationValidity (obligationV "15" "missingData"
      [refV "a" "0" emptyDigest, refV "a" "0" emptyDigest]) = some false ∧
    obligationValidity (obligationV "15" "missingData"
      [refV "a" "0" emptyDigest, refV "b" "7" otherDigest]) = some true := by decide +kernel

/-! ## Collection orders -/

/-- Query and report identifiers strictly increase; obligations strictly increase in
(census, reason) order with the reason compared as tag text. -/
theorem collection_orders :
    QueryIdsStrict [⟨"a", .counts baseAt⟩, ⟨"b", .counts baseAt⟩] ∧
    ¬ QueryIdsStrict [⟨"b", .counts baseAt⟩, ⟨"a", .counts baseAt⟩] ∧
    ¬ QueryIdsStrict [⟨"a", .counts baseAt⟩, ⟨"a", .counts baseAt⟩] ∧
    ReportIdsStrict [⟨"chronology", .chronology ⟨0, "experiment", 0, "seed"⟩⟩,
      ⟨"grid", .grid "experiment"⟩, ⟨"loss", .loss baseAt⟩] ∧
    ObligationsStrict [⟨11, .missingData, []⟩, ⟨11, .scientificChoice, []⟩,
      ⟨12, .assurance, []⟩] ∧
    ¬ ObligationsStrict [⟨11, .scientificChoice, []⟩, ⟨11, .missingData, []⟩] ∧
    ¬ ObligationsStrict [⟨11, .missingData, []⟩, ⟨11, .missingData, []⟩] := by decide +kernel

end AdamW.EmpiricalV2.QueryDecodeChecks
