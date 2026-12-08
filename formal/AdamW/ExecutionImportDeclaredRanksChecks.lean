import AdamW.ExecutionImportDeclaredRanks
import AdamW.ExecutionImportExpectedChecks

/-!
# Checks of the declared rank import

Synthetic records only: the one-cell declaration and the two-checkpoint observation of the
import checks, and small variants of both, supplied as encoded document bytes. Byte decoding is
replaced by `decode_encodeDocument`; each check then evaluates the document readers and the
importer in the kernel. The capture records are the existing synthetic ones; no measurement is
added.

* Ordinary import: both declared checkpoints give their encoded test epochs, three top-1 and no
  top-5 errors, and the encoded rank rows. The run-level assessment of the same selected
  captures gives the same counts.
* Rank eligibility without loss: a capture whose training batch has no loss word, and a capture
  without a training pass, keep their rank results. The loss-requiring import rejects the same
  document.
* Failures in place: a failed capture and an invalid rank table remain errors at their own
  checkpoint indices, and an absent capture position is an error at its index.
* Source rejection: truncated and extended capture selections, another method, an undeclared
  seed identifier, another segment, and an observed `nEpochs` option word changed from 2 to 3
  give no source. The changed option word passes declaration matching and is rejected by the
  designation's option check.
* Declared epochs: the second checkpoint declares epoch 3 with budget 2. The capture with test
  epoch 2 is rejected at that index, so the budget is not read as an epoch.
* Sparse declaration: one checkpoint with epoch 2 and budget 3/2 imports the epoch-2 capture,
  while the run's options still configure two epochs. The loss-requiring import, which needs one
  checkpoint per configured epoch, rejects it.
-/

namespace AdamW.Execution.ImportDeclaredRanksChecks

open EmpiricalV2 EmpiricalV2.Decode EmpiricalWire
open DesignDecodeChecks (q checkpointV designV finalV setMember)
open ExpectedDecodeChecks (declarationV)
open ImportExpectedChecks (designation expectedSyntax conditionsSyntax experimentSyntax
  evaluationSyntax)

/-! ## Summaries -/

/-- The test epoch with the top-1 and top-5 error counts on the declared evaluation set; a
rejected checkpoint gives `none` at its own position. -/
def countSummary (result : RankImportResult 4 6) : Option (ℕ × ℕ × ℕ) :=
  result.toOption.map fun x =>
    (x.1, (checkedCounts ImportSynthetic.evaluationSet x.2).top1Errors,
      (checkedCounts ImportSynthetic.evaluationSet x.2).top5Errors)

/-- The zero-based class ranks of every test example. -/
def rankTable (result : RankImportResult 4 6) : Option (List (List ℕ)) :=
  result.toOption.map fun x =>
    (List.finRange 4).map fun i => (List.finRange 5).map fun k => (x.2.rank i k).val

/-- The encoded rows: the first three examples rank class 1 first, the last ranks class 0
first. -/
def encodedRows : List (List ℕ) :=
  [[1, 0, 2, 3, 4], [1, 0, 2, 3, 4], [1, 0, 2, 3, 4], [0, 1, 2, 3, 4]]

/-! ## Documents -/

/-- An Observed document with the fixture's identifiers, Expected reference and run, and the
given contexts and entries. -/
def observedWith (contexts : List EmpiricalV2.ContextRecord)
    (entries : List EmpiricalV2.EntryRecord) : V := .object [
  ("contexts", .array (contexts.map writeContextRecord)),
  ("entries", .array (entries.map ImportObservedChecks.entrySyntax)),
  ("expected", writeRef ImportSynthetic.artifact), ("format", .string "adamw-empirical/2"),
  ("id", .string "observed"), ("kind", .string "observed"),
  ("purpose", .string "synthetic"), ("runs", .array [ImportObservedChecks.runSyntax])]

theorem observedWith_bytes (contexts : List EmpiricalV2.ContextRecord)
    (entries : List EmpiricalV2.EntryRecord)
    (hc : canonical (observedWith contexts entries) = true) :
    readObservedBytes (encodeDocument (observedWith contexts entries)) =
      readObservedRecord (observedWith contexts entries) := by
  simp only [readObservedBytes, decode_encodeDocument (observedWith contexts entries) rfl hc,
    Option.bind_eq_bind, Option.bind_some]

/-- The fixture's Expected document with another design for its one experiment. -/
def expectedWith (design : V) : V :=
  declarationV [evaluationSyntax] [setMember "design" design experimentSyntax] [] [] []

theorem expectedWith_bytes (design : V) (hc : canonical (expectedWith design) = true) :
    readValidExpectedBytes (encodeDocument (expectedWith design)) =
      readValidExpectedRecord (expectedWith design) := by
  simp only [readValidExpectedBytes, readExpectedBytes, readValidExpectedRecord,
    decode_encodeDocument (expectedWith design) rfl hc, Option.bind_eq_bind, Option.bind_some]

/-- The entry of the fixture run at a declared checkpoint index. -/
def entryAt (checkpoint : ℕ) (captures : List EmpiricalV2.Capture) : EmpiricalV2.EntryRecord :=
  ⟨⟨"experiment", "seed", 0, 0, checkpoint⟩, captures⟩

/-- Checkpoint 0 keeps its training pass but its training batch has no loss word; checkpoint 1
has no training pass. Both test passes are those of the ordinary document. -/
def rankOnlyEntries : List EmpiricalV2.EntryRecord :=
  [entryAt 0 [ImportSynthetic.capture (ImportSynthetic.payloadOf "r0" 1
      (.observed .pass_call ImportSynthetic.one) 0 ImportSynthetic.missing 3)],
   entryAt 1 [ImportSynthetic.capture
      { ImportSynthetic.payload "r0" 2 ImportSynthetic.two 1 ImportSynthetic.lossA 3 with
        train := ImportSynthetic.missing }]]

/-- Checkpoint 0 is a failed capture (evaluation error, not returned) that keeps its payload;
the first rank row of checkpoint 1 repeats a class. -/
def failureEntries : List EmpiricalV2.EntryRecord :=
  [entryAt 0 [{ ImportSynthetic.capture
      (ImportSynthetic.payload "r0" 1 ImportSynthetic.one 0 ImportSynthetic.eighth 3) with
        returned := false, evaluationError := true }],
   entryAt 1 [ImportSynthetic.capture
      { ImportSynthetic.payload "r0" 2 ImportSynthetic.two 1 ImportSynthetic.lossA 3 with
        test := ImportSynthetic.testPass "r0-test-2" (.observed .pass_call ImportSynthetic.two)
          [ImportSynthetic.testBatch 3 0
              (some (ImportSynthetic.rankMatrix [[1, 1, 3, 4, 5], [1, 2, 3, 4, 5]])),
            ImportSynthetic.testBatch 3 1 none] }]]

/-- One entry, at declared checkpoint index 0, holding the existing capture with test epoch 2. -/
def sparseEntries : List EmpiricalV2.EntryRecord :=
  [entryAt 0 [ImportSynthetic.capture
    (ImportSynthetic.payload "r0" 2 ImportSynthetic.two 1 ImportSynthetic.lossA 3)]]

/-- The fixture context with the observed `nEpochs` word changed from 2 to 3. The `LR` and
`weightDecay` words are unchanged. -/
def threeEpochContext : EmpiricalV2.ContextRecord :=
  { ImportObservedChecks.context with
    options := ImportObservedChecks.context.options.map fun f =>
      if f.name = "nEpochs" then
        { f with observation := .observed .options_after_parse (.number 0x4008000000000000) }
      else f }

def rankOnlySyntax : V := observedWith [ImportObservedChecks.context] rankOnlyEntries
def failureSyntax : V := observedWith [ImportObservedChecks.context] failureEntries
def sparseObservedSyntax : V := observedWith [ImportObservedChecks.context] sparseEntries
def threeEpochSyntax : V := observedWith [threeEpochContext] ImportObservedChecks.entries

theorem rankOnly_bytes :
    readObservedBytes (encodeDocument rankOnlySyntax) = readObservedRecord rankOnlySyntax :=
  observedWith_bytes [ImportObservedChecks.context] rankOnlyEntries (by decide +kernel)

theorem failure_bytes :
    readObservedBytes (encodeDocument failureSyntax) = readObservedRecord failureSyntax :=
  observedWith_bytes [ImportObservedChecks.context] failureEntries (by decide +kernel)

theorem sparseObserved_bytes :
    readObservedBytes (encodeDocument sparseObservedSyntax) =
      readObservedRecord sparseObservedSyntax :=
  observedWith_bytes [ImportObservedChecks.context] sparseEntries (by decide +kernel)

theorem threeEpoch_bytes :
    readObservedBytes (encodeDocument threeEpochSyntax) = readObservedRecord threeEpochSyntax :=
  observedWith_bytes [threeEpochContext] ImportObservedChecks.entries (by decide +kernel)

/-- The fixture design with the second checkpoint's epoch changed from 2 to 3; its budget stays
2 and its update count 2. -/
def shiftedEpochDesign : V := designV
  [checkpointV "first" (q "1" "1") "1" "1", checkpointV "second" (q "2" "1") "3" "2"]
  conditionsSyntax ["0", "1"] (q "2" "1") finalV "epochs"

/-- One declared checkpoint: epoch 2, budget 3/2, update count 2. -/
def sparseDesign : V := designV
  [checkpointV "second" (q "3" "2") "2" "2"]
  conditionsSyntax ["0"] (q "2" "1") finalV "epochs"

def shiftedEpochSyntax : V := expectedWith shiftedEpochDesign
def sparseSyntax : V := expectedWith sparseDesign

theorem shiftedEpoch_bytes :
    readValidExpectedBytes (encodeDocument shiftedEpochSyntax) =
      readValidExpectedRecord shiftedEpochSyntax :=
  expectedWith_bytes shiftedEpochDesign (by decide +kernel)

theorem sparse_bytes :
    readValidExpectedBytes (encodeDocument sparseSyntax) = readValidExpectedRecord sparseSyntax :=
  expectedWith_bytes sparseDesign (by decide +kernel)

/-! ## Ordinary import -/

/-- Both declared checkpoints import with their encoded epochs, counts and rank rows. The
run-level assessment of the same selected captures gives the same counts. -/
theorem ordinary_import :
    (importDeclaredRanks ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax) ImportObservedChecks.key 0 [0, 0]).map
      (List.map fun x => (countSummary x, rankTable x)) =
      some [(some (1, 3, 0), some encodedRows), (some (2, 3, 0), some encodedRows)] ∧
    (assessRankRun ImportSynthetic.expected ImportSynthetic.run₀ 1).map countSummary =
      [some (1, 3, 0), some (2, 3, 0)] := by
  constructor
  · simp only [importDeclaredRanks, readDeclaredRankSource, readImportDeclaration,
      ImportExpectedChecks.expected_bytes, ImportObservedChecks.decoded_bytes]
    decide +kernel
  · decide +kernel

/-! ## Rank eligibility without training loss -/

/-- Without a loss word at checkpoint 0 and without a training pass at checkpoint 1, both rank
results and their counts are unchanged; the loss-requiring import of the same bytes is
rejected. -/
theorem rank_eligibility_without_loss :
    (importDeclaredRanks ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument rankOnlySyntax) ImportObservedChecks.key 0 [0, 0]).map
      (List.map countSummary) = some [some (1, 3, 0), some (2, 3, 0)] ∧
    (importDeclared ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument rankOnlySyntax) ImportObservedChecks.key 0 [0, 0]).isNone = true := by
  simp only [importDeclaredRanks, readDeclaredRankSource, importDeclared, importObserved,
    readImportDeclaration, ImportExpectedChecks.expected_bytes, rankOnly_bytes]
  decide +kernel

/-! ## Failures retained in place -/

/-- The failed capture and the invalid rank table remain failed results at checkpoints 0 and 1. -/
theorem failures_keep_their_checkpoints :
    (importDeclaredRanks ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument failureSyntax) ImportObservedChecks.key 0 [0, 0]).map
      (List.map fun x => (rankImportError? x, (rankEntry x).status)) =
      some [(some .incompleteCapture, .failed), (some .countsUnavailable, .failed)] := by
  simp only [importDeclaredRanks, readDeclaredRankSource, readImportDeclaration,
    ImportExpectedChecks.expected_bytes, failure_bytes]
  decide +kernel

/-! ## Source rejection -/

/-- A truncated or extended capture selection, another method, an undeclared seed identifier
and another segment give no source. A capture position absent from its entry is accepted as a
source but gives an error at its own index. -/
theorem source_rejections :
    (importDeclaredRanks ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax) ImportObservedChecks.key 0 [0]).isNone =
      true ∧
    (importDeclaredRanks ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax) ImportObservedChecks.key 0
      [0, 0, 0]).isNone = true ∧
    (importDeclaredRanks ImportSynthetic.expected
      { designation with base := { designation.base with algorithm := .adam } }
      (encodeDocument expectedSyntax) (encodeDocument ImportObservedChecks.docSyntax)
      ImportObservedChecks.key 0 [0, 0]).isNone = true ∧
    (importDeclaredRanks ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax)
      { ImportObservedChecks.key with seed := "other" } 0 [0, 0]).isNone = true ∧
    (importDeclaredRanks ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax) ImportObservedChecks.key 1
      [0, 0]).isNone = true ∧
    (importDeclaredRanks ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax) ImportObservedChecks.key 0 [0, 1]).map
      (List.map rankImportError?) = some [none, some .foreignCapture] := by
  simp only [importDeclaredRanks, readDeclaredRankSource, readImportDeclaration,
    ImportExpectedChecks.expected_bytes, ImportObservedChecks.decoded_bytes]
  decide +kernel

/-- An observed `nEpochs` word of 3 where the designated options have 2 epochs: declaration
matching, which reads only the coordinate words, accepts the document, and the rank source is
rejected by the designation's option check. -/
theorem changed_option_word_rejected :
    (readImportDeclaration ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument threeEpochSyntax) ImportObservedChecks.key 0).isSome = true ∧
    (importDeclaredRanks ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument threeEpochSyntax) ImportObservedChecks.key 0 [0, 0]).isNone = true := by
  simp only [importDeclaredRanks, readDeclaredRankSource, readImportDeclaration,
    ImportExpectedChecks.expected_bytes, threeEpoch_bytes]
  decide +kernel

/-! ## Declared epochs, not budgets -/

/-- The second checkpoint declares epoch 3 and budget 2. Its capture records test epoch 2, equal
to the budget, and is rejected at index 1; checkpoint 0 is unaffected. -/
theorem declared_epoch_checked :
    (readValidExpectedRecord shiftedEpochSyntax).map (fun d => d.experiments.map fun x =>
      x.design.checkpoints.map fun c => (c.budget.value, c.epoch)) = some [[(1, 1), (2, 3)]] ∧
    (importDeclaredRanks ImportSynthetic.expected designation
      (encodeDocument shiftedEpochSyntax) (encodeDocument ImportObservedChecks.docSyntax)
      ImportObservedChecks.key 0 [0, 0]).map
      (List.map fun x => (countSummary x, rankImportError? x)) =
      some [(some (1, 3, 0), none), (none, some (.unexpectedEpoch 3 2))] := by
  simp only [importDeclaredRanks, readDeclaredRankSource, readImportDeclaration,
    shiftedEpoch_bytes, ImportObservedChecks.decoded_bytes]
  decide +kernel

/-- One declared checkpoint with epoch 2 and budget 3/2. The epoch-2 capture imports at index 0
under the unchanged two-epoch options; the loss-requiring import rejects the sparse run. -/
theorem sparse_declaration :
    (readValidExpectedRecord sparseSyntax).map (fun d => d.experiments.map fun x =>
      x.design.checkpoints.map fun c => (c.budget.value, c.epoch)) = some [[(3 / 2, 2)]] ∧
    (importDeclaredRanks ImportSynthetic.expected designation (encodeDocument sparseSyntax)
      (encodeDocument sparseObservedSyntax) ImportObservedChecks.key 0 [0]).map
      (List.map countSummary) = some [some (2, 3, 0)] ∧
    (importDeclared ImportSynthetic.expected designation (encodeDocument sparseSyntax)
      (encodeDocument sparseObservedSyntax) ImportObservedChecks.key 0 [0]).isNone = true := by
  simp only [importDeclaredRanks, readDeclaredRankSource, importDeclared, importObserved,
    readImportDeclaration, sparse_bytes, sparseObserved_bytes]
  decide +kernel

end AdamW.Execution.ImportDeclaredRanksChecks
