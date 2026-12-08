import AdamW.ExecutionImportObserved
import AdamW.ExecutionImportChecks
import AdamW.EmpiricalWireRoundTripDocument

/-!
Synthetic end-to-end example: explicitly encoded observed bytes, decoded
contexts and entries, checked loaded options, and the existing imported
two-checkpoint observation. These fixtures represent no experiment execution.
-/

namespace AdamW.Execution.ImportObservedChecks

open EmpiricalV2 EmpiricalV2.Decode EmpiricalTensor EmpiricalWire

def tensorSyntax (t : Tensor) : V := .object [
  ("dtype", .string (dtypeText t.descriptor.dtype)),
  ("shape", .array (t.descriptor.shape.map writeN)),
  ("storage", .object [("hex", .string (writeHex (fromTensorBytes t.storage))),
    ("kind", .string "hex")]),
  ("storageElements", writeN t.descriptor.storageElements),
  ("storageOffset", writeN t.descriptor.storageOffset),
  ("strides", .array (t.descriptor.strides.map writeN))]

def batchSyntax (b : Batch) : V := .object [
  ("cropOutput", writeObservation tensorSyntax b.cropOutput), ("enqueue", writeN b.enqueue),
  ("indices", writeObservation tensorSyntax b.indices), ("loss", writeObservation writeM b.loss),
  ("nativeScore", writeObservation writeNativeScore b.nativeScore),
  ("optimizer", writeObservation writeOptimizerObservation b.optimizer),
  ("rankInput", writeObservation tensorSyntax b.rankInput),
  ("ranks", writeObservation tensorSyntax b.ranks),
  ("targets", writeObservation tensorSyntax b.targets), ("update", writeObservation writeN b.update)]

def passSyntax (p : Pass) : V := .object [
  ("batchSize", writeN p.batchSize), ("batches", .array (p.batches.map batchSyntax)),
  ("consumption", .array (p.consumption.map writeN)), ("crops", writeN p.crops),
  ("drawnPermutation", writeObservation tensorSyntax p.drawnPermutation),
  ("effectivePermutation", writeObservation tensorSyntax p.effectivePermutation),
  ("ended", .boolean p.ended), ("epoch", writeObservation writeM p.epoch),
  ("id", .string p.id), ("kind", .string (match p.kind with | .test => "test" | .train => "train")),
  ("nativeLoss", writeObservation writeM p.nativeLoss),
  ("nativeTop1", writeObservation writeM p.nativeTop1),
  ("nativeTop5", writeObservation writeM p.nativeTop5),
  ("size", writeN p.size), ("updateStart", writeObservation writeN p.updateStart)]

def selectionSyntax (s : Selection) : V := .object [
  ("afterTop1", writeM s.afterTop1), ("afterTop5", writeM s.afterTop5),
  ("beforeTop1", writeM s.beforeTop1), ("beforeTop5", writeM s.beforeTop5),
  ("bestModel", .boolean s.bestModel), ("testTop1", writeM s.testTop1), ("testTop5", writeM s.testTop5)]

def snapshotSyntax (s : Snapshot) : V :=
  .object [("model", writeRef s.model), ("optimizer", writeRef s.optimizer)]

def payloadSyntax (p : Payload) : V := .object [
  ("checkpoint", writeObservation snapshotSyntax p.checkpoint),
  ("selection", writeObservation selectionSyntax p.selection),
  ("test", passSyntax p.test), ("train", writeObservation passSyntax p.train)]

def nullableSyntax {α : Type} (write : α → V) : Option α → V
  | none => .null
  | some a => write a

def captureSyntax (c : Capture) : V := .object [
  ("diagnostic", writeObservation writeRef c.diagnostic),
  ("evaluationError", .boolean c.evaluationError),
  ("payload", nullableSyntax payloadSyntax c.payload), ("returned", .boolean c.returned),
  ("segment", nullableSyntax writeN c.segment), ("started", .boolean c.started)]

def entryKeySyntax (k : EntryKey) : V := .object [
  ("checkpoint", writeN k.checkpoint), ("decay", writeN k.decay),
  ("experiment", .string k.experiment), ("rate", writeN k.rate), ("seed", .string k.seed)]

def entrySyntax (e : EntryRecord) : V := .object [
  ("captures", .array (e.captures.map captureSyntax)), ("key", entryKeySyntax e.key)]

/-- A finite explicit dictionary for this fixture's options; any other value
would produce NaN and fail the observed-options check. -/
def optionNumber (q : ℚ) : Scalar :=
  if q = 0 then 0 else if q = 1 then 0x3ff0000000000000
  else if q = 2 then 0x4000000000000000 else if q = 3 then 0x4008000000000000
  else if q = 4 then 0x4010000000000000 else if q = 26 then 0x403a000000000000
  else if q = 3602879701896397 / 36028797018963968 then 0x3fb999999999999a
  else 0x7ff8000000000001

def optionValue : ObservedOptions.Requirement → LuaValue
  | .number q => .number (optionNumber q)
  | .text s => .string s
  | .boolean b => .boolean b
  | .stringTest token b => .string (if b then token else "different")

def loadedOptions := ImportSynthetic.designation.options (0, 0) 0

/-- Structural sorting keeps the synthetic fixture directly reducible by the
kernel. The document reader independently checks canonical field order. -/
def insertField (f : Field) : List Field → List Field
  | [] => [f]
  | g :: gs => if scalarLess f.name.toList g.name.toList then f :: g :: gs
      else g :: insertField f gs

def orderFields : List Field → List Field
  | [] => []
  | f :: fs => insertField f (orderFields fs)

def context : ContextRecord :=
  ⟨"context", ["-LR", "0.1", "-weightDecay", "0.1"],
    orderFields ((ObservedOptions.requirements loadedOptions).map fun (name, req) =>
      (⟨name, .observed .options_after_parse (optionValue req)⟩ : Field)),
    [], .unobserved .notRequested⟩

def segment : SegmentRecord :=
  ⟨"context", .observed .wrapper_update 0, .unknown .legacyUnavailable,
    .unknown .legacyUnavailable, 0, .notApplicable .freshSegment, .fresh,
    .unknown .legacyUnavailable⟩

def key : EmpiricalV2.RunKey := ⟨0, "experiment", 0, "seed"⟩
def run : RunRecord := ⟨key, [segment]⟩
def entries : List EntryRecord := ImportSynthetic.run₀.captures.map fun (_, e) => ⟨e.key, e.captures⟩

def doc : ObservedRecord :=
  ⟨[context], entries, ImportSynthetic.artifact, "adamw-empirical/2", "observed", "observed",
    .synthetic, [run]⟩

def segmentSyntax : V := .object [
  ("context", .string "context"), ("firstUpdate", observedV .wrapper_update (writeN 0)),
  ("history", reasonV "unknown" "legacyUnavailable"),
  ("nextUpdate", reasonV "unknown" "legacyUnavailable"), ("ordinal", writeN 0),
  ("restore", reasonV "notApplicable" "freshSegment"),
  ("start", .object [("kind", .string "fresh")]),
  ("supervisor", reasonV "unknown" "legacyUnavailable")]

def runSyntax : V := .object [
  ("key", .object [("decay", writeN 0), ("experiment", .string "experiment"),
    ("rate", writeN 0), ("seed", .string "seed")]), ("segments", .array [segmentSyntax])]

def docSyntax : V := .object [
  ("contexts", .array [writeContextRecord context]), ("entries", .array (entries.map entrySyntax)),
  ("expected", writeRef ImportSynthetic.artifact), ("format", .string "adamw-empirical/2"),
  ("id", .string "observed"), ("kind", .string "observed"),
  ("purpose", .string "synthetic"), ("runs", .array [runSyntax])]

theorem options_match : observedOptionsAgree ImportSynthetic.designation key context = true := by
  decide +kernel

theorem selected_entries : selectObservedRun doc key 0 [0, 0] = some ImportSynthetic.run₀ := by
  rfl

theorem decoded_document : readObservedRecord docSyntax = some doc := by decide +kernel

theorem decoded_bytes : readObservedBytes (encodeDocument docSyntax) = some doc := by
  have hcanon := (readObservedRecord_eq_some docSyntax doc).mp decoded_document
  obtain ⟨members, hv, hk, hc, _⟩ := hcanon
  have hs : documentShape docSyntax = true := rfl
  simp [readObservedBytes, decode_encodeDocument docSyntax hs hc, decoded_document]

/-- The same observation as the existing typed importer, now from concrete
document bytes with run/context/option association checked. -/
theorem imported_observation :
    (importObserved ImportSynthetic.expected ImportSynthetic.designation (encodeDocument docSyntax)
      key 0 [0, 0]).map (fun out => out.keyed.observation) =
      some (ImportSynthetic.executed 0) := by
  have hc : doc.segmentContext key 0 = some (run, segment, context) := by decide +kernel
  have hf : observedFreshChecks doc ImportSynthetic.expected 0 segment context := by decide +kernel
  have hi : importRun ImportSynthetic.expected ImportSynthetic.run₀ =
      some (ImportSynthetic.executed 0) := ImportSynthetic.run₀_output
  have ha : ImportSynthetic.run₀.rate < 2 := by decide
  have hb : ImportSynthetic.run₀.decay < 1 := by decide
  have hs : ImportSynthetic.designation.seedOf ImportSynthetic.run₀.seed = some 0 := rfl
  unfold importObserved
  rw [decoded_bytes]
  change ((doc.segmentContext key 0).bind (fun p =>
    if observedFreshChecks doc ImportSynthetic.expected 0 p.2.1 p.2.2 ∧
        observedOptionsAgree ImportSynthetic.designation key p.2.2 = true then
      (selectObservedRun doc key 0 [0, 0]).bind
        (importKeyed ImportSynthetic.expected ImportSynthetic.designation)
    else none)).map (fun out => out.keyed.observation) = some (ImportSynthetic.executed 0)
  rw [hc]
  change (if observedFreshChecks doc ImportSynthetic.expected 0 segment context ∧
      observedOptionsAgree ImportSynthetic.designation key context = true then
    (selectObservedRun doc key 0 [0, 0]).bind
      (importKeyed ImportSynthetic.expected ImportSynthetic.designation)
    else none).map (fun out => out.keyed.observation) = some (ImportSynthetic.executed 0)
  rw [if_pos ⟨hf, options_match⟩, selected_entries]
  change (importKeyed ImportSynthetic.expected ImportSynthetic.designation ImportSynthetic.run₀).map
    (fun out => out.keyed.observation) = some (ImportSynthetic.executed 0)
  unfold importKeyed
  rw [if_pos ImportSynthetic.designation_agrees, dif_pos ha, dif_pos hb, hs, hi]
  dsimp only
  rfl

example : selectObservedRun {doc with entries := entries ++ entries} key 0 [0, 0] = none := by
  decide +kernel
example : selectObservedRun {doc with runs := [run, run]} key 0 [0, 0] = none := by
  decide +kernel
example : ¬ observedFreshChecks doc ImportSynthetic.expected 0
    {segment with start := .restore none} context := by decide +kernel
example : observedOptionsAgree ImportSynthetic.designation {key with rate := 2} context = false := by
  decide +kernel
example : observedOptionsAgree ImportSynthetic.designation {key with seed := "other"} context = false := by
  decide +kernel

end AdamW.Execution.ImportObservedChecks
