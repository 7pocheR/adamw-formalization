import AdamW.EmpiricalBatches
import AdamW.LossArithmetic
import AdamW.LossPermutation
import AdamW.ScheduleProperties

/-! Typed input boundary for a single explicitly addressed v2 capture.
There is no JSON parser, reference resolver, or execution assumption here. -/

namespace AdamW.EmpiricalV2

variable {α : Type}

open EmpiricalTensor EmpiricalClassification

inductive Site where
  | options_after_parse | loader_drawn_permutation | loader_effective_permutation
  | loader_indices | loader_targets | test_forward_float | train_forward_float
  | score_topk_input | score_topk_indices | criterion_return | score_return
  | pass_return | pass_call | wrapper_update | optimizer_before | optimizer_after
  | schedule_ready | selection_before | selection_after | checkpoint_snapshot
  | rng_state | supervisor_record
  deriving DecidableEq, Repr

inductive UnobservedReason where
  | notRequested | captureInterrupted | captureError | notReached
  deriving DecidableEq, Repr

inductive UnknownReason where
  | legacyUnavailable | ambiguousAssociation | unsupportedRepresentation
  deriving DecidableEq, Repr

inductive InapplicableReason where
  | testHasNoUpdate | testHasNoLossAggregate | freshSegment | differentOptimizer
  deriving DecidableEq, Repr

inductive Observation (α : Type) where
  | observed (site : Site) (value : α)
  | observedNil (site : Site)
  | unobserved (reason : UnobservedReason)
  | unknown (reason : UnknownReason)
  | notApplicable (reason : InapplicableReason)
  deriving DecidableEq, Repr

def Observation.atSite (site : Site) : Observation α → Option α
  | .observed actual value => if actual = site then some value else none
  | _ => none

theorem Observation.atSite_eq_some (site : Site) (raw : Observation α) (value : α) :
    raw.atSite site = some value ↔ raw = .observed site value := by
  cases raw with
  | observed actual v =>
      by_cases h : actual = site <;> simp [Observation.atSite, h]
  | observedNil _ => simp [Observation.atSite]
  | unobserved _ => simp [Observation.atSite]
  | unknown _ => simp [Observation.atSite]
  | notApplicable _ => simp [Observation.atSite]

structure Ref where
  id : String
  bytes : Nat
  sha256 : String
  deriving DecidableEq, Repr

inductive Purpose where
  | synthetic | empirical
  deriving DecidableEq, Repr

inductive PassKind where
  | train | test
  deriving DecidableEq, Repr

abbrev Scalar := MetricArithmetic.Scalar

inductive LuaValue where
  | boolean (value : Bool)
  | string (value : String)
  | number (value : Scalar)
  deriving DecidableEq, Repr

structure Field where
  name : String
  observation : Observation LuaValue
  deriving DecidableEq, Repr

structure OptimizerObservation where
  before : List Field
  after : List Field
  schedule : List Field
  deriving DecidableEq, Repr

structure NativeScore where
  correct1 : Scalar
  correct5 : Scalar
  top1 : Scalar
  top5 : Scalar
  deriving DecidableEq, Repr

structure Batch where
  enqueue : Nat
  indices : Observation Tensor
  targets : Observation Tensor
  ranks : Observation Tensor
  rankInput : Observation Tensor
  cropOutput : Observation Tensor
  loss : Observation Scalar
  update : Observation Nat
  nativeScore : Observation NativeScore
  optimizer : Observation OptimizerObservation
  deriving DecidableEq, Repr

structure Pass where
  id : String
  kind : PassKind
  size : Nat
  batchSize : Nat
  crops : Nat
  epoch : Observation Scalar
  updateStart : Observation Nat
  drawnPermutation : Observation Tensor
  effectivePermutation : Observation Tensor
  batches : List Batch
  consumption : List Nat
  ended : Bool
  nativeLoss : Observation Scalar
  nativeTop1 : Observation Scalar
  nativeTop5 : Observation Scalar
  deriving DecidableEq, Repr

structure Selection where
  beforeTop1 : Scalar
  beforeTop5 : Scalar
  testTop1 : Scalar
  testTop5 : Scalar
  bestModel : Bool
  afterTop1 : Scalar
  afterTop5 : Scalar
  deriving DecidableEq, Repr

structure Snapshot where
  model : Ref
  optimizer : Ref
  deriving DecidableEq, Repr

structure Payload where
  test : Pass
  train : Observation Pass
  selection : Observation Selection
  checkpoint : Observation Snapshot
  deriving DecidableEq, Repr

structure Capture where
  segment : Option Nat
  started : Bool
  returned : Bool
  evaluationError : Bool
  payload : Option Payload
  diagnostic : Observation Ref
  deriving DecidableEq, Repr

structure EntryKey where
  experiment : String
  seed : String
  rate : Nat
  decay : Nat
  checkpoint : Nat
  deriving DecidableEq, Repr

structure At where
  key : EntryKey
  capture : Nat
  deriving DecidableEq, Repr

/-- Subrecords supplied independently of the observations. The containing
document's schema, reference resolution and expected domain are not certified. -/
structure Expected where
  document : Ref
  purpose : Purpose
  experiment : String
  evaluation : String
  dataset : Ref
  preprocessing : Ref
  evaluationSize : Nat
  classes : Nat
  targets : List Nat
  trainingDataset : Ref
  trainingPreprocessing : Ref
  trainingSize : Nat
  trainingBatchSize : Nat
  conditionTrainingExamples : Nat
  conditionBatchSize : Nat
  evaluationCrops : Nat
  deriving DecidableEq, Repr

/-- All retries of this supplied entry are retained. Segment context names keep
array identity; histories and source correspondence are outside this interface. -/
structure Entry where
  documentId : String
  expected : Ref
  purpose : Purpose
  key : EntryKey
  segmentContexts : List String
  captures : List Capture
  deriving DecidableEq, Repr

/-- Generic proof-producing filter on an actual computable predicate. -/
def certify {α : Type} (P : α → Prop) [DecidablePred P] (input : Option α) :
    Option {a // P a} :=
  match input with
  | none => none
  | some a => if h : P a then some ⟨a, h⟩ else none

theorem certify_isSome {α : Type} (P : α → Prop) [DecidablePred P] (input : Option α) :
    (certify P input).isSome = true ↔ ∃ a, input = some a ∧ P a := by
  cases input with
  | none => simp [certify]
  | some a => by_cases h : P a <;> simp [certify, h]

def SegmentChecks (entry : Entry) (c : Capture) : Prop :=
  match c.segment with
  | none => c.started = false
  | some i => i < entry.segmentContexts.length

instance (entry : Entry) (c : Capture) : Decidable (SegmentChecks entry c) := by
  unfold SegmentChecks
  cases c.segment <;> infer_instance

def CaptureChecks (e : Expected) (request : At) (entry : Entry) (c : Capture) : Prop :=
  entry.expected = e.document ∧ entry.purpose = e.purpose ∧
  entry.key = request.key ∧ request.key.experiment = e.experiment ∧
  entry.captures[request.capture]? = some c ∧
  (c.returned = true → c.started = true ∧ c.evaluationError = false) ∧
  (c.evaluationError = true → c.started = true) ∧
  (c.payload.isSome = true → c.started = true) ∧ SegmentChecks entry c

instance (e : Expected) (request : At) (entry : Entry) :
    DecidablePred (CaptureChecks e request entry) := fun _ => by
  unfold CaptureChecks
  infer_instance

def selectCapture (e : Expected) (request : At) (entry : Entry) :
    Option {c // CaptureChecks e request entry c} :=
  certify (CaptureChecks e request entry) entry.captures[request.capture]?

theorem selectCapture_preserves (e : Expected) (request : At) (entry : Entry)
    (selected : {c // CaptureChecks e request entry c})
    (_accepted : selectCapture e request entry = some selected) :
    entry.key = request.key ∧ entry.captures[request.capture]? = some selected.val :=
  ⟨selected.property.2.2.1, selected.property.2.2.2.2.1⟩

end AdamW.EmpiricalV2
