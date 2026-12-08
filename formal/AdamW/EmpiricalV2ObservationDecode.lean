import AdamW.EmpiricalV2ValueDecode
import AdamW.EmpiricalV2Projection

/-! All five observation alternatives are decoded without defaults. Known sites
are retained; contextual applicability is a later schema/association check.
Criterion composition uses the existing finite binary64 loss reader directly. -/

namespace AdamW.EmpiricalV2.Decode

open EmpiricalWire

def siteText : Site → String
  | .options_after_parse => "options_after_parse"
  | .loader_drawn_permutation => "loader_drawn_permutation"
  | .loader_effective_permutation => "loader_effective_permutation"
  | .loader_indices => "loader_indices"
  | .loader_targets => "loader_targets"
  | .test_forward_float => "test_forward_float"
  | .train_forward_float => "train_forward_float"
  | .score_topk_input => "score_topk_input"
  | .score_topk_indices => "score_topk_indices"
  | .criterion_return => "criterion_return"
  | .score_return => "score_return"
  | .pass_return => "pass_return"
  | .pass_call => "pass_call"
  | .wrapper_update => "wrapper_update"
  | .optimizer_before => "optimizer_before"
  | .optimizer_after => "optimizer_after"
  | .schedule_ready => "schedule_ready"
  | .selection_before => "selection_before"
  | .selection_after => "selection_after"
  | .checkpoint_snapshot => "checkpoint_snapshot"
  | .rng_state => "rng_state"
  | .supervisor_record => "supervisor_record"

def allSites : List Site :=
  [.options_after_parse, .loader_drawn_permutation, .loader_effective_permutation,
   .loader_indices, .loader_targets, .test_forward_float, .train_forward_float,
   .score_topk_input, .score_topk_indices, .criterion_return, .score_return,
   .pass_return, .pass_call, .wrapper_update, .optimizer_before, .optimizer_after,
   .schedule_ready, .selection_before, .selection_after, .checkpoint_snapshot,
   .rng_state, .supervisor_record]

def readSite : V → Option Site := readEnum allSites siteText

@[simp] theorem readSite_eq_some (v : V) (s : Site) :
    readSite v = some s ↔ v = .string (siteText s) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases s <;> decide +kernel

def unobservedText : UnobservedReason → String
  | .notRequested => "notRequested"
  | .captureInterrupted => "captureInterrupted"
  | .captureError => "captureError"
  | .notReached => "notReached"

def unknownText : UnknownReason → String
  | .legacyUnavailable => "legacyUnavailable"
  | .ambiguousAssociation => "ambiguousAssociation"
  | .unsupportedRepresentation => "unsupportedRepresentation"

def inapplicableText : InapplicableReason → String
  | .testHasNoUpdate => "testHasNoUpdate"
  | .testHasNoLossAggregate => "testHasNoLossAggregate"
  | .freshSegment => "freshSegment"
  | .differentOptimizer => "differentOptimizer"

def readUnobserved : V → Option UnobservedReason :=
  readEnum [.notRequested, .captureInterrupted, .captureError, .notReached] unobservedText
def readUnknown : V → Option UnknownReason :=
  readEnum [.legacyUnavailable, .ambiguousAssociation, .unsupportedRepresentation] unknownText
def readInapplicable : V → Option InapplicableReason :=
  readEnum [.testHasNoUpdate, .testHasNoLossAggregate, .freshSegment, .differentOptimizer]
    inapplicableText

@[simp] theorem readUnobserved_eq_some (v : V) (r : UnobservedReason) :
    readUnobserved v = some r ↔ v = .string (unobservedText r) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases r <;> decide +kernel

@[simp] theorem readUnknown_eq_some (v : V) (r : UnknownReason) :
    readUnknown v = some r ↔ v = .string (unknownText r) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases r <;> decide +kernel

@[simp] theorem readInapplicable_eq_some (v : V) (r : InapplicableReason) :
    readInapplicable v = some r ↔ v = .string (inapplicableText r) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases r <;> decide +kernel

def observedV (s : Site) (value : V) : V :=
  .object [("site", .string (siteText s)), ("tag", .string "observed"), ("value", value)]
def nilV (s : Site) : V :=
  .object [("site", .string (siteText s)), ("tag", .string "observedNil")]
def reasonV (tag reason : String) : V :=
  .object [("reason", .string reason), ("tag", .string tag)]

def writeObservation {α : Type} (encode : α → V) : Observation α → V
  | .observed s value => observedV s (encode value)
  | .observedNil s => nilV s
  | .unobserved r => reasonV "unobserved" (unobservedText r)
  | .unknown r => reasonV "unknown" (unknownText r)
  | .notApplicable r => reasonV "notApplicable" (inapplicableText r)

@[simp] theorem canonical_observedV (s : Site) (value : V) :
    canonical (observedV s value) = canonical value := by
  simp [observedV, canonical, canonicalMembers, StrictKeys, scalarLess]

@[simp] theorem canonical_nilV (s : Site) : canonical (nilV s) = true := by
  simp [nilV, canonical, canonicalMembers, StrictKeys, scalarLess]
@[simp] theorem canonical_reasonV (tag reason : String) :
    canonical (reasonV tag reason) = true := by
  simp [reasonV, canonical, canonicalMembers, StrictKeys, scalarLess]

/-- Produces a candidate only. Exact encoding and canonical checks follow. -/
def observationCandidate (v : V) : Option (Observation V) :=
  match field? v "tag" with
  | some (.string "observed") => do
      let site ← (field? v "site").bind readSite
      let value ← field? v "value"
      some (.observed site value)
  | some (.string "observedNil") => do
      let site ← (field? v "site").bind readSite
      some (.observedNil site)
  | some (.string "unobserved") =>
      ((field? v "reason").bind readUnobserved).map Observation.unobserved
  | some (.string "unknown") =>
      ((field? v "reason").bind readUnknown).map Observation.unknown
  | some (.string "notApplicable") =>
      ((field? v "reason").bind readInapplicable).map Observation.notApplicable
  | _ => none

theorem observationCandidate_encoded (raw : Observation V) :
    observationCandidate (writeObservation id raw) = some raw := by
  cases raw <;>
    simp [observationCandidate, writeObservation, observedV, nilV, reasonV,
      field?, members?, lookupMember, Option.bind_eq_some_iff]

/-- Full original keys and recursively canonical children are checked. -/
def readObservationValue (v : V) : Option (Observation V) :=
  keep (fun _ => canonical v = true)
    (exactEncoding (writeObservation id) v (observationCandidate v))

theorem readObservationValue_eq_some (v : V) (raw : Observation V) :
    readObservationValue v = some raw ↔
      v = writeObservation id raw ∧ canonical v = true := by
  rw [readObservationValue, keep_eq_some, exactEncoding_eq_some]
  constructor
  · rintro ⟨⟨_, he⟩, hc⟩
    exact ⟨he.symm, hc⟩
  · rintro ⟨rfl, hc⟩
    exact ⟨⟨observationCandidate_encoded raw, rfl⟩, hc⟩

def decodeObserved {α : Type} (reader : V → Option α) : Observation V → Option (Observation α)
  | .observed site value => (reader value).map (Observation.observed site)
  | .observedNil site => some (.observedNil site)
  | .unobserved reason => some (.unobserved reason)
  | .unknown reason => some (.unknown reason)
  | .notApplicable reason => some (.notApplicable reason)

def readObservation {α : Type} (reader : V → Option α) (v : V) : Option (Observation α) :=
  (readObservationValue v).bind (decodeObserved reader)

theorem readObservation_observed {α : Type} (reader : V → Option α) (v : V)
    (site : Site) (value : α) :
    readObservation reader v = some (.observed site value) ↔
      ∃ child, v = observedV site child ∧ canonical child = true ∧ reader child = some value := by
  constructor
  · intro accepted
    obtain ⟨raw, hr, hd⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨hv, hc⟩ := (readObservationValue_eq_some _ _).mp hr
    cases raw with
    | observed s child =>
        cases hf : reader child with
        | none => simp [decodeObserved, hf] at hd
        | some a =>
            have he : Observation.observed s a = .observed site value := by
              simpa [decodeObserved, hf] using hd
            cases he
            exact ⟨child, hv, by simpa [hv, writeObservation] using hc, hf⟩
    | observedNil _ => simp [decodeObserved] at hd
    | unobserved _ => simp [decodeObserved] at hd
    | unknown _ => simp [decodeObserved] at hd
    | notApplicable _ => simp [decodeObserved] at hd
  · rintro ⟨child, rfl, hc, hf⟩
    have hr := (readObservationValue_eq_some (observedV site child)
      (.observed site child)).mpr ⟨rfl, (canonical_observedV site child).trans hc⟩
    simp [readObservation, hr, decodeObserved, hf]

theorem readObservation_nil {α : Type} (reader : V → Option α) (v : V) (site : Site) :
    readObservation reader v = some (.observedNil site) ↔ v = nilV site := by
  constructor
  · intro accepted
    obtain ⟨raw, hr, hd⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨hv, _⟩ := (readObservationValue_eq_some _ _).mp hr
    cases raw with
    | observed s child => cases hf : reader child <;> simp [decodeObserved, hf] at hd
    | observedNil s => cases Option.some.inj hd; exact hv
    | unobserved _ => simp [decodeObserved] at hd
    | unknown _ => simp [decodeObserved] at hd
    | notApplicable _ => simp [decodeObserved] at hd
  · rintro rfl
    have hr := (readObservationValue_eq_some (nilV site) (.observedNil site)).mpr
      ⟨rfl, canonical_nilV site⟩
    simp [readObservation, hr, decodeObserved]

theorem readObservation_unobserved {α : Type} (reader : V → Option α) (v : V)
    (reason : UnobservedReason) :
    readObservation reader v = some (.unobserved reason) ↔
      v = reasonV "unobserved" (unobservedText reason) := by
  constructor
  · intro accepted
    obtain ⟨raw, hr, hd⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨hv, _⟩ := (readObservationValue_eq_some _ _).mp hr
    cases raw with
    | observed s child => cases hf : reader child <;> simp [decodeObserved, hf] at hd
    | observedNil _ => simp [decodeObserved] at hd
    | unobserved r => cases Option.some.inj hd; exact hv
    | unknown _ => simp [decodeObserved] at hd
    | notApplicable _ => simp [decodeObserved] at hd
  · rintro rfl
    have hr := (readObservationValue_eq_some (reasonV "unobserved" (unobservedText reason))
      (.unobserved reason)).mpr ⟨rfl, canonical_reasonV _ _⟩
    simp [readObservation, hr, decodeObserved]

theorem readObservation_unknown {α : Type} (reader : V → Option α) (v : V)
    (reason : UnknownReason) :
    readObservation reader v = some (.unknown reason) ↔
      v = reasonV "unknown" (unknownText reason) := by
  constructor
  · intro accepted
    obtain ⟨raw, hr, hd⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨hv, _⟩ := (readObservationValue_eq_some _ _).mp hr
    cases raw with
    | observed s child => cases hf : reader child <;> simp [decodeObserved, hf] at hd
    | observedNil _ => simp [decodeObserved] at hd
    | unobserved _ => simp [decodeObserved] at hd
    | unknown r => cases Option.some.inj hd; exact hv
    | notApplicable _ => simp [decodeObserved] at hd
  · rintro rfl
    have hr := (readObservationValue_eq_some (reasonV "unknown" (unknownText reason))
      (.unknown reason)).mpr ⟨rfl, canonical_reasonV _ _⟩
    simp [readObservation, hr, decodeObserved]

theorem readObservation_inapplicable {α : Type} (reader : V → Option α) (v : V)
    (reason : InapplicableReason) :
    readObservation reader v = some (.notApplicable reason) ↔
      v = reasonV "notApplicable" (inapplicableText reason) := by
  constructor
  · intro accepted
    obtain ⟨raw, hr, hd⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨hv, _⟩ := (readObservationValue_eq_some _ _).mp hr
    cases raw with
    | observed s child => cases hf : reader child <;> simp [decodeObserved, hf] at hd
    | observedNil _ => simp [decodeObserved] at hd
    | unobserved _ => simp [decodeObserved] at hd
    | unknown _ => simp [decodeObserved] at hd
    | notApplicable r => cases Option.some.inj hd; exact hv
  · rintro rfl
    have hr := (readObservationValue_eq_some (reasonV "notApplicable" (inapplicableText reason))
      (.notApplicable reason)).mpr ⟨rfl, canonical_reasonV _ _⟩
    simp [readObservation, hr, decodeObserved]

theorem readObservation_scalar (v : V) (site : Site) (w : Scalar) :
    readObservation readM v = some (.observed site w) ↔ v = observedV site (writeM w) := by
  rw [readObservation_observed]
  simp [readM_eq_some, canonical_writeM]

/-- Size is derived by a later geometry consumer, not decoded as an observation. -/
def readCriterion (size : Nat) (v : V) : Option LossArithmetic.Input :=
  (readObservation readM v).bind (readLoss size)

theorem readCriterion_sound (size : Nat) (v : V) (input : LossArithmetic.Input)
    (accepted : readCriterion size v = some input) :
    input.examples = size ∧ v = observedV .criterion_return (writeM input.loss) ∧
      BinaryFloat.toRat input.loss = some input.value := by
  obtain ⟨raw, hr, hl⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨hs, hv, hd⟩ := readLoss_sound size raw input hl
  rw [hv] at hr
  exact ⟨hs, (readObservation_scalar _ _ _).mp hr, hd⟩

theorem readCriterion_acceptance (size : Nat) (v : V) :
    (readCriterion size v).isSome = true ↔ 0 < size ∧ ∃ w,
      v = observedV .criterion_return (writeM w) ∧ (BinaryFloat.toRat w).isSome = true := by
  constructor
  · intro accepted
    cases hr : readCriterion size v with
    | none => simp [hr] at accepted
    | some input =>
        obtain ⟨hs, hv, hd⟩ := readCriterion_sound _ _ _ hr
        exact ⟨hs ▸ input.positive, input.loss, hv, by simp [hd]⟩
  · rintro ⟨positive, w, rfl, finite⟩
    have hr := (readObservation_scalar _ .criterion_return w).mpr rfl
    have hl := (readLoss_acceptance size (.observed .criterion_return w)).mpr
      ⟨positive, by simpa [Observation.atSite] using finite⟩
    simpa [readCriterion, hr] using hl

theorem readCriterion_original_word (size : Nat) (v : V) (input : LossArithmetic.Input)
    (accepted : readCriterion size v = some input) :
    atPath v [.key "value", .key "bits"] = some (.string (writeWord64 input.loss)) := by
  rw [(readCriterion_sound _ _ _ accepted).2.1]
  simp [atPath, observedV, writeM, field?, members?, lookupMember]

theorem criterion_nonfinite (size : Nat) (w : Scalar) (nonfinite : BinaryFloat.toRat w = none) :
    readCriterion size (observedV .criterion_return (writeM w)) = none := by
  have hr := (readObservation_scalar _ .criterion_return w).mpr rfl
  simp only [readCriterion, hr, Option.bind_some]
  cases hl : readLoss size (.observed .criterion_return w) with
  | none => rfl
  | some input =>
      have accepted := (readLoss_acceptance size (.observed .criterion_return w)).mp
        (by simp [hl])
      simp [Observation.atSite, nonfinite] at accepted

theorem criterion_wide :
    (readCriterion 1 (observedV .criterion_return
      (.object [("bits", .string "3ff0000000001000"), ("format", .string "binary64")]))).map
        LossArithmetic.Input.value = some (1 + 1 / 2 ^ 40) := by decide +kernel

theorem criterion_wrong_site :
    readCriterion 1 (observedV .pass_return (writeM BinaryFloat.Examples.one64)) = none := by
  decide +kernel

end AdamW.EmpiricalV2.Decode
