import AdamW.BinaryFloatOrder
import AdamW.CheckpointScan

/-! Chronological strict selection on original binary64 words. An update keeps
the complete checkpoint payload. Finite decoder equations derive agreement
with the rational scan; the initial positive-infinity word is modeled directly.
No native comparison or production of an observed metric is authenticated. -/

namespace AdamW.BinaryCheckpointScan

open BinaryFloat (Word binary64 lt64 toRat)

variable {α : Type*}

def prefer (metric : α → Word binary64) (earlier later : α) : α :=
  if lt64 (metric later) (metric earlier) then later else earlier

theorem prefer_cases (metric : α → Word binary64) (earlier later : α) :
    prefer metric earlier later = earlier ∨ prefer metric earlier later = later := by
  unfold prefer
  split <;> simp

theorem prefer_eq_rational (metric : α → Word binary64) (score : α → Rat)
    (earlier later : α) (he : toRat (metric earlier) = some (score earlier))
    (hl : toRat (metric later) = some (score later)) :
    prefer metric earlier later = CheckpointScan.prefer score earlier later := by
  simp [prefer, CheckpointScan.prefer,
    BinaryFloat.lt64_eq_decide (metric later) (metric earlier) _ _ hl he]

/-- Ties keep the earlier complete payload, even when its raw word differs. -/
theorem prefer_tie (metric : α → Word binary64) (earlier later : α) (q : Rat)
    (he : toRat (metric earlier) = some q) (hl : toRat (metric later) = some q) :
    prefer metric earlier later = earlier := by
  simp [prefer, BinaryFloat.lt64_eq_decide (metric later) (metric earlier) q q hl he]

def combine (metric : α → Word binary64) : Option α → Option α → Option α
  | none, b => b
  | some a, none => some a
  | some a, some b => some (prefer metric a b)

/-- The supplied list order is the scan order. No sorting or payload projection
is performed by the update. -/
def run (metric : α → Word binary64) (observations : List α) : Option α :=
  observations.foldl (fun best current => combine metric best (some current)) none

private theorem combine_current_decoded (metric : α → Word binary64)
    (score : α → Rat) (best : Option α) (current : α)
    (hb : ∀ a, best = some a → toRat (metric a) = some (score a))
    (hc : toRat (metric current) = some (score current)) :
    ∀ a, combine metric best (some current) = some a →
      toRat (metric a) = some (score a) := by
  cases best with
  | none =>
      intro a ha
      cases Option.some.inj ha
      exact hc
  | some previous =>
      intro a ha
      have chosen : prefer metric previous current = a := Option.some.inj ha
      rw [← chosen]
      rcases prefer_cases metric previous current with h | h
      · rw [h]
        exact hb previous rfl
      · rw [h]
        exact hc

private theorem combine_current_eq (metric : α → Word binary64) (score : α → Rat)
    (best : Option α) (current : α)
    (hb : ∀ a, best = some a → toRat (metric a) = some (score a))
    (hc : toRat (metric current) = some (score current)) :
    combine metric best (some current) = CheckpointScan.combine score best (some current) := by
  cases best with
  | none => rfl
  | some previous =>
      exact congrArg some (prefer_eq_rational metric score previous current (hb previous rfl) hc)

private theorem foldl_eq_rational (metric : α → Word binary64) (score : α → Rat)
    (observations : List α) (best : Option α)
    (decoded : ∀ a ∈ observations, toRat (metric a) = some (score a))
    (hb : ∀ a, best = some a → toRat (metric a) = some (score a)) :
    observations.foldl (fun old current => combine metric old (some current)) best =
      observations.foldl (fun old current => CheckpointScan.combine score old (some current)) best := by
  induction observations generalizing best with
  | nil => rfl
  | cons a rest ih =>
      have ha := decoded a (by simp)
      have hr : ∀ b ∈ rest, toRat (metric b) = some (score b) :=
        fun b h => decoded b (List.mem_cons_of_mem a h)
      have hn := combine_current_decoded metric score best a hb ha
      have ht := ih (combine metric best (some a)) hr hn
      simpa only [List.foldl_cons, combine_current_eq metric score best a hb ha] using ht

/-- Per-input finite decodings derive equality of the complete selected
payloads; no comparator or selected-index correspondence is a premise. -/
theorem run_eq_rational (metric : α → Word binary64) (score : α → Rat)
    (observations : List α)
    (decoded : ∀ a ∈ observations, toRat (metric a) = some (score a)) :
    run metric observations = CheckpointScan.run score observations := by
  exact foldl_eq_rational metric score observations none decoded (by intro a h; cases h)

theorem run_firstMinimum (metric : α → Word binary64) (score : α → Rat)
    (observations : List α)
    (decoded : ∀ a ∈ observations, toRat (metric a) = some (score a))
    (chosen : α) (selected : run metric observations = some chosen) :
    CheckpointScan.IsFirstMinimum score observations chosen :=
  CheckpointScan.run_firstMinimum score observations chosen
    ((run_eq_rational metric score observations decoded).symm.trans selected)

def indexed {k : Nat} (eligible : Finset (Fin k))
    (metric : Fin k → Word binary64) : Option (Fin k) :=
  run metric (CheckpointScan.chronological eligible)

theorem indexed_eq_rational {k : Nat} (eligible : Finset (Fin k))
    (metric : Fin k → Word binary64) (score : Fin k → Rat)
    (decoded : ∀ i ∈ eligible, toRat (metric i) = some (score i)) :
    indexed eligible metric = CheckpointScan.indexed eligible score := by
  apply run_eq_rational
  intro i hi
  exact decoded i (by simpa [CheckpointScan.chronological] using hi)

theorem indexed_eq_firstMinimum {k : Nat} (eligible : Finset (Fin k))
    (metric : Fin k → Word binary64) (score : Fin k → Rat)
    (decoded : ∀ i ∈ eligible, toRat (metric i) = some (score i)) :
    indexed eligible metric =
      ExperimentComparisons.firstIndex (ExperimentComparisons.minimizers eligible score) :=
  (indexed_eq_rational eligible metric score decoded).trans
    (CheckpointScan.indexed_eq_firstMinimum eligible score)

/-- The initial source sentinel is a raw positive-infinity encoding, not a
large finite rational or an absent word. -/
def positiveInfinity : Word binary64 := BinaryFloat.Examples.infinity64 .positive

theorem positiveInfinity_bits : positiveInfinity.toNat = 0x7ff0000000000000 :=
  BinaryFloat.Examples.infinity64_words.1

theorem positiveInfinity_no_value : toRat positiveInfinity = none :=
  (BinaryFloat.Examples.infinity64_spec .positive).2

theorem positiveInfinity_unpacked :
    Float.Model.UnpackedFloat.unpack binary64 positiveInfinity = .infinity .positive := by
  rfl

/-- Every finite observation, including both zeros and negative values,
strictly improves the initial positive-infinity incumbent in the pure model. -/
theorem lt_positiveInfinity (word : Word binary64) (q : Rat)
    (decoded : toRat word = some q) : lt64 word positiveInfinity = true := by
  have hf := (BinaryFloat.finite_iff word).mp
    ((BinaryFloat.toRat_some_iff word).mp ⟨q, decoded⟩)
  have hmax : Float.Model.UnpackedFloat.unpackExponent word ≠ -1#11 := by
    intro h
    apply (ne_of_lt hf)
    exact congrArg BitVec.toNat h
  have hmax' : Float.Model.UnpackedFloat.unpackExponent word ≠ 2047#11 := hmax
  unfold lt64
  rw [positiveInfinity_unpacked]
  by_cases he : Float.Model.UnpackedFloat.unpackExponent word = 0#11
  · by_cases hm : Float.Model.UnpackedFloat.unpackMantissa word = 0#52
    · simp [Float.Model.UnpackedFloat.unpack, Float.Model.UnpackedFloat.lt,
        Float.Model.UnpackedFloat.compare, he, hm]
    · simp [Float.Model.UnpackedFloat.unpack, Float.Model.UnpackedFloat.lt,
        Float.Model.UnpackedFloat.compare, he, hm]
  · simp [Float.Model.UnpackedFloat.unpack, Float.Model.UnpackedFloat.lt,
      Float.Model.UnpackedFloat.compare, hmax', he]

structure Incumbent (α : Type*) where
  word : Word binary64
  payload : Option α
  deriving DecidableEq

def initial : Incumbent α := ⟨positiveInfinity, none⟩

def update (metric : α → Word binary64) (best : Incumbent α) (current : α) : Incumbent α :=
  if lt64 (metric current) best.word then ⟨metric current, some current⟩ else best

def fromInfinity (metric : α → Word binary64) (observations : List α) : Incumbent α :=
  observations.foldl (update metric) initial

def ofOption (metric : α → Word binary64) : Option α → Incumbent α
  | none => initial
  | some a => ⟨metric a, some a⟩

private theorem update_ofOption (metric : α → Word binary64)
    (best : Option α) (current : α) (q : Rat)
    (decoded : toRat (metric current) = some q) :
    update metric (ofOption metric best) current =
      ofOption metric (combine metric best (some current)) := by
  cases best with
  | none =>
      simp [update, ofOption, initial, combine, lt_positiveInfinity _ q decoded]
  | some previous =>
      by_cases improve : lt64 (metric current) (metric previous) = true <;>
        simp [update, ofOption, combine, prefer, improve]

private theorem foldl_ofOption (metric : α → Word binary64) (score : α → Rat)
    (observations : List α) (best : Option α)
    (decoded : ∀ a ∈ observations, toRat (metric a) = some (score a)) :
    observations.foldl (update metric) (ofOption metric best) =
      ofOption metric
        (observations.foldl (fun old current => combine metric old (some current)) best) := by
  induction observations generalizing best with
  | nil => rfl
  | cons a rest ih =>
      have ha := decoded a (by simp)
      have hr : ∀ b ∈ rest, toRat (metric b) = some (score b) :=
        fun b h => decoded b (List.mem_cons_of_mem a h)
      simpa only [List.foldl_cons, update_ofOption metric best a (score a) ha]
        using ih (combine metric best (some a)) hr

theorem fromInfinity_eq_run (metric : α → Word binary64) (score : α → Rat)
    (observations : List α)
    (decoded : ∀ a ∈ observations, toRat (metric a) = some (score a)) :
    fromInfinity metric observations = ofOption metric (run metric observations) :=
  foldl_ofOption metric score observations none decoded

/-- The raw sentinel scan agrees with rational strict selection and retains
the selected original word and its complete payload in the same incumbent. -/
theorem fromInfinity_eq_rational (metric : α → Word binary64) (score : α → Rat)
    (observations : List α)
    (decoded : ∀ a ∈ observations, toRat (metric a) = some (score a)) :
    fromInfinity metric observations = ofOption metric (CheckpointScan.run score observations) := by
  rw [fromInfinity_eq_run metric score observations decoded,
    run_eq_rational metric score observations decoded]

def checkFinite (metric : α → Word binary64) (observations : List α) : Bool :=
  observations.all fun a => (toRat (metric a)).isSome

/-- Reject a nonfinite input without dropping rows or giving its word a
numerical default. An accepted empty list retains the explicit sentinel. -/
def checkedRun (metric : α → Word binary64) (observations : List α) : Option (Incumbent α) :=
  if checkFinite metric observations then some (fromInfinity metric observations) else none

theorem checkedRun_eq_rational (metric : α → Word binary64) (score : α → Rat)
    (observations : List α)
    (decoded : ∀ a ∈ observations, toRat (metric a) = some (score a)) :
    checkedRun metric observations = some (ofOption metric (CheckpointScan.run score observations)) := by
  have checked : checkFinite metric observations = true := by
    apply List.all_eq_true.mpr
    intro a ha
    simp [decoded a ha]
  simp [checkedRun, checked, fromInfinity_eq_rational metric score observations decoded]

theorem checkedRun_rejects (metric : α → Word binary64) (observations : List α)
    (a : α) (member : a ∈ observations) (exceptional : toRat (metric a) = none) :
    checkedRun metric observations = none := by
  have unchecked : checkFinite metric observations ≠ true := by
    intro checked
    have ha := List.all_eq_true.mp checked a member
    simp [exceptional] at ha
  simp [checkedRun, unchecked]

def checkedIndexed {k : Nat} (eligible : Finset (Fin k))
    (metric : Fin k → Word binary64) : Option (Incumbent (Fin k)) :=
  checkedRun metric (CheckpointScan.chronological eligible)

theorem checkedIndexed_eq_rational {k : Nat} (eligible : Finset (Fin k))
    (metric : Fin k → Word binary64) (score : Fin k → Rat)
    (decoded : ∀ i ∈ eligible, toRat (metric i) = some (score i)) :
    checkedIndexed eligible metric = some (ofOption metric (CheckpointScan.indexed eligible score)) := by
  apply checkedRun_eq_rational
  intro i hi
  exact decoded i (by simpa [CheckpointScan.chronological] using hi)

end AdamW.BinaryCheckpointScan
