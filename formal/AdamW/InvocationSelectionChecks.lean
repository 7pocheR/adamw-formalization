import AdamW.InvocationSelection
import AdamW.EmpiricalSelectionChecks

/-! Synthetic finite invocation fixtures. Supplied statuses are not authenticated
execution facts. Original words are retained even when their values coincide. -/

namespace AdamW.InvocationSelection.Checks

open MetricArithmetic ExperimentComparisons EmpiricalBatches.Checks

def entries (i : Fin 2) : ResultEntry (RawCapture 2) where
  status := .complete
  payload := some ⟨nat64 (21 + i.val), EmpiricalSelection.Checks.captures i⟩

def chosen := select expected 21 22 entries

theorem resumed_interval_and_pair :
    chosen.map (fun s => (s.selection.index.val, s.selection.epoch,
      s.epochWord, s.selection.pair.top5.exact)) = some (0, 21, nat64 21, (100 / 3 : Rat)) := by
  decide +kernel

/-- A payload on a failed original slot does not make the invocation complete. -/
theorem failed_payload_rejected :
    (select expected 21 22 (fun i : Fin 2 =>
      if i = 1 then { entries i with status := .failed } else entries i)).isSome = false := by
  decide +kernel

theorem missing_final_slot_rejected :
    (projectRaw 21 22 (fun i : Fin 2 =>
      if i = 1 then { entries i with payload := none } else entries i)).isSome = false := by
  decide +kernel

def wrongEpoch (word : Scalar) (i : Fin 2) : ResultEntry (RawCapture 2) :=
  if i = 1 then ⟨.complete, some ⟨word, EmpiricalSelection.Checks.captures i⟩⟩ else entries i

theorem repeated_word_rejected :
    (projectRaw 21 22 (wrongEpoch (nat64 21))).isSome = false := by decide +kernel

theorem fractional_word_rejected :
    (projectRaw 21 22 (wrongEpoch (div64 (nat64 1) (nat64 2)))).isSome = false := by
  decide +kernel

theorem negative_word_rejected :
    (projectRaw 21 22 (wrongEpoch (sub64 (nat64 0) (nat64 1)))).isSome = false := by
  decide +kernel

def positiveInfinity : Scalar := 0x7ff0000000000000#64
def negativeZero : Scalar := 0x8000000000000000#64

theorem infinite_word_rejected :
    (projectRaw 21 22 (wrongEpoch positiveInfinity)).isSome = false := by decide +kernel

def zeroEntries (i : Fin 2) : ResultEntry (RawCapture 2) where
  status := .complete
  payload := some ⟨if i = 0 then negativeZero else nat64 1,
    EmpiricalSelection.Checks.capture (decide (i = 1)) i.val⟩

theorem signed_zero_word_retained :
    (select expected 0 1 zeroEntries).map (fun s => (s.selection.epoch, s.epochWord)) =
      some (0, negativeZero) := by decide +kernel

theorem empty_interval_has_no_selection :
    (select expected 23 22 (fun i => (Fin.elim0 i : ResultEntry (RawCapture 2)))).isSome = false := by
  decide +kernel

end AdamW.InvocationSelection.Checks
