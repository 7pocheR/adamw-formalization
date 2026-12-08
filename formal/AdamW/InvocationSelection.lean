import AdamW.EmpiricalSelection

/-! Complete finite epoch intervals for the strict paired checkpoint policy.
The declared start and end determine every eligible slot. Original completion
statuses, payloads and binary64 epoch words are checked and retained. This
specializes the finite policy used by the released main.lua loop; it does not
interpret that whole Lua file or authenticate the supplied invocation. -/

namespace AdamW.InvocationSelection

open ExperimentComparisons EmpiricalClassification

variable {n classes batches : Nat}

def count (startEpoch endEpoch : Nat) : Nat := endEpoch + 1 - startEpoch

def epochAt (startEpoch endEpoch : Nat) (i : Fin (count startEpoch endEpoch)) : Nat :=
  startEpoch + i.val

theorem epoch_domain (startEpoch endEpoch epoch : Nat) :
    (∃ i : Fin (count startEpoch endEpoch), epochAt startEpoch endEpoch i = epoch) ↔
      startEpoch ≤ epoch ∧ epoch ≤ endEpoch := by
  constructor
  · rintro ⟨i, hi⟩
    have bound := i.isLt
    simp only [count, epochAt] at *
    omega
  · rintro ⟨lo, hi⟩
    refine ⟨⟨epoch - startEpoch, ?_⟩, ?_⟩
    · unfold count
      omega
    · unfold epochAt
      dsimp
      omega

theorem count_zero_iff (startEpoch endEpoch : Nat) :
    count startEpoch endEpoch = 0 ↔ endEpoch < startEpoch := by
  unfold count
  omega

/-- Every epoch of this invocation participates in the source's top-1 scan. -/
def plan (startEpoch endEpoch : Nat) : CheckpointPlan .epochs (count startEpoch endEpoch) where
  budget i := (epochAt startEpoch endEpoch i : Rat)
  budget_nonneg i := Nat.cast_nonneg _
  budget_monotone := by
    intro i j hij
    change ((startEpoch + i.val : Nat) : Rat) ≤ ((startEpoch + j.val : Nat) : Rat)
    exact_mod_cast Nat.add_le_add_left (show i.val ≤ j.val from hij) startEpoch
  eligible := Finset.univ

@[simp] theorem plan_eligible (startEpoch endEpoch : Nat) :
    (plan startEpoch endEpoch).eligible = Finset.univ := rfl

@[simp] theorem plan_budget (startEpoch endEpoch : Nat)
    (i : Fin (count startEpoch endEpoch)) :
    (plan startEpoch endEpoch).budget i = (epochAt startEpoch endEpoch i : Rat) := rfl

/-- The natural epoch in data is declared metadata; epochWord is the original
numerical capture. Checking relates them without replacing its raw bits. -/
structure RawCapture (batches : Nat) where
  epochWord : MetricArithmetic.Scalar
  data : EmpiricalSelection.Capture batches

def readEntry (epoch : Nat) (entry : ResultEntry (RawCapture batches)) :
    Option (RawCapture batches) := do
  let raw ← entry.acceptedValue
  if raw.data.epoch = epoch ∧ BinaryFloat.toRat raw.epochWord = some (epoch : Rat)
    then some raw else none

theorem readEntry_eq_some (epoch : Nat) (entry : ResultEntry (RawCapture batches))
    (raw : RawCapture batches) :
    readEntry epoch entry = some raw ↔
      entry.status = .complete ∧ entry.payload = some raw ∧
      raw.data.epoch = epoch ∧ BinaryFloat.toRat raw.epochWord = some (epoch : Rat) := by
  classical
  by_cases hs : entry.status = .complete
  · cases hp : entry.payload with
    | none => simp [readEntry, ResultEntry.acceptedValue, hs, hp]
    | some actual =>
        by_cases same : actual = raw
        · subst raw
          by_cases he : actual.data.epoch = epoch ∧
              BinaryFloat.toRat actual.epochWord = some (epoch : Rat) <;>
            simp [readEntry, ResultEntry.acceptedValue, hs, hp, he]
        · by_cases he : actual.data.epoch = epoch ∧
              BinaryFloat.toRat actual.epochWord = some (epoch : Rat) <;>
            simp [readEntry, ResultEntry.acceptedValue, hs, hp, he, same]
  · simp [readEntry, ResultEntry.acceptedValue, hs]

def projectRaw (startEpoch endEpoch : Nat)
    (entries : Fin (count startEpoch endEpoch) → ResultEntry (RawCapture batches)) :
    Option (Fin (count startEpoch endEpoch) → RawCapture batches) :=
  collectFin fun i => readEntry (epochAt startEpoch endEpoch i) (entries i)

theorem projectRaw_eq_some (startEpoch endEpoch : Nat)
    (entries : Fin (count startEpoch endEpoch) → ResultEntry (RawCapture batches))
    (raw : Fin (count startEpoch endEpoch) → RawCapture batches) :
    projectRaw startEpoch endEpoch entries = some raw ↔
      ∀ i, (entries i).status = .complete ∧ (entries i).payload = some (raw i) ∧
        (raw i).data.epoch = epochAt startEpoch endEpoch i ∧
        BinaryFloat.toRat (raw i).epochWord = some (epochAt startEpoch endEpoch i : Rat) := by
  simp only [projectRaw, collectFin_eq_some, readEntry_eq_some]

structure Selected (n classes startEpoch endEpoch : Nat) where
  selection : EmpiricalSelection.Selected n classes (count startEpoch endEpoch)
  epochWord : MetricArithmetic.Scalar

/-- No missing or failed slot is dropped. Top-1 chooses a whole accepted pair,
and the selected original epoch word is returned alongside it. -/
def select (expected : EvaluationSet n classes) (startEpoch endEpoch : Nat)
    (entries : Fin (count startEpoch endEpoch) → ResultEntry (RawCapture batches)) :
    Option (Selected n classes startEpoch endEpoch) := do
  let raw ← projectRaw startEpoch endEpoch entries
  let chosen ← EmpiricalSelection.select expected startEpoch (plan startEpoch endEpoch)
    (fun i => (raw i).data)
  pure ⟨chosen, (raw chosen.index).epochWord⟩

theorem select_sound (expected : EvaluationSet n classes) (startEpoch endEpoch : Nat)
    (entries : Fin (count startEpoch endEpoch) → ResultEntry (RawCapture batches))
    (selected : Selected n classes startEpoch endEpoch)
    (accepted : select expected startEpoch endEpoch entries = some selected) :
    ∃ raw, projectRaw startEpoch endEpoch entries = some raw ∧
      EmpiricalSelection.select expected startEpoch (plan startEpoch endEpoch)
        (fun i => (raw i).data) = some selected.selection ∧
      selected.epochWord = (raw selected.selection.index).epochWord := by
  unfold select at accepted
  cases hr : projectRaw startEpoch endEpoch entries with
  | none => simp [hr] at accepted
  | some raw =>
      simp only [hr, Bind.bind, Pure.pure, Option.bind] at accepted
      cases hs : EmpiricalSelection.select expected startEpoch (plan startEpoch endEpoch)
          (fun i => (raw i).data) with
      | none => simp [hs] at accepted
      | some chosen =>
          simp only [hs, Bind.bind, Pure.pure, Option.bind] at accepted
          cases Option.some.inj accepted
          exact ⟨raw, rfl, hs, rfl⟩

theorem complete_interval (expected : EvaluationSet n classes) (startEpoch endEpoch : Nat)
    (entries : Fin (count startEpoch endEpoch) → ResultEntry (RawCapture batches))
    (selected : Selected n classes startEpoch endEpoch)
    (accepted : select expected startEpoch endEpoch entries = some selected)
    (epoch : Nat) (lo : startEpoch ≤ epoch) (hi : epoch ≤ endEpoch) :
    ∃ i raw, epochAt startEpoch endEpoch i = epoch ∧
      (entries i).status = .complete ∧ (entries i).payload = some raw ∧
      raw.data.epoch = epoch ∧ BinaryFloat.toRat raw.epochWord = some (epoch : Rat) := by
  obtain ⟨raw, hr, _hs, _word⟩ := select_sound _ _ _ _ _ accepted
  obtain ⟨i, he⟩ := (epoch_domain _ _ _).mpr ⟨lo, hi⟩
  have facts := (projectRaw_eq_some _ _ _ _).mp hr i
  exact ⟨i, raw i, he, facts.1, facts.2.1, he ▸ facts.2.2.1, he ▸ facts.2.2.2⟩

theorem selected_original (expected : EvaluationSet n classes) (startEpoch endEpoch : Nat)
    (entries : Fin (count startEpoch endEpoch) → ResultEntry (RawCapture batches))
    (selected : Selected n classes startEpoch endEpoch)
    (accepted : select expected startEpoch endEpoch entries = some selected) :
    ∃ raw, (entries selected.selection.index).status = .complete ∧
      (entries selected.selection.index).payload = some raw ∧
      selected.epochWord = raw.epochWord ∧
      BinaryFloat.toRat selected.epochWord = some (selected.selection.epoch : Rat) ∧
      EmpiricalSelection.projectPair expected raw.data = some selected.selection.pair := by
  obtain ⟨raw, hr, hs, word⟩ := select_sound _ _ _ _ _ accepted
  have facts := (projectRaw_eq_some _ _ _ _).mp hr selected.selection.index
  have original := EmpiricalSelection.selected_original_pair _ _ _ _ _ hs
  refine ⟨raw selected.selection.index, facts.1, facts.2.1, word, ?_, original.2⟩
  rw [word, facts.2.2.2]
  exact congrArg (fun epoch : Nat => some (epoch : Rat))
    (facts.2.2.1.symm.trans original.1)

theorem selected_interval (expected : EvaluationSet n classes) (startEpoch endEpoch : Nat)
    (entries : Fin (count startEpoch endEpoch) → ResultEntry (RawCapture batches))
    (selected : Selected n classes startEpoch endEpoch)
    (accepted : select expected startEpoch endEpoch entries = some selected) :
    startEpoch ≤ selected.selection.epoch ∧ selected.selection.epoch ≤ endEpoch := by
  obtain ⟨raw, _hr, hs, _word⟩ := select_sound _ _ _ _ _ accepted
  obtain ⟨_pairs, _hp, _all, _hi, epoch, _pair, _guard⟩ :=
    EmpiricalSelection.select_sound _ _ _ _ _ hs
  apply (epoch_domain _ _ _).mp
  exact ⟨selected.selection.index, epoch.symm⟩

theorem selected_minimum (expected : EvaluationSet n classes) (startEpoch endEpoch : Nat)
    (entries : Fin (count startEpoch endEpoch) → ResultEntry (RawCapture batches))
    (selected : Selected n classes startEpoch endEpoch)
    (accepted : select expected startEpoch endEpoch entries = some selected) :
    ∃ raw pairs, projectRaw startEpoch endEpoch entries = some raw ∧
      EmpiricalSelection.projectRun expected startEpoch (fun i => (raw i).data) = some pairs ∧
      (∀ i, selected.selection.pair.top1.value ≤ (pairs i).top1.value) ∧
      (∀ i, (pairs i).top1.value = selected.selection.pair.top1.value →
        selected.selection.index ≤ i) := by
  obtain ⟨raw, hr, hs, _word⟩ := select_sound _ _ _ _ _ accepted
  obtain ⟨pairs, hp, _member, lower, first⟩ :=
    EmpiricalSelection.selected_minimum _ _ _ _ _ hs
  exact ⟨raw, pairs, hr, hp, fun i => lower i (Finset.mem_univ _),
    fun i => first i (Finset.mem_univ _)⟩

theorem selected_budget (expected : EvaluationSet n classes) (startEpoch endEpoch : Nat)
    (entries : Fin (count startEpoch endEpoch) → ResultEntry (RawCapture batches))
    (selected : Selected n classes startEpoch endEpoch)
    (accepted : select expected startEpoch endEpoch entries = some selected) :
    (plan startEpoch endEpoch).budget selected.selection.index =
      (selected.selection.epoch : Rat) := by
  obtain ⟨raw, _hr, hs, _word⟩ := select_sound _ _ _ _ _ accepted
  obtain ⟨_pairs, _hp, _all, _hi, epoch, _pair, _guard⟩ :=
    EmpiricalSelection.select_sound _ _ _ _ _ hs
  exact congrArg (fun e : Nat => (e : Rat)) epoch.symm

theorem empty_interval (expected : EvaluationSet n classes) (startEpoch endEpoch : Nat)
    (entries : Fin (count startEpoch endEpoch) → ResultEntry (RawCapture batches))
    (empty : endEpoch < startEpoch) : select expected startEpoch endEpoch entries = none := by
  cases h : select expected startEpoch endEpoch entries with
  | none => rfl
  | some selected =>
      have bounds := selected_interval _ _ _ _ _ h
      omega

end AdamW.InvocationSelection
