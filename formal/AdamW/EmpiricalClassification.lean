import AdamW.EmpiricalTensor
import AdamW.Scoring

/-!
Finite projection from complete supplied tensor storage to the shared
classification types. Native class numbers are decoded, never rounded or
reordered. These checks establish relationships among supplied values only.
-/

namespace AdamW.EmpiricalClassification

open EmpiricalTensor

variable {n classes : Nat}

/-- A finite family is present only when every indexed value is present. -/
def collectFin {α : Fin n → Type} (f : (i : Fin n) → Option (α i)) :
    Option ((i : Fin n) → α i) :=
  if h : ∀ i, (f i).isSome = true then
    some (fun i => (f i).get (h i))
  else none

theorem collectFin_eq_some {α : Fin n → Type} (f : (i : Fin n) → Option (α i))
    (values : (i : Fin n) → α i) :
    collectFin f = some values ↔ ∀ i, f i = some (values i) := by
  unfold collectFin
  split_ifs with h
  · constructor
    · intro accepted i
      have hi := congrFun (Option.some.inj accepted) i
      rw [← hi]
      exact (Option.some_get (h i)).symm
    · intro hv
      apply congrArg some
      funext i
      simp [hv i]
  · constructor
    · intro accepted
      cases accepted
    · intro hv
      exact False.elim (h (fun i => by simp [hv i]))

/-- Errors remain in the original reader/scan result; this projection requires
success at every requested position. It is not a wire diagnostic formatter. -/
def nativeValue (tensor : Tensor) (classes : Nat) (index : List Nat) :
    Option (Fin classes) :=
  match nativeRead tensor classes index with
  | .ok value => some value
  | .error _ => none

theorem nativeValue_eq_some (tensor : Tensor) (index : List Nat) (value : Fin classes) :
    nativeValue tensor classes index = some value ↔
      nativeRead tensor classes index = .ok value := by
  cases h : nativeRead tensor classes index <;> simp [nativeValue, h]

def targetValues (tensor : Tensor) (n classes : Nat) : Option (Fin n → Fin classes) :=
  collectFin (fun i => nativeValue tensor classes [i.val])

def rankValues (tensor : Tensor) (n classes : Nat) :
    Option (Fin n → Fin 5 → Fin classes) :=
  collectFin (fun i => collectFin (fun k => nativeValue tensor classes [i.val, k.val]))

theorem targetValues_eq_some (tensor : Tensor) (values : Fin n → Fin classes) :
    targetValues tensor n classes = some values ↔
      ∀ i, nativeRead tensor classes [i.val] = .ok (values i) := by
  simp only [targetValues, collectFin_eq_some, nativeValue_eq_some]

theorem rankValues_eq_some (tensor : Tensor) (values : Fin n → Fin 5 → Fin classes) :
    rankValues tensor n classes = some values ↔
      ∀ i k, nativeRead tensor classes [i.val, k.val] = .ok (values i k) := by
  simp only [rankValues, collectFin_eq_some, nativeValue_eq_some]

/-- Finite storage, role and layout checks, independent of any metric. -/
def BatchDomain (n : Nat) (targets ranks : Tensor) : Prop :=
  WellFormed targets ∧ WellFormed ranks ∧
  RoleCompatible targets.descriptor (.targets n) ∧
  RoleCompatible ranks.descriptor (.ranks n) ∧
  Contiguous targets ∧ Contiguous ranks

instance (targets ranks : Tensor) : Decidable (BatchDomain n targets ranks) := by
  unfold BatchDomain
  infer_instance

/-- Preserve the supplied ranks after checking all labels and within-row
distinctness. The expected evaluation set supplies identifiers and labels. -/
def projectPredictions (set : EvaluationSet n classes) (targets ranks : Tensor) :
    Option (RankedPredictions n classes) :=
  if BatchDomain n targets ranks then
    match targetValues targets n classes, rankValues ranks n classes with
    | some labels, some indices =>
        if labels = set.target then
          if hd : ∀ i, Function.Injective (indices i) then
            some ⟨indices, hd⟩
          else none
        else none
    | _, _ => none
  else none

theorem projectPredictions_eq_some (set : EvaluationSet n classes)
    (targets ranks : Tensor) (predictions : RankedPredictions n classes) :
    projectPredictions set targets ranks = some predictions ↔
      BatchDomain n targets ranks ∧
      (∀ i, nativeRead targets classes [i.val] = .ok (set.target i)) ∧
      (∀ i k, nativeRead ranks classes [i.val, k.val] = .ok (predictions.rank i k)) := by
  constructor
  · intro accepted
    unfold projectPredictions at accepted
    split_ifs at accepted with domain
    cases ht : targetValues targets n classes with
    | none => simp [ht] at accepted
    | some labels =>
        cases hr : rankValues ranks n classes with
        | none => simp [ht, hr] at accepted
        | some indices =>
            simp only [ht, hr] at accepted
            split_ifs at accepted with labelsMatch distinct
            have hp := Option.some.inj accepted
            cases hp
            subst labels
            exact ⟨domain, (targetValues_eq_some _ _).mp ht,
              (rankValues_eq_some _ _).mp hr⟩
  · rintro ⟨domain, ht, hr⟩
    have ht' := (targetValues_eq_some targets set.target).mpr ht
    have hr' := (rankValues_eq_some ranks predictions.rank).mpr hr
    simp only [projectPredictions, if_pos domain, ht', hr', if_pos rfl,
      dif_pos predictions.distinct, ite_true]

theorem projectPredictions_target_bytes (set : EvaluationSet n classes)
    (targets ranks : Tensor) (predictions : RankedPredictions n classes)
    (accepted : projectPredictions set targets ranks = some predictions) (i : Fin n) :
    ∃ word : Element targets.descriptor.dtype,
      readElement targets [i.val] = .ok word ∧
      encodeLittleEndian targets.descriptor.dtype.width word.toNat =
        elementBytes targets (address targets.descriptor [i.val]) ∧
      elementRat targets.descriptor.dtype word =
        some ((((set.target i).val : Int) + 1 : Int) : Rat) := by
  exact (nativeRead_sound (((projectPredictions_eq_some _ _ _ _).mp accepted).2.1 i)).2

theorem projectPredictions_rank_bytes (set : EvaluationSet n classes)
    (targets ranks : Tensor) (predictions : RankedPredictions n classes)
    (accepted : projectPredictions set targets ranks = some predictions)
    (i : Fin n) (k : Fin 5) :
    ∃ word : Element ranks.descriptor.dtype,
      readElement ranks [i.val, k.val] = .ok word ∧
      encodeLittleEndian ranks.descriptor.dtype.width word.toNat =
        elementBytes ranks (address ranks.descriptor [i.val, k.val]) ∧
      elementRat ranks.descriptor.dtype word =
        some ((((predictions.rank i k).val : Int) + 1 : Int) : Rat) := by
  exact (nativeRead_sound (((projectPredictions_eq_some _ _ _ _).mp accepted).2.2 i k)).2

theorem projectPredictions_rejects_target (set : EvaluationSet n classes)
    (targets ranks : Tensor) (i : Fin n)
    (mismatch : nativeRead targets classes [i.val] ≠ .ok (set.target i)) :
    projectPredictions set targets ranks = none := by
  cases hp : projectPredictions set targets ranks with
  | none => rfl
  | some predictions =>
      exact False.elim (mismatch (((projectPredictions_eq_some _ _ _ _).mp hp).2.1 i))

theorem projectPredictions_rejects_domain (set : EvaluationSet n classes)
    (targets ranks : Tensor) (invalid : ¬ BatchDomain n targets ranks) :
    projectPredictions set targets ranks = none := by
  simp [projectPredictions, invalid]

theorem projectPredictions_rejects_repetition (set : EvaluationSet n classes)
    (targets ranks : Tensor) (i : Fin n) (a b : Fin 5) (different : a ≠ b)
    (value : Fin classes)
    (ha : nativeRead ranks classes [i.val, a.val] = .ok value)
    (hb : nativeRead ranks classes [i.val, b.val] = .ok value) :
    projectPredictions set targets ranks = none := by
  cases hp : projectPredictions set targets ranks with
  | none => rfl
  | some predictions =>
      have hr := ((projectPredictions_eq_some _ _ _ _).mp hp).2.2
      have ea : predictions.rank i a = value := Except.ok.inj ((hr i a).symm.trans ha)
      have eb : predictions.rank i b = value := Except.ok.inj ((hr i b).symm.trans hb)
      exact False.elim (different (predictions.distinct i (ea.trans eb.symm)))

/-- A tally is used as a valid error count only after complete projection. -/
def top1Tally (set : EvaluationSet n classes) (ranks : Tensor) : Nat :=
  ∑ i : Fin n, if nativeRead ranks classes [i.val, 0] = .ok (set.target i) then 0 else 1

def top5Tally (set : EvaluationSet n classes) (ranks : Tensor) : Nat :=
  ∑ i : Fin n,
    if ∃ k : Fin 5, nativeRead ranks classes [i.val, k.val] = .ok (set.target i)
    then 0 else 1

theorem projected_top1Errors (set : EvaluationSet n classes) (targets ranks : Tensor)
    (predictions : RankedPredictions n classes)
    (accepted : projectPredictions set targets ranks = some predictions) :
    (checkedCounts set predictions).top1Errors = top1Tally set ranks := by
  have hr := ((projectPredictions_eq_some _ _ _ _).mp accepted).2.2
  change top1ErrorCount set predictions = top1Tally set ranks
  unfold top1ErrorCount top1Tally
  apply Finset.sum_congr rfl
  intro i _
  have hri : nativeRead ranks classes [i.val, 0] = .ok (predictions.rank i 0) := by
    simpa using hr i 0
  rw [hri]
  by_cases h : predictions.rank i 0 = set.target i <;> simp [h]

theorem projected_top5Errors (set : EvaluationSet n classes) (targets ranks : Tensor)
    (predictions : RankedPredictions n classes)
    (accepted : projectPredictions set targets ranks = some predictions) :
    (checkedCounts set predictions).top5Errors = top5Tally set ranks := by
  have hr := ((projectPredictions_eq_some _ _ _ _).mp accepted).2.2
  change top5ErrorCount set predictions = top5Tally set ranks
  unfold top5ErrorCount top5Tally
  apply Finset.sum_congr rfl
  intro i _
  simp only [hr i, Except.ok.injEq]
  by_cases h : ∃ k, predictions.rank i k = set.target i
  · have hn : ¬ (∀ k, predictions.rank i k ≠ set.target i) := by
      intro hall
      obtain ⟨k, hk⟩ := h
      exact hall k hk
    simp [h, hn]
  · simp [h, not_exists.mp h]

def projectCounts (set : EvaluationSet n classes) (targets ranks : Tensor) :
    Option ClassificationCounts :=
  (projectPredictions set targets ranks).map (checkedCounts set)

theorem projectCounts_sound (set : EvaluationSet n classes) (targets ranks : Tensor)
    (counts : ClassificationCounts) (accepted : projectCounts set targets ranks = some counts) :
    counts.examples = n ∧ counts.top1Errors = top1Tally set ranks ∧
      counts.top5Errors = top5Tally set ranks := by
  unfold projectCounts at accepted
  cases hp : projectPredictions set targets ranks with
  | none => simp [hp] at accepted
  | some predictions =>
      have hc : checkedCounts set predictions = counts := by simpa [hp] using accepted
      rw [← hc]
      exact ⟨rfl, projected_top1Errors _ _ _ _ hp, projected_top5Errors _ _ _ _ hp⟩

end AdamW.EmpiricalClassification
