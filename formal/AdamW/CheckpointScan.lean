import AdamW.ExperimentComparisons
import Mathlib.Data.Finset.Sort

/-! The strict checkpoint update in the released main.lua, on finite rational
interpretations of supplied scalar values. The complete payload is retained on
an update; equality keeps the earlier payload. Native scalar comparison and
the production of the supplied values are separate refinement obligations. -/

namespace AdamW.CheckpointScan

variable {α : Type*}

def prefer (score : α → Rat) (earlier later : α) : α :=
  if score later < score earlier then later else earlier

theorem prefer_assoc (score : α → Rat) (a b c : α) :
    prefer score (prefer score a b) c = prefer score a (prefer score b c) := by
  unfold prefer
  split_ifs <;> first | rfl | (exfalso; linarith)

def combine (score : α → Rat) : Option α → Option α → Option α
  | none, b => b
  | some a, none => some a
  | some a, some b => some (prefer score a b)

@[simp] theorem combine_none_left (score : α → Rat) (b : Option α) :
    combine score none b = b := rfl

@[simp] theorem combine_none_right (score : α → Rat) (a : Option α) :
    combine score a none = a := by cases a <;> rfl

theorem combine_assoc (score : α → Rat) (a b c : Option α) :
    combine score (combine score a b) c = combine score a (combine score b c) := by
  cases a <;> cases b <;> cases c <;> simp [combine, prefer_assoc]

def recursive (score : α → Rat) : List α → Option α
  | [] => none
  | a :: rest => combine score (some a) (recursive score rest)

/-- `none` represents the initial positive-infinity sentinel on finite inputs. -/
def run (score : α → Rat) (observations : List α) : Option α :=
  observations.foldl (fun best current => combine score best (some current)) none

theorem foldl_eq_combine (score : α → Rat) (observations : List α) (best : Option α) :
    observations.foldl (fun old current => combine score old (some current)) best =
      combine score best (recursive score observations) := by
  induction observations generalizing best with
  | nil => simp [recursive]
  | cons a rest ih =>
      rw [List.foldl_cons, ih, combine_assoc]
      rfl

theorem run_eq_recursive (score : α → Rat) (observations : List α) :
    run score observations = recursive score observations := by
  simp [run, foldl_eq_combine]

theorem recursive_none_iff (score : α → Rat) (observations : List α) :
    recursive score observations = none ↔ observations = [] := by
  cases observations with
  | nil => simp [recursive]
  | cons a rest =>
      cases hr : recursive score rest <;> simp [recursive, hr, combine]

theorem run_none_iff (score : α → Rat) (observations : List α) :
    run score observations = none ↔ observations = [] := by
  rw [run_eq_recursive, recursive_none_iff]

/-- An original occurrence is returned, all values are no smaller, and every
earlier occurrence is strictly larger. This states the tie policy as well as
the minimum; it does not choose a new reporting payload from a later row. -/
def IsFirstMinimum (score : α → Rat) (observations : List α) (chosen : α) : Prop :=
  ∃ before after, observations = before ++ chosen :: after ∧
    (∀ x ∈ observations, score chosen ≤ score x) ∧
    (∀ x ∈ before, score chosen < score x)

theorem recursive_firstMinimum (score : α → Rat) (observations : List α) (chosen : α)
    (accepted : recursive score observations = some chosen) :
    IsFirstMinimum score observations chosen := by
  induction observations generalizing chosen with
  | nil => simp [recursive] at accepted
  | cons a rest ih =>
      cases hr : recursive score rest with
      | none =>
          have empty := (recursive_none_iff score rest).mp hr
          subst rest
          simp only [recursive, combine, Option.some.injEq] at accepted
          subst chosen
          exact ⟨[], [], rfl, by simp, by simp⟩
      | some b =>
          obtain ⟨before, after, split, lower, earlier⟩ := ih b hr
          have eq : prefer score a b = chosen := by
            simpa only [recursive, hr, combine, Option.some.injEq] using accepted
          by_cases improve : score b < score a
          · have chosen_eq : b = chosen := by simpa [prefer, improve] using eq
            clear eq accepted
            subst chosen
            refine ⟨a :: before, after, by simp [split], ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact improve.le
              · exact lower x hx
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact improve
              · exact earlier x hx
          · have chosen_eq : a = chosen := by simpa [prefer, improve] using eq
            clear eq accepted
            subst chosen
            refine ⟨[], rest, rfl, ?_, by simp⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact le_rfl
            · exact (le_of_not_gt improve).trans (lower x hx)

theorem run_firstMinimum (score : α → Rat) (observations : List α) (chosen : α)
    (accepted : run score observations = some chosen) :
    IsFirstMinimum score observations chosen :=
  recursive_firstMinimum score observations chosen ((run_eq_recursive _ _).symm.trans accepted)

theorem IsFirstMinimum.mem {score : α → Rat} {observations : List α} {chosen : α}
    (h : IsFirstMinimum score observations chosen) : chosen ∈ observations := by
  obtain ⟨before, after, split, _, _⟩ := h
  simp [split]

theorem IsFirstMinimum.le_ties [LinearOrder α] {score : α → Rat}
    {observations : List α} {chosen : α}
    (h : IsFirstMinimum score observations chosen)
    (ordered : observations.Pairwise (· ≤ ·)) (x : α) (hx : x ∈ observations)
    (tie : score x = score chosen) : chosen ≤ x := by
  obtain ⟨before, after, split, _, earlier⟩ := h
  rw [split, List.pairwise_append, List.pairwise_cons] at ordered
  have location : x ∈ before ∨ x = chosen ∨ x ∈ after := by simpa [split] using hx
  rcases location with hb | rfl | ha
  · have impossible := earlier x hb
    rw [tie] at impossible
    exact (lt_irrefl _ impossible).elim
  · exact le_rfl
  · exact ordered.2.1.1 x ha

open ExperimentComparisons

/-- Enumerate the declared domain in chronological order without an opaque
sorting reduction in the finite checker. -/
def chronological {k : Nat} (eligible : Finset (Fin k)) : List (Fin k) :=
  (List.finRange k).filter fun i => decide (i ∈ eligible)

theorem chronological_eq_sort {k : Nat} (eligible : Finset (Fin k)) :
    chronological eligible = eligible.sort (· ≤ ·) := by
  symm
  exact eligible.sortedLT_sort.eq_of_mem_iff
    (((List.sortedLT_finRange k).pairwise.filter (fun i => decide (i ∈ eligible))).sortedLT)
    (by simp [chronological])

/-- Eligibility is supplied explicitly; chronological indices determine order. -/
def indexed {k : Nat} (eligible : Finset (Fin k)) (score : Fin k → Rat) : Option (Fin k) :=
  run score (chronological eligible)

theorem indexed_eq_firstMinimum {k : Nat} (eligible : Finset (Fin k))
    (score : Fin k → Rat) :
    indexed eligible score = firstIndex (minimizers eligible score) := by
  unfold indexed
  rw [chronological_eq_sort]
  cases hr : run score (eligible.sort (· ≤ ·)) with
  | none =>
      have empty := (run_none_iff score _).mp hr
      have setEmpty : eligible = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        have hm := (eligible.mem_sort (· ≤ ·)).mpr ha
        simp [empty] at hm
      simp [setEmpty, minimizers, firstIndex]
  | some chosen =>
      have hf := run_firstMinimum score _ chosen hr
      have hm : chosen ∈ eligible := (eligible.mem_sort (· ≤ ·)).mp hf.mem
      have lower : ∀ x ∈ eligible, score chosen ≤ score x := by
        intro x hx
        exact hf.choose_spec.choose_spec.2.1 x ((eligible.mem_sort (· ≤ ·)).mpr hx)
      have minimum : IsMinimizer eligible score chosen := ⟨hm, lower⟩
      symm
      apply (firstIndex_eq_some_iff _ _).mpr
      refine ⟨(mem_minimizers_iff _ _ _).mpr minimum, ?_⟩
      intro x hx
      have hx' := (mem_minimizers_iff _ _ _).mp hx
      exact hf.le_ties (eligible.pairwise_sort (· ≤ ·)) x
        ((eligible.mem_sort (· ≤ ·)).mpr hx'.1)
        (le_antisymm (hx'.2 chosen hm) (lower x hx'.1))

theorem indexed_curve_selection {n classes k : Nat} {unit : BudgetUnit}
    {expected : EvaluationSet n classes} {plan : CheckpointPlan unit k}
    (curve : Curve expected plan) (metric : ClassificationMetric) :
    indexed plan.eligible (curve.rate metric) = curve.selectedCheckpoint metric :=
  indexed_eq_firstMinimum _ _

/-- Check every strict comparison on the declared finite domain, including
equalities through both directions. Neither approximate equality nor a tolerance
is substituted for the strict checkpoint update. -/
def checkOrder {k : Nat} (eligible : Finset (Fin k))
    (supplied exact : Fin k → Rat) : Bool :=
  ((chronological eligible).all fun i => (chronological eligible).all fun j =>
    decide (supplied i < supplied j ↔ exact i < exact j))

theorem checkOrder_iff {k : Nat} (eligible : Finset (Fin k))
    (supplied exact : Fin k → Rat) :
    checkOrder eligible supplied exact = true ↔
      ∀ i ∈ eligible, ∀ j ∈ eligible, supplied i < supplied j ↔ exact i < exact j := by
  have mem : ∀ i, i ∈ chronological eligible ↔ i ∈ eligible := by
    intro i
    simp [chronological]
  simp only [checkOrder, List.all_eq_true, decide_eq_true_eq, mem]

theorem indexed_eq_of_checkOrder {k : Nat} (eligible : Finset (Fin k))
    (supplied exact : Fin k → Rat) (checked : checkOrder eligible supplied exact = true) :
    indexed eligible supplied = indexed eligible exact := by
  have order := (checkOrder_iff _ _ _).mp checked
  rw [indexed_eq_firstMinimum, indexed_eq_firstMinimum]
  congr 1
  ext i
  rw [mem_minimizers_iff, mem_minimizers_iff]
  constructor
  · rintro ⟨hi, lower⟩
    refine ⟨hi, fun j hj => ?_⟩
    apply le_of_not_gt
    intro hji
    exact (not_lt_of_ge (lower j hj)) ((order j hj i hi).mpr hji)
  · rintro ⟨hi, lower⟩
    refine ⟨hi, fun j hj => ?_⟩
    apply le_of_not_gt
    intro hji
    exact (not_lt_of_ge (lower j hj)) ((order j hj i hi).mp hji)

theorem indexed_curve_of_checkOrder {n classes k : Nat} {unit : BudgetUnit}
    {expected : EvaluationSet n classes} {plan : CheckpointPlan unit k}
    (curve : Curve expected plan) (metric : ClassificationMetric)
    (supplied : Fin k → Rat)
    (checked : checkOrder plan.eligible supplied (curve.rate metric) = true) :
    indexed plan.eligible supplied = curve.selectedCheckpoint metric := by
  rw [indexed_eq_of_checkOrder _ _ _ checked, indexed_curve_selection]

end AdamW.CheckpointScan
