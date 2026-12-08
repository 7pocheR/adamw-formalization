import AdamW.MatchedLoss
import Mathlib.Data.List.FinRange

/-!
Permutation of whole supplied batch records preserves their exact rational
aggregate. This does not assert invariance of native floating-point reductions
or of training under reordered optimizer updates. Ordered import checks remain
unchanged.
-/

namespace AdamW.LossPermutation

open MatchedLoss

section BatchRecords

variable {xs ys : List BatchLoss}

theorem totalExamples_perm (h : xs.Perm ys) : totalExamples xs = totalExamples ys := by
  induction h with
  | nil => rfl
  | cons b _ ih => simp only [totalExamples, ih]
  | swap a b bs => simp only [totalExamples, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem weightedTotal_perm (h : xs.Perm ys) : weightedTotal xs = weightedTotal ys := by
  induction h with
  | nil => rfl
  | cons b _ ih => simp only [weightedTotal, ih]
  | swap a b bs => simp only [weightedTotal, add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Validity includes nonemptiness and positivity of every individual size. -/
theorem validBatches_perm (h : xs.Perm ys) : validBatches xs ↔ validBatches ys := by
  constructor
  · intro hx
    refine ⟨?_, fun b hb => hx.2 b (h.mem_iff.mpr hb)⟩
    intro hy
    subst ys
    exact hx.1 h.eq_nil
  · intro hy
    refine ⟨?_, fun b hb => hy.2 b (h.mem_iff.mp hb)⟩
    intro hx
    subst xs
    exact hy.1 h.symm.eq_nil

/-- Equality of the full Option result, without a validity or success premise. -/
theorem meanLoss_perm (h : xs.Perm ys) : meanLoss xs = meanLoss ys := by
  have hv : validBatches xs = validBatches ys := propext (validBatches_perm h)
  unfold meanLoss
  simp only [hv, weightedTotal_perm h, totalExamples_perm h]

theorem meanLoss_perm_none_iff (h : xs.Perm ys) :
    meanLoss xs = none ↔ meanLoss ys = none := by
  rw [meanLoss_perm h]

theorem meanLoss_perm_some_iff (h : xs.Perm ys) (m : ℚ) :
    meanLoss xs = some m ↔ meanLoss ys = some m := by
  rw [meanLoss_perm h]

end BatchRecords

section FiniteIndices

variable {α : Type*} {n : ℕ}

/-- `order i` is the original index of the record at enumeration position `i`.
No injectivity of `records` is required; equal records retain their multiplicity. -/
theorem ofFn_perm (records : Fin n → α) (order : Equiv.Perm (Fin n)) :
    (List.ofFn (fun i => records (order i))).Perm (List.ofFn records) :=
  order.ofFn_comp_perm records

/-- Project only after the whole records have been reordered. Additional fields
of `α` are retained by `ofFn_perm`; the projection need not be injective. -/
theorem ofFn_project_perm (records : Fin n → α) (project : α → BatchLoss)
    (order : Equiv.Perm (Fin n)) :
    ((List.ofFn (fun i => records (order i))).map project).Perm
      ((List.ofFn records).map project) :=
  (ofFn_perm records order).map project

theorem totalExamples_ofFn_perm (records : Fin n → α) (project : α → BatchLoss)
    (order : Equiv.Perm (Fin n)) :
    totalExamples ((List.ofFn (fun i => records (order i))).map project) =
      totalExamples ((List.ofFn records).map project) :=
  totalExamples_perm (ofFn_project_perm records project order)

theorem weightedTotal_ofFn_perm (records : Fin n → α) (project : α → BatchLoss)
    (order : Equiv.Perm (Fin n)) :
    weightedTotal ((List.ofFn (fun i => records (order i))).map project) =
      weightedTotal ((List.ofFn records).map project) :=
  weightedTotal_perm (ofFn_project_perm records project order)

theorem validBatches_ofFn_perm (records : Fin n → α) (project : α → BatchLoss)
    (order : Equiv.Perm (Fin n)) :
    validBatches ((List.ofFn (fun i => records (order i))).map project) ↔
      validBatches ((List.ofFn records).map project) :=
  validBatches_perm (ofFn_project_perm records project order)

theorem meanLoss_ofFn_perm (records : Fin n → α) (project : α → BatchLoss)
    (order : Equiv.Perm (Fin n)) :
    meanLoss ((List.ofFn (fun i => records (order i))).map project) =
      meanLoss ((List.ofFn records).map project) :=
  meanLoss_perm (ofFn_project_perm records project order)

/-- A decoded list may use the index equivalence only after establishing its
whole-record correspondence with that enumeration. Neither premise is an
assumed equality of aggregates. -/
theorem meanLoss_of_enumeration (records : Fin n → α) (project : α → BatchLoss)
    (order : Equiv.Perm (Fin n)) (received : List α)
    (hreceived : received = List.ofFn (fun i => records (order i))) :
    meanLoss (received.map project) = meanLoss ((List.ofFn records).map project) := by
  rw [hreceived]
  exact meanLoss_ofFn_perm records project order

end FiniteIndices

/-! Synthetic source-level examples, not measurements of an optimizer. -/
namespace Examples

/-- Reuses the existing unequal-batch example, swapping whole size/value pairs. -/
theorem whole_record_swap : meanLoss [⟨1, 2⟩, ⟨2, 1 / 2⟩] = some 1 :=
  (meanLoss_perm (List.Perm.swap (⟨2, 1 / 2⟩ : BatchLoss) ⟨1, 2⟩ [])).trans
    MatchedLoss.Examples.unequal_batch_sizes.1

/-- Size order is unchanged and the scalar list is permuted, but the pairings differ. -/
theorem values_only_preserves_separate_lists :
    ([⟨2, 1 / 2⟩, ⟨1, 2⟩] : List BatchLoss).map BatchLoss.examples =
      ([⟨2, 2⟩, ⟨1, 1 / 2⟩] : List BatchLoss).map BatchLoss.examples ∧
    (([⟨2, 1 / 2⟩, ⟨1, 2⟩] : List BatchLoss).map BatchLoss.value).Perm
      (([⟨2, 2⟩, ⟨1, 1 / 2⟩] : List BatchLoss).map BatchLoss.value) :=
  ⟨rfl, List.Perm.swap (2 : ℚ) (1 / 2) []⟩

theorem values_only_changes_mean :
    meanLoss [⟨2, 1 / 2⟩, ⟨1, 2⟩] = some 1 ∧
    meanLoss [⟨2, 2⟩, ⟨1, 1 / 2⟩] = some (3 / 2) ∧
    meanLoss [⟨2, 1 / 2⟩, ⟨1, 2⟩] ≠ meanLoss [⟨2, 2⟩, ⟨1, 1 / 2⟩] := by
  have hfirst := MatchedLoss.Examples.unequal_batch_sizes.1
  have hsecond : meanLoss [⟨2, 2⟩, ⟨1, 1 / 2⟩] = some (3 / 2) := by
    apply (meanLoss_eq_some_iff _ _).mpr
    constructor
    · constructor
      · intro h
        cases h
      · intro b hb
        rcases List.mem_cons.mp hb with h | h
        · subst b
          norm_num
        · have hlast : b = (⟨1, 1 / 2⟩ : BatchLoss) := List.mem_singleton.mp h
          subst b
          norm_num
    · norm_num [weightedTotal, totalExamples]
  refine ⟨hfirst, hsecond, ?_⟩
  rw [hfirst, hsecond]
  norm_num

/-- Independent value permutation is not a permutation of the whole records. -/
theorem values_only_not_whole_record_perm :
    ¬ ([⟨2, 1 / 2⟩, ⟨1, 2⟩] : List BatchLoss).Perm [⟨2, 2⟩, ⟨1, 1 / 2⟩] := by
  intro h
  exact values_only_changes_mean.2.2 (meanLoss_perm h)

theorem empty_mean : meanLoss [] = none := MatchedLoss.meanLoss_nil

theorem empty_index_reordering {α : Type*} (records : Fin 0 → α)
    (project : α → BatchLoss) (order : Equiv.Perm (Fin 0)) :
    meanLoss ((List.ofFn (fun i => records (order i))).map project) = none := by
  simpa only [List.ofFn_zero, List.map_nil] using MatchedLoss.meanLoss_nil

/-- A positive total does not permit a zero-sized batch, in either order. -/
theorem zero_sized_batch_in_either_order :
    totalExamples [⟨2, 1⟩, ⟨0, 0⟩] = 2 ∧
    meanLoss [⟨2, 1⟩, ⟨0, 0⟩] = none ∧
    meanLoss [⟨0, 0⟩, ⟨2, 1⟩] = none := by
  refine ⟨rfl, MatchedLoss.Examples.invalid_batch_lists.2.2, ?_⟩
  exact (meanLoss_perm (List.Perm.swap (⟨2, 1⟩ : BatchLoss) ⟨0, 0⟩ [])).trans
    MatchedLoss.Examples.invalid_batch_lists.2.2

/-- Zero scalar loss with positive sizes remains successful after reordering. -/
theorem zero_loss_reordered : meanLoss [⟨1, 0⟩, ⟨2, 0⟩] = some 0 :=
  (meanLoss_perm (List.Perm.swap (⟨2, 0⟩ : BatchLoss) ⟨1, 0⟩ [])).trans
    MatchedLoss.Examples.zero_loss_is_valid

end Examples

end AdamW.LossPermutation
