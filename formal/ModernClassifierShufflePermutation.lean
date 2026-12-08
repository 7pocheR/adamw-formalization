module

public import Init.Data.Vector.Perm
public import Init.Data.Array.QSort.Basic
import all Init.Data.Array.QSort.Basic
import Init.Omega

/-!
Permutation preservation for the core array quicksort, without ordering
assumptions on its comparator.
-/

namespace ModernClassifierShufflePermutation

private theorem partition_loop_perm {α : Type} {n : Nat}
    (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n) (pivot : α)
    (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) :
    Vector.Perm
      (Array.qpartition.loop (lt := lt) (lo := lo) (hi := hi) (hhi := hhi)
        (pivot := pivot) (as := as) (i := i) (k := k)
        (ilo := ilo) (ik := ik) (w := w)).2 as := by
  fun_induction Array.qpartition.loop
  all_goals first
    | assumption
    | exact Vector.swap_perm (by omega) (by omega)
    | refine Vector.Perm.trans (by assumption) ?_
      exact Vector.swap_perm (by omega) (by omega)

private theorem partition_perm {α : Type} {n : Nat}
    (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    Vector.Perm (Array.qpartition as lt lo hi w hlo hhi).2 as := by
  let mid := (lo + hi) / 2
  have hm : mid < n := by dsimp only [mid]; omega
  let first := if lt as[mid] as[lo] then as.swap lo mid else as
  let second := if lt first[hi] first[lo] then first.swap lo hi else first
  let third := if lt second[mid] second[hi] then second.swap mid hi else second
  have p₁ : Vector.Perm first as := by
    dsimp only [first]
    split
    · exact Vector.swap_perm hlo hm
    · exact .rfl
  have p₂ : Vector.Perm second first := by
    dsimp only [second]
    split
    · exact Vector.swap_perm hlo hhi
    · exact .rfl
  have p₃ : Vector.Perm third second := by
    dsimp only [third]
    split
    · exact Vector.swap_perm hm hhi
    · exact .rfl
  exact (partition_loop_perm lt lo hi hhi third[hi] third lo lo
    (Nat.le_refl lo) (Nat.le_refl lo) w).trans (p₃.trans (p₂.trans p₁))

private theorem sort_perm {α : Type} {n : Nat}
    (lt : α → α → Bool) (as : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    Vector.Perm
      (Array.qsort.sort (lt := lt) (as := as) (lo := lo) (hi := hi)
        (w := w) (hlo := hlo) (hhi := hhi)) as := by
  rw [Array.qsort.sort]
  split
  · rename_i below
    cases partitioned : Array.qpartition as lt lo hi w hlo hhi with
    | mk cut middle =>
      rcases cut with ⟨cut, cutBounds⟩
      have preserved := partition_perm as lt lo hi w hlo hhi
      rw [partitioned] at preserved
      dsimp only at preserved
      simp only [partitioned]
      split
      · exact preserved
      · rename_i beforeEnd
        exact (sort_perm lt _ (cut + 1) hi (by omega) (by omega) hhi).trans
          ((sort_perm lt middle lo cut cutBounds.1 hlo (by omega)).trans preserved)
  · exact .rfl
termination_by hi - lo
decreasing_by all_goals omega

/-- The actual qsort preserves multiplicities for every comparator, including tied keys. -/
public theorem qsort_perm {α : Type} (as : Array α) (lt : α → α → Bool)
    (lo : Nat := 0) (hi : Nat := as.size - 1) :
    Array.Perm (as.qsort lt lo hi) as := by
  unfold Array.qsort
  split
  · exact .rfl
  · exact (sort_perm lt _ _ _ _ _ _).toArray

public theorem qsort_first_three :
    ((#[(12345, (0 : Fin 3)), (1406932606, 1), (654583775, 2)] :
      Array (Nat × Fin 3)).qsort (fun x y => x.1 < y.1)) =
        #[(12345, 0), (654583775, 2), (1406932606, 1)] := by
  simp [Array.qsort, Array.qsort.sort, Array.qpartition,
    Array.qpartition.loop] <;> decide +kernel

public theorem qsort_second_three :
    ((#[(1449466924, (0 : Fin 3)), (229283573, 1), (1109335178, 2)] :
      Array (Nat × Fin 3)).qsort (fun x y => x.1 < y.1)) =
        #[(229283573, 1), (1109335178, 2), (1449466924, 0)] := by
  simp [Array.qsort, Array.qsort.sort, Array.qpartition,
    Array.qpartition.loop] <;> decide +kernel

end ModernClassifierShufflePermutation
