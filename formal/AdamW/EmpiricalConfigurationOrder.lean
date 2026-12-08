import AdamW.EmpiricalConfigurationRanks
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex

/-! Positions under actual finite score-monotone bijections. -/

namespace AdamW.EmpiricalConfigurationOrder

open EmpiricalConfigurationRanks

variable {r d : Nat}

/-- A complete enumeration of configurations in nondecreasing score order.
No tie order is prescribed. -/
structure Ordering (scores : Cell r d → Rat) where
  enumerate : Fin (r * d) ≃ Cell r d
  monotone : Monotone (scores ∘ enumerate)

/-- Positions use the same one-based convention as the count intervals. -/
def position {scores : Cell r d → Rat} (order : Ordering scores) (cell : Cell r d) : Nat :=
  (order.enumerate.symm cell).val + 1

private theorem card_le_index (e : Fin (r * d) ≃ Cell r d)
    (s : Finset (Cell r d)) (i : Fin (r * d))
    (before : ∀ cell ∈ s, (e.symm cell).val < i.val) :
    s.card ≤ i.val := by
  let f : s → Fin i.val := fun cell => ⟨(e.symm cell.val).val, before cell.val cell.property⟩
  have injective : Function.Injective f := by
    intro a b same
    apply Subtype.ext
    apply e.symm.injective
    apply Fin.ext
    exact congrArg (fun x : Fin i.val => x.val) same
  have bound := Fintype.card_le_of_injective f injective
  simpa only [Fintype.card_coe, Fintype.card_fin] using bound

private theorem index_succ_le_card (e : Fin (r * d) ≃ Cell r d)
    (s : Finset (Cell r d)) (i : Fin (r * d))
    (included : ∀ j : Fin (r * d), j ≤ i → e j ∈ s) :
    i.val + 1 ≤ s.card := by
  let f : Fin (i.val + 1) → s := fun j =>
    ⟨e ⟨j.val, by omega⟩, included ⟨j.val, by omega⟩ (by change j.val ≤ i.val; omega)⟩
  have injective : Function.Injective f := by
    intro a b same
    apply Fin.ext
    have values := e.injective (congrArg Subtype.val same)
    exact congrArg (fun x : Fin (r * d) => x.val) values
  have bound := Fintype.card_le_of_injective f injective
  simpa only [Fintype.card_coe, Fintype.card_fin] using bound

/-- Every position in an actual ordering belongs to the count-derived interval. -/
theorem position_mem {scores : Cell r d → Rat}
    (order : Ordering scores) (cell : Cell r d) :
    position order cell ∈ positions scores cell := by
  let i := order.enumerate.symm cell
  have lower : lowerCount scores cell ≤ i.val := by
    apply card_le_index order.enumerate (strictlySmaller scores cell) i
    intro other member
    have strict := (Finset.mem_filter.mp member).2
    by_contra bound
    have indices : i ≤ order.enumerate.symm other := by
      change i.val ≤ (order.enumerate.symm other).val
      omega
    have compare := order.monotone indices
    simp only [i, Function.comp_apply, Equiv.apply_symm_apply] at compare
    exact (not_lt_of_ge compare) strict
  have upper : i.val + 1 ≤ upperCount scores cell := by
    apply index_succ_le_card order.enumerate (noGreater scores cell) i
    intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have compare := order.monotone hj
    simpa only [i, Function.comp_apply, Equiv.apply_symm_apply] using compare
  apply (mem_positions scores cell _).mpr
  change lowerCount scores cell + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ upperCount scores cell
  exact ⟨by omega, upper⟩

/-- An index lying within a cell's count interval necessarily contains an
equal-score cell in every monotone enumeration. -/
theorem score_at_interval {scores : Cell r d → Rat}
    (order : Ordering scores) (cell : Cell r d) (j : Fin (r * d))
    (member : j.val + 1 ∈ positions scores cell) :
    scores (order.enumerate j) = scores cell := by
  obtain ⟨lower, upper⟩ := (mem_positions scores cell _).mp member
  apply le_antisymm
  · by_contra above
    have strict : scores cell < scores (order.enumerate j) := lt_of_not_ge above
    have bound : upperCount scores cell ≤ j.val := by
      apply card_le_index order.enumerate (noGreater scores cell) j
      intro other hother
      have compare := (Finset.mem_filter.mp hother).2
      by_contra notBefore
      have indices : j ≤ order.enumerate.symm other := by
        change j.val ≤ (order.enumerate.symm other).val
        omega
      have sorted := order.monotone indices
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at sorted
      exact (not_lt_of_ge (le_trans sorted compare)) strict
    omega
  · by_contra below
    have strict : scores (order.enumerate j) < scores cell := lt_of_not_ge below
    have bound : j.val + 1 ≤ lowerCount scores cell := by
      apply index_succ_le_card order.enumerate (strictlySmaller scores cell) j
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      exact lt_of_le_of_lt (order.monotone hi) strict
    omega

private theorem score_swap (scores : Cell r d → Rat) (a b x : Cell r d)
    (same : scores a = scores b) :
    scores (Equiv.swap a b x) = scores x := by
  classical
  by_cases ha : x = a
  · subst x
    simpa only [Equiv.swap_apply_left] using same.symm
  by_cases hb : x = b
  · subst x
    simpa only [Equiv.swap_apply_right] using same
  simp only [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Each tied position is realized by an actual monotone bijection. The seed
ordering only establishes that the finite set has one sorted enumeration. -/
theorem realize_from {scores : Cell r d → Rat}
    (seed : Ordering scores) (cell : Cell r d) (q : Nat)
    (member : q ∈ positions scores cell) :
    ∃ order : Ordering scores, position order cell = q := by
  classical
  obtain ⟨lower, upper⟩ := (mem_positions scores cell q).mp member
  have total := upper_le_total scores cell
  have positive : 0 < q := by omega
  let j : Fin (r * d) := ⟨q - 1, by omega⟩
  have jq : j.val + 1 = q := by dsimp [j]; omega
  have same := score_at_interval seed cell j (by simpa only [jq] using member)
  let order : Ordering scores := {
    enumerate := seed.enumerate.trans (Equiv.swap (seed.enumerate j) cell)
    monotone := by
      intro a b hab
      simpa only [Function.comp_apply, Equiv.trans_apply, score_swap scores _ _ _ same]
        using seed.monotone hab }
  have atIndex : order.enumerate j = cell := by
    change Equiv.swap (seed.enumerate j) cell (seed.enumerate j) = cell
    exact Equiv.swap_apply_left _ _
  have inverse : order.enumerate.symm cell = j := by
    apply order.enumerate.injective
    simpa only [Equiv.apply_symm_apply] using atIndex.symm
  refine ⟨order, ?_⟩
  unfold position
  rw [inverse]
  exact jq

/-- Lexicographic indices are used only to construct one witness, never as a
historical tie-order assertion. -/
theorem exists_monotone_enumeration (scores : Cell r d → Rat) :
    ∃ e : Fin (r * d) ≃ Cell r d, Monotone (scores ∘ e) := by
  let key : Cell r d → Rat ×ₗ (Fin r ×ₗ Fin d) :=
    fun cell => toLex (scores cell, toLex cell)
  have injective : Function.Injective key := by
    intro a b same
    exact congrArg (fun x : Rat ×ₗ (Fin r ×ₗ Fin d) => ofLex (ofLex x).2) same
  let lifted : LinearOrder (Cell r d) := LinearOrder.lift' key injective
  let e :=
    @Fintype.orderIsoFinOfCardEq (Cell r d) lifted inferInstance (r * d)
      (by simp only [Cell, Fintype.card_prod, Fintype.card_fin])
  refine ⟨e.toEquiv, ?_⟩
  intro a b hab
  have sorted : key (e a) ≤ key (e b) := (e.map_rel_iff').2 hab
  exact Prod.Lex.monotone_fst _ _ sorted


/-- Every finite score table admits a complete monotone enumeration, including
an empty configuration domain. -/
theorem ordering_nonempty (scores : Cell r d → Rat) : Nonempty (Ordering scores) := by
  obtain ⟨e, sorted⟩ := exists_monotone_enumeration scores
  exact ⟨⟨e, sorted⟩⟩

/-- Every position in the count interval is attained by some score-monotone
bijection, without any caller-supplied seed or tie policy. -/
theorem realize (scores : Cell r d → Rat) (cell : Cell r d) (q : Nat)
    (member : q ∈ positions scores cell) :
    ∃ order : Ordering scores, position order cell = q := by
  obtain ⟨seed⟩ := ordering_nonempty scores
  exact realize_from seed cell q member

theorem mem_positions_iff_order (scores : Cell r d → Rat)
    (cell : Cell r d) (q : Nat) :
    q ∈ positions scores cell ↔ ∃ order : Ordering scores, position order cell = q := by
  constructor
  · exact realize scores cell q
  · rintro ⟨order, same⟩
    rw [← same]
    exact position_mem order cell

/-- Count-derived possibility is exactly first-k membership in at least one
actual score-monotone ordering. -/
theorem possible_iff_order (scores : Cell r d → Rat) (cell : Cell r d) (k : Nat) :
    cell ∈ possible scores k ↔
      ∃ order : Ordering scores, position order cell ≤ k := by
  rw [possible_iff_position]
  constructor
  · rintro ⟨q, member, bound⟩
    obtain ⟨order, same⟩ := realize scores cell q member
    exact ⟨order, by simpa only [same] using bound⟩
  · rintro ⟨order, bound⟩
    exact ⟨position order cell, position_mem order cell, bound⟩

/-- Count-derived guarantee is exactly first-k membership in every actual
score-monotone ordering. Existence is proved, so this is not vacuous. -/
theorem guaranteed_iff_orders (scores : Cell r d → Rat) (cell : Cell r d) (k : Nat) :
    cell ∈ guaranteed scores k ↔
      ∀ order : Ordering scores, position order cell ≤ k := by
  rw [guaranteed_iff_positions]
  constructor
  · intro bound order
    exact bound _ (position_mem order cell)
  · intro bound q member
    obtain ⟨order, same⟩ := realize scores cell q member
    simpa only [same] using bound order

/-- A boundary tie can place the same cell on either side of the first-k
boundary in two valid orderings. -/
theorem boundary_iff_orders (scores : Cell r d → Rat) (cell : Cell r d) (k : Nat) :
    cell ∈ possible scores k ∧ cell ∉ guaranteed scores k ↔
      (∃ order : Ordering scores, position order cell ≤ k) ∧
      (∃ order : Ordering scores, k < position order cell) := by
  classical
  rw [possible_iff_order, guaranteed_iff_orders]
  simp only [not_forall, not_le]

/-- Strict score inequalities force the same relative order in every
enumeration; only equal scores can be permuted. -/
theorem position_lt_of_score_lt {scores : Cell r d → Rat}
    (order : Ordering scores) (a b : Cell r d) (strict : scores a < scores b) :
    position order a < position order b := by
  by_contra contrary
  have indices : order.enumerate.symm b ≤ order.enumerate.symm a := by
    change (order.enumerate.symm b).val ≤ (order.enumerate.symm a).val
    unfold position at contrary
    omega
  have compare := order.monotone indices
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at compare
  exact (not_lt_of_ge compare) strict

theorem minimizer_iff_first (scores : Cell r d → Rat) (cell : Cell r d) :
    IsMinimizer Finset.univ scores cell ↔
      ∃ order : Ordering scores, position order cell = 1 := by
  rw [← possible_one_iff_minimizer, possible_iff_order]
  constructor
  · rintro ⟨order, bound⟩
    refine ⟨order, ?_⟩
    unfold position at bound ⊢
    omega
  · rintro ⟨order, same⟩
    exact ⟨order, by omega⟩

section Original

open ExperimentComparisons ExperimentDesign MatchedLoss

variable {n classes epochs trainBatches testBatches : Nat}
  {expected : EvaluationSet n classes}
  (input : EmpiricalPairedComparison.Input expected r d epochs trainBatches testBatches)
  (metric : ClassificationMetric) (ranked : Ranked input metric)
  (accepted : importRanks input metric = some ranked)

include accepted in
/-- Realization uses exactly the rounded score decoded from the original
selected test word of the accepted complete paired input. -/
theorem original_position_realization (cell : Cell r d) (q : Nat)
    (member : q ∈ positions ranked.scores cell) :
    ∃ order : Ordering ranked.scores, position order cell = q ∧
      (input.entries (cell.1, cell.2, ranked.selected.endpoint cell)).status = .complete ∧
      ∃ raw, (input.entries (cell.1, cell.2, ranked.selected.endpoint cell)).payload = some raw ∧
        (ranked.selected.report metric cell).originalWord = raw.test.final metric ∧
        BinaryFloat.toRat (raw.test.final metric) = some (ranked.scores cell) := by
  obtain ⟨order, atPosition⟩ := realize ranked.scores cell q member
  obtain ⟨complete, raw, payload, word, value, _exact, _discrepancy⟩ :=
    original_selected_report input metric ranked accepted cell
  exact ⟨order, atPosition, complete, raw, payload, word, value⟩


/-- The existing original-input possible set gains actual-order semantics. -/
theorem ranked_possible_iff_order (cell : Cell r d) (k : Nat) :
    cell ∈ ranked.firstKPossible k ↔
      ∃ order : Ordering ranked.scores, position order cell ≤ k :=
  possible_iff_order ranked.scores cell k

/-- The existing original-input guaranteed set gains actual-order semantics. -/
theorem ranked_guaranteed_iff_orders (cell : Cell r d) (k : Nat) :
    cell ∈ ranked.firstKGuaranteed k ↔
      ∀ order : Ordering ranked.scores, position order cell ≤ k :=
  guaranteed_iff_orders ranked.scores cell k

end Original

end AdamW.EmpiricalConfigurationOrder
