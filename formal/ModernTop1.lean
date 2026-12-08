import NN.Runtime.Autograd.Model.Metrics
import AdamW.Evidence
import Mathlib.Tactic
import Init.Data.List.MinMaxIdx

/-!
Top1 selection for exact, finite scores. `Metrics.Internal.maxIndex?` and
`Metrics.argmax?` are the functions in the pinned TorchLean Metrics module.
An external decoder must identify nonfinite machine scores before producing a
rational row; no relation between rational and binary comparisons is asserted.
-/

namespace ModernTop1

open Spec TorchLean TorchLean.Tensor
open scoped BigOperators

/-- The state transition in the pinned `Metrics.Internal.maxIndex?`. -/
private def scanStep {α : Type} [LT α]
    [DecidableRel ((· > ·) : α → α → Prop)]
    (state : Nat × Nat × α) (value : α) : Nat × Nat × α :=
  let (index, bestIndex, bestValue) := state
  if value > bestValue then (index + 1, index, value)
  else (index + 1, bestIndex, bestValue)

/-- The state expected after scanning a nonempty prefix. The public list
selectors specify the value and the first index attaining it. -/
private def scanState {α : Type} [LinearOrder α] [DecidableLE α]
    (seen : List α) (hp : seen ≠ []) : Nat × Nat × α :=
  (seen.length, seen.maxIdxOn id hp, seen.maxOn id hp)

/-- One strict-improvement scan step agrees with appending one score to the
prefix. The public append lemmas retain the earlier index on a tie. -/
private theorem scanState_append {α : Type} [LinearOrder α] [DecidableLE α]
    [DecidableRel ((· > ·) : α → α → Prop)]
    (seen : List α) (hp : seen ≠ []) (value : α) :
    scanStep (scanState seen hp) value =
      scanState (seen ++ [value]) (by simp [hp]) := by
  classical
  unfold scanState
  rw [List.maxIdxOn_append (f := id) hp (by simp),
    List.maxOn_append (f := id) hp (by simp)]
  simp only [List.maxIdxOn_singleton, List.maxOn_singleton,
    List.length_append, List.length_singleton, id_eq]
  by_cases h : value > seen.maxOn id hp
  · have hn : ¬ value ≤ seen.maxOn id hp := not_le.mpr h
    have hmax : maxOn id (seen.maxOn id hp) value = value := by
      rw [maxOn_eq_ite (f := id) (a := seen.maxOn id hp) (b := value)]
      exact ite_eq_right hn
    simp only [scanStep, ite_eq_left h, ite_eq_right hn, Nat.add_zero, hmax]
  · have hl : value ≤ seen.maxOn id hp := le_of_not_gt h
    have hmax : maxOn id (seen.maxOn id hp) value = seen.maxOn id hp := by
      rw [maxOn_eq_ite (f := id) (a := seen.maxOn id hp) (b := value)]
      exact ite_eq_left hl
    simp only [scanStep, ite_eq_right h, ite_eq_left hl, hmax]

/-- The actual strict-improvement fold tracks the public first-maximum
selector and maximum value over the complete scanned prefix. -/
private theorem scanFold_prefix {α : Type} [LinearOrder α] [DecidableLE α]
    [DecidableRel ((· > ·) : α → α → Prop)]
    (suffix : List α) : ∀ (seen : List α) (hp : seen ≠ []),
      suffix.foldl scanStep (scanState seen hp) =
        scanState (seen ++ suffix) (by simp [hp]) := by
  induction suffix with
  | nil =>
      intro seen hp
      simp
  | cons value rest ih =>
      intro seen hp
      have hnext : seen ++ [value] ≠ [] := by simp [hp]
      calc
        (value :: rest).foldl scanStep (scanState seen hp) =
            rest.foldl scanStep (scanState (seen ++ [value]) hnext) := by
              simp only [List.foldl_cons]
              rw [scanState_append seen hp value]
        _ = scanState ((seen ++ [value]) ++ rest) (by simp [hnext]) :=
              ih (seen ++ [value]) hnext
        _ = scanState (seen ++ (value :: rest)) (by simp [hp]) := by
              simp [List.append_assoc]

/-- The actual pinned array scan equals the standard first-maximum list
selector; in particular, equality does not advance the selected index. -/
theorem maxIndex_toList {α : Type} [LinearOrder α] [DecidableLE α]
    [DecidableRel ((· > ·) : α → α → Prop)] (values : Array α) :
    Metrics.Internal.maxIndex? values = values.toList.maxIdxOn? id := by
  classical
  suffices h : ∀ xs : List α,
      Metrics.Internal.maxIndex? xs.toArray = xs.maxIdxOn? id by
    simpa only [Array.toArray_toList] using h values.toList
  intro xs
  cases xs with
  | nil => rfl
  | cons first rest =>
      have hfold : rest.foldl scanStep (1, 0, first) =
          scanState (first :: rest) (by simp) := by
        simpa [scanState] using (scanFold_prefix rest [first] (by simp))
      unfold Metrics.Internal.maxIndex?
      simp only [List.getElem?_toArray, List.getElem?_cons_zero]
      rw [← Array.foldl_toList]
      simp only [List.foldl_cons]
      have hself : ¬ first > first := lt_irrefl first
      simp only [scanStep, if_neg hself]
      change some (let (_, selected, _) := rest.foldl scanStep (1, 0, first); selected) =
        (first :: rest).maxIdxOn? id
      rw [hfold, List.maxIdxOn?_eq_some_maxIdxOn (by simp)]
      rfl

/-- Bounds, maximality, and the first-tie property of the pinned scan on a
nonempty linearly ordered array. Earlier scores are strictly smaller. -/
theorem maxIndex_spec {α : Type} [LinearOrder α] [DecidableLE α]
    [DecidableRel ((· > ·) : α → α → Prop)]
    (values : Array α) (selected : Nat)
    (h : Metrics.Internal.maxIndex? values = some selected) :
    ∃ hs : selected < values.size,
      (∀ j (hj : j < values.size), values[j] ≤ values[selected]) ∧
      (∀ j (hj : j < selected), values[j] < values[selected]) := by
  classical
  have hlist : values.toList.maxIdxOn? id = some selected := by
    rw [← maxIndex_toList]
    exact h
  have hnonempty : values.toList ≠ [] :=
    List.ne_nil_of_maxIdxOn?_eq_some hlist
  have hselected : values.toList.maxIdxOn id hnonempty = selected :=
    List.maxIdxOn_eq_of_maxIdxOn?_eq_some hlist
  obtain ⟨hs, hmax, hfirst⟩ :=
    (List.maxIdxOn_eq_iff (f := id) hnonempty).mp hselected
  refine ⟨by simpa using hs, ?_, ?_⟩
  · intro j hj
    have hj' : j < values.toList.length := by simpa using hj
    simpa using hmax j hj'
  · intro j hj
    have hj' : j < values.toList.length := by omega
    simpa using hfirst j hj

/-- Nonempty arrays have a selected index. The result is about the actual
TorchLean scan, with no fallback index for empty storage. -/
theorem maxIndex_nonempty {α : Type} [LinearOrder α] [DecidableLE α]
    [DecidableRel ((· > ·) : α → α → Prop)]
    (values : Array α) (h : 0 < values.size) :
    ∃ selected, Metrics.Internal.maxIndex? values = some selected := by
  classical
  have hne : values.toList ≠ [] := by
    intro he
    have : values.size = 0 := by simpa using congrArg List.length he
    omega
  refine ⟨values.toList.maxIdxOn id hne, ?_⟩
  rw [maxIndex_toList]
  exact List.maxIdxOn?_eq_some_maxIdxOn hne

theorem maxIndex_empty {α : Type} [LT α]
    [DecidableRel ((· > ·) : α → α → Prop)] :
    Metrics.Internal.maxIndex? (#[] : Array α) = none := rfl

/-- A rational ten-class tensor is read through TorchLean's actual tensor
argmax. Its `Fin` result carries the class bound. -/
def tensorTop1? (scores : Tensor ℚ [10]) : Option (Fin 10) :=
  Metrics.argmax? scores

/-- The row-major storage of a ten-class tensor has exactly ten entries. -/
private theorem tensorStorageSize (scores : Tensor ℚ [10]) :
    (Tensor.to scores (Array ℚ)).size = 10 := by
  simpa [Tensor.to_array_eq_data, Shape.internalSize_eq, Shape.size] using
    (TorchLean.Tensor.Internal.Rep.data_size scores)

/-- Read a class score from the row-major storage, using its proved size. -/
def tensorScore (scores : Tensor ℚ [10]) (j : Fin 10) : ℚ :=
  (Tensor.to scores (Array ℚ))[j.val]'(by
    have hsize := tensorStorageSize scores
    omega)

/-- The tensor selector inherits the array scan's order specification through
the pinned row-major `Tensor.to` storage observation. -/
theorem tensorTop1_spec (scores : Tensor ℚ [10]) (selected : Fin 10)
    (h : tensorTop1? scores = some selected) :
    (Tensor.to scores (Array ℚ)).size = 10 ∧
    (∀ j : Fin 10, tensorScore scores j ≤ tensorScore scores selected) ∧
      (∀ j : Fin 10, j.val < selected.val →
        tensorScore scores j < tensorScore scores selected) := by
  classical
  let values := scores.data
  have hsize : values.size = 10 := by
    simpa [values, Shape.internalSize_eq, Shape.size] using
      (TorchLean.Tensor.Internal.Rep.data_size scores)
  have hscan : Metrics.Internal.maxIndex? values = some selected.val := by
    unfold tensorTop1? Metrics.argmax? at h
    change (match Metrics.Internal.maxIndex? values with
      | none => none
      | some bestIndex =>
          if hb : bestIndex < Shape.size [10] then some ⟨bestIndex, hb⟩ else none) =
        some selected at h
    cases hidx : Metrics.Internal.maxIndex? values with
    | none =>
        have : False := by simpa [hidx] using h
        exact False.elim this
    | some index =>
        by_cases hb : index < Shape.size [10]
        · have heq : (⟨index, hb⟩ : Fin 10) = selected := by
            simpa [hidx, hb] using h
          have hi : index = selected.val := congrArg Fin.val heq
          simpa [hi] using hidx
        · have : False := by simpa [hidx, hb] using h
          exact False.elim this
  obtain ⟨_, hmax, hfirst⟩ := maxIndex_spec values selected.val hscan
  refine ⟨by simpa [values, Tensor.to_array_eq_data] using hsize, ?_, ?_⟩
  · intro j
    have hj : j.val < values.size := by omega
    simpa [tensorScore, Tensor.to_array_eq_data, values] using hmax j.val hj
  · intro j hj
    simpa [tensorScore, Tensor.to_array_eq_data, values] using hfirst j.val hj

/-- A ten-entry rational tensor cannot take the empty-result branch. -/
theorem tensorTop1_exists (scores : Tensor ℚ [10]) :
    ∃ selected : Fin 10, tensorTop1? scores = some selected := by
  classical
  let values := scores.data
  have hsize : values.size = 10 := by
    simpa [values, Shape.internalSize_eq, Shape.size] using
      (TorchLean.Tensor.Internal.Rep.data_size scores)
  obtain ⟨index, hindex⟩ := maxIndex_nonempty values (by omega)
  have hbound : index < 10 := by
    have hs := (maxIndex_spec values index hindex).choose
    omega
  refine ⟨⟨index, hbound⟩, ?_⟩
  unfold tensorTop1? Metrics.argmax?
  change (match Metrics.Internal.maxIndex? values with
    | none => none
    | some bestIndex =>
        if hb : bestIndex < Shape.size [10] then
          some (⟨bestIndex, hb⟩ : Fin 10) else none) =
      some (⟨index, hbound⟩ : Fin 10)
  simp [hindex, hbound, Shape.size]

/-- Raw exact scores and distinct failure statuses retained before conversion.
`nonfinite` is supplied by the machine-score decoder; rational scores cannot
themselves represent a NaN or infinity. A failed graph computation retains its
original message. -/
inductive ScoreRow where
  | missing
  | nonfinite
  | computationFailed (message : String)
  | tensor (values : Tensor ℚ [10])
  | scores (values : Array ℚ)

inductive RowError where
  | missing
  | nonfinite
  | computationFailed (message : String)
  | empty
  | wrongClassCount (actual : Nat)
  | argmaxFailed

/-- Select one class, preserving missing, nonfinite, and computation failures.
Empty and wrong-length score arrays are rejected before any shape cast. -/
def rowTop1 : ScoreRow → Except RowError (Fin 10)
  | .missing => .error .missing
  | .nonfinite => .error .nonfinite
  | .computationFailed message => .error (.computationFailed message)
  | .tensor values =>
      match tensorTop1? values with
      | some selected => .ok selected
      | none => .error .argmaxFailed
  | .scores values =>
      if hempty : values.size = 0 then .error .empty
      else if hten : values.size = 10 then
        let tensor : Tensor ℚ [10] :=
          Tensor.castShape (Tensor.from values) (by simp [hten])
        match tensorTop1? tensor with
        | some selected => .ok selected
        | none => .error .argmaxFailed
      else .error (.wrongClassCount values.size)

/-- A typed exact ten-class tensor always yields a class decision. -/
theorem rowTop1_tensor_success (scores : Tensor ℚ [10]) :
    ∃ selected : Fin 10, rowTop1 (.tensor scores) = .ok selected := by
  obtain ⟨selected, h⟩ := tensorTop1_exists scores
  exact ⟨selected, by simp [rowTop1, h]⟩

/-- The failed example is retained alongside its reason. -/
abbrev EvaluationError (n : Nat) := Fin n × RowError

/-- A complete Top1-only decision table; no other ranks are represented. -/
structure Evaluation (n : Nat) where
  nonempty : 0 < n
  prediction : Fin n → Fin 10
  target : Fin n → Fin 10

/-- Exact number of mismatching examples, independent of batch grouping. -/
def mistakeCount {n : Nat} (result : Evaluation n) : Nat :=
  ∑ i : Fin n, if result.prediction i ≠ result.target i then 1 else 0

/-- Exact rational Top1 error fraction for a nonempty evaluation set. -/
def errorFraction {n : Nat} (result : Evaluation n) : ℚ :=
  (mistakeCount result : ℚ) / n

/-- One row selection updates exactly that example's prediction entry. -/
private def rowStep {n : Nat} (rows : Fin n → ScoreRow)
    (acc : Except (EvaluationError n) (Fin n → Fin 10)) (i : Fin n) :
    Except (EvaluationError n) (Fin n → Fin 10) := do
  let current ← acc
  let selected ← (rowTop1 (rows i)).mapError (fun err => (i, err))
  pure (Function.update current i selected)

private theorem rowStep_error {n : Nat} (rows : Fin n → ScoreRow)
    (err : EvaluationError n) (i : Fin n) :
    rowStep rows (.error err) i = .error err := rfl

private theorem rowStep_ok {n : Nat} (rows : Fin n → ScoreRow)
    (current : Fin n → Fin 10) (i : Fin n) :
    rowStep rows (.ok current) i =
      match rowTop1 (rows i) with
      | .error err => .error (i, err)
      | .ok selected => .ok (Function.update current i selected) := by
  change Except.map (Function.update current i)
    (Except.mapError (fun err => (i, err)) (rowTop1 (rows i))) = _
  cases rowTop1 (rows i) <;> rfl

/-- Traverse every indexed row. On success the returned prediction function
contains the selected class at each index; an error stops the evaluation. -/
def evaluate {n : Nat} (hn : 0 < n) (rows : Fin n → ScoreRow)
    (target : Fin n → Fin 10) : Except (EvaluationError n) (Evaluation n) := do
  let prediction ← (List.finRange n).foldl (rowStep rows)
      (.ok (fun _ => (0 : Fin 10)))
  pure ⟨hn, prediction, target⟩

private theorem rowFold_error {n : Nat} (rows : Fin n → ScoreRow)
    (indices : List (Fin n)) (err : EvaluationError n) :
    indices.foldl (rowStep rows) (.error err) = .error err := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      simpa only [List.foldl_cons, rowStep_error] using ih

/-- A successful fold has selected every visited row. No unvisited index is
modified. The two statements together cover repeated and distinct indices. -/
private theorem rowFold_success {n : Nat} (rows : Fin n → ScoreRow)
    (indices : List (Fin n)) (initial prediction : Fin n → Fin 10) :
    (indices.foldl (rowStep rows) (.ok initial) = .ok prediction) →
    (∀ i, i ∈ indices → rowTop1 (rows i) = .ok (prediction i)) ∧
      (∀ i, i ∉ indices → prediction i = initial i) := by
  induction indices generalizing initial prediction with
  | nil =>
      intro h
      have hp : initial = prediction := by simpa using h
      subst prediction
      constructor
      · intro i hi
        cases hi
      · intro i _
        rfl
  | cons index rest ih =>
      intro h
      cases hrow : rowTop1 (rows index) with
      | error err =>
          simp [List.foldl_cons, rowStep_ok, hrow, rowFold_error] at h
      | ok selected =>
          have htail :
              rest.foldl (rowStep rows)
                (.ok (Function.update initial index selected)) = .ok prediction := by
            simpa only [List.foldl_cons, rowStep_ok, hrow] using h
          obtain ⟨hselected, hpreserved⟩ :=
            ih (Function.update initial index selected) prediction htail
          constructor
          · intro i hi
            rcases List.mem_cons.mp hi with heq | hmem
            · subst i
              by_cases hmem : index ∈ rest
              · exact hselected index hmem
              · have hp := hpreserved index hmem
                simpa [hp, Function.update_self] using hrow
            · exact hselected i hmem
          · intro i hi
            have hrest : i ∉ rest := by
              intro hm
              exact hi (List.mem_cons_of_mem index hm)
            have hne : i ≠ index := by
              intro heq
              subst i
              exact hi (by simp)
            rw [hpreserved i hrest]
            simp [Function.update_of_ne hne]

/-- Success preserves the target and nonempty witness, and each returned class
is exactly the result of `rowTop1` at that same example index. Thus the
initial class zero cannot be an unprocessed fallback in a successful result. -/
theorem evaluate_success {n : Nat} (hn : 0 < n)
    (rows : Fin n → ScoreRow) (target : Fin n → Fin 10)
    (result : Evaluation n) (h : evaluate hn rows target = .ok result) :
    result.nonempty = hn ∧ result.target = target ∧
      ∀ i, rowTop1 (rows i) = .ok (result.prediction i) := by
  unfold evaluate at h
  cases hfold : (List.finRange n).foldl (rowStep rows)
      (.ok (fun _ => (0 : Fin 10))) with
  | error err => simp [hfold] at h
  | ok prediction =>
      have hr : result = ⟨hn, prediction, target⟩ := by
        simpa [hfold] using h.symm
      subst result
      refine ⟨rfl, rfl, ?_⟩
      intro i
      exact (rowFold_success rows (List.finRange n)
        (fun _ => (0 : Fin 10)) prediction hfold).1 i (List.mem_finRange i)

/-- If every indexed row has a class decision, the finite fold succeeds. -/
private theorem rowFold_all_ok {n : Nat} (rows : Fin n → ScoreRow)
    (indices : List (Fin n)) (initial : Fin n → Fin 10) :
    (∀ i, i ∈ indices → ∃ selected, rowTop1 (rows i) = .ok selected) →
    ∃ prediction, indices.foldl (rowStep rows) (.ok initial) = .ok prediction := by
  induction indices generalizing initial with
  | nil =>
      intro _
      exact ⟨initial, rfl⟩
  | cons index rest ih =>
      intro h
      obtain ⟨selected, hrow⟩ := h index (by simp)
      have hrest : ∀ i, i ∈ rest → ∃ selected, rowTop1 (rows i) = .ok selected := by
        intro i hi
        exact h i (List.mem_cons_of_mem index hi)
      obtain ⟨prediction, htail⟩ :=
        ih (Function.update initial index selected) hrest
      exact ⟨prediction, by simpa only [List.foldl_cons, rowStep_ok, hrow] using htail⟩

/-- The evaluator succeeds exactly when every indexed row succeeds. -/
theorem evaluate_success_iff {n : Nat} (hn : 0 < n)
    (rows : Fin n → ScoreRow) (target : Fin n → Fin 10) :
    (∃ result, evaluate hn rows target = .ok result) ↔
      (∀ i, ∃ selected, rowTop1 (rows i) = .ok selected) := by
  constructor
  · rintro ⟨result, h⟩ i
    exact ⟨result.prediction i, (evaluate_success hn rows target result h).2.2 i⟩
  · intro hall
    obtain ⟨prediction, hfold⟩ := rowFold_all_ok rows (List.finRange n)
      (fun _ => (0 : Fin 10)) (by intro i _; exact hall i)
    exact ⟨⟨hn, prediction, target⟩, by simp [evaluate, hfold]⟩

/-- Agreement of finite Top1 error counts for an independently supplied
ranked table whose first rank is the selected class. No other rank is
constructed or constrained by this theorem. -/
theorem mistakeCount_eq_evidence {n : Nat} (result : Evaluation n)
    (set : AdamW.EvaluationSet n 10)
    (ranked : AdamW.RankedPredictions n 10)
    (htarget : set.target = result.target)
    (hfirst : ∀ i, ranked.rank i 0 = result.prediction i) :
    mistakeCount result = AdamW.top1ErrorCount set ranked := by
  unfold mistakeCount AdamW.top1ErrorCount
  apply Finset.sum_congr rfl
  intro i _
  rw [hfirst i, htarget]

end ModernTop1
