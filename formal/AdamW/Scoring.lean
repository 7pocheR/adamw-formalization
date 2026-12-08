import AdamW.Evidence
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
Exact finite interpretation of `computeScore` and test-batch aggregation in `train.lua`.
These results do not assert execution of a parsed Lua body or native Torch
correspondence. Scores are supplied rational arrays; ties remain explicit.
-/

namespace AdamW.Scoring

variable {n classes crops batches : ℕ}

/-- Torch class numbers are one-based; `Fin classes` is zero-based. -/
def oneBased (c : Fin classes) : ℕ := c.val + 1

theorem oneBased_bounds (c : Fin classes) :
    1 ≤ oneBased c ∧ oneBased c ≤ classes := by
  dsimp [oneBased]
  constructor <;> omega

@[simp] theorem oneBased_eq_iff (a b : Fin classes) :
    oneBased a = oneBased b ↔ a = b := by
  constructor
  · intro h
    apply Fin.ext
    exact Nat.add_right_cancel h
  · rintro rfl
    rfl

def ofOneBased (v : ℕ) (lo : 1 ≤ v) (hi : v ≤ classes) : Fin classes :=
  ⟨v - 1, by omega⟩

@[simp] theorem oneBased_ofOneBased (v : ℕ) (lo : 1 ≤ v) (hi : v ≤ classes) :
    oneBased (ofOneBased v lo hi) = v := by
  dsimp [oneBased, ofOneBased]
  omega

@[simp] theorem ofOneBased_oneBased (c : Fin classes) :
    ofOneBased (oneBased c) (oneBased_bounds c).1 (oneBased_bounds c).2 = c := by
  apply Fin.ext
  simp [ofOneBased, oneBased]

/-- An entry of `predictions:eq(expandedTarget)` in exact arithmetic. -/
def classMatch (predicted target : Fin classes) : ℕ :=
  if oneBased predicted = oneBased target then 1 else 0

@[simp] theorem classMatch_eq (predicted target : Fin classes) :
    classMatch predicted target = if predicted = target then 1 else 0 := by
  simp [classMatch]

/-- All class indices, in nonincreasing score order. Equal scores may be
permuted; no native tie rule is asserted by this structure. -/
structure OrderedRanking (score : Fin classes → ℚ) where
  permutation : Equiv.Perm (Fin classes)
  descending : ∀ i j, i ≤ j → score (permutation j) ≤ score (permutation i)

namespace OrderedRanking

variable {score : Fin classes → ℚ}

def firstFive (r : OrderedRanking score) (h : 5 ≤ classes) (k : Fin 5) : Fin classes :=
  r.permutation ⟨k.val, lt_of_lt_of_le k.isLt h⟩

theorem firstFive_distinct (r : OrderedRanking score) (h : 5 ≤ classes) :
    Function.Injective (r.firstFive h) := by
  intro a b hab
  have he := r.permutation.injective hab
  exact Fin.ext (congrArg (fun c : Fin classes => c.val) he)

theorem firstFive_mem_iff (r : OrderedRanking score) (h : 5 ≤ classes)
    (c : Fin classes) :
    (∃ k, r.firstFive h k = c) ↔ (r.permutation.symm c).val < 5 := by
  constructor
  · rintro ⟨k, hk⟩
    have he : (⟨k.val, lt_of_lt_of_le k.isLt h⟩ : Fin classes) =
        r.permutation.symm c := by
      simpa [firstFive] using congrArg r.permutation.symm hk
    rw [← he]
    exact k.isLt
  · intro hc
    refine ⟨⟨(r.permutation.symm c).val, hc⟩, ?_⟩
    change r.permutation (r.permutation.symm c) = c
    exact r.permutation.apply_symm_apply c

theorem firstFive_ge_remaining (r : OrderedRanking score) (h : 5 ≤ classes)
    (k : Fin 5) (j : Fin classes) (hj : 5 ≤ j.val) :
    score (r.permutation j) ≤ score (r.firstFive h k) := by
  apply r.descending
  change k.val ≤ j.val
  omega

theorem first_is_maximum (r : OrderedRanking score) (h : 5 ≤ classes)
    (c : Fin classes) : score c ≤ score (r.firstFive h 0) := by
  have hz : (⟨0, by omega⟩ : Fin classes) ≤ r.permutation.symm c := by
    exact Nat.zero_le _
  simpa [firstFive] using r.descending ⟨0, by omega⟩ (r.permutation.symm c) hz

end OrderedRanking

/-- Constant scores admit every permutation, including different tie resolutions. -/
def constantRanking (value : ℚ) (e : Equiv.Perm (Fin classes)) :
    OrderedRanking (fun _ : Fin classes => value) where
  permutation := e
  descending := by intros; exact le_rfl

theorem tied_scores_can_change_topFive_membership :
    (¬ ∃ k, (constantRanking 0 (Equiv.refl (Fin 6))).firstFive (by decide) k = 5) ∧
    (∃ k, (constantRanking 0 (Equiv.swap (0 : Fin 6) 5)).firstFive (by decide) k = 5) := by
  decide

def rankedPredictions (scores : Fin n → Fin classes → ℚ)
    (orders : ∀ i, OrderedRanking (scores i)) (h : 5 ≤ classes) :
    RankedPredictions n classes where
  rank i := (orders i).firstFive h
  distinct i := (orders i).firstFive_distinct h

/-- Conditions on the five supplied indices, without choosing a tie resolution
or requiring a completion to a permutation of all classes. -/
def TopFiveSpec (score : Fin classes → ℚ) (rank : Fin 5 → Fin classes) : Prop :=
  5 ≤ classes ∧
  (∀ a b, rank a = rank b → a = b) ∧
  (∀ a b, a ≤ b → score (rank b) ≤ score (rank a)) ∧
  (∀ c, (∀ k, rank k ≠ c) → ∀ k, score c ≤ score (rank k))

instance (score : Fin classes → ℚ) (rank : Fin 5 → Fin classes) :
    Decidable (TopFiveSpec score rank) := by
  unfold TopFiveSpec
  infer_instance

def checkTopFive (score : Fin classes → ℚ) (rank : Fin 5 → Fin classes) : Bool :=
  decide (TopFiveSpec score rank)

@[simp] theorem checkTopFive_eq_true (score : Fin classes → ℚ)
    (rank : Fin 5 → Fin classes) :
    checkTopFive score rank = true ↔ TopFiveSpec score rank := by
  simp [checkTopFive]

@[simp] theorem checkTopFive_eq_false (score : Fin classes → ℚ)
    (rank : Fin 5 → Fin classes) :
    checkTopFive score rank = false ↔ ¬ TopFiveSpec score rank := by
  simp [checkTopFive]

theorem OrderedRanking.firstFive_spec {score : Fin classes → ℚ}
    (r : OrderedRanking score) (h : 5 ≤ classes) :
    TopFiveSpec score (r.firstFive h) := by
  refine ⟨h, r.firstFive_distinct h, ?_, ?_⟩
  · intro a b hab
    apply r.descending
    change a.val ≤ b.val
    exact hab
  · intro c omitted k
    have hj : 5 ≤ (r.permutation.symm c).val := by
      by_contra hn
      have hc : (r.permutation.symm c).val < 5 := by omega
      obtain ⟨j, hj⟩ := (r.firstFive_mem_iff h c).mpr hc
      exact omitted j hj
    simpa using r.firstFive_ge_remaining h k (r.permutation.symm c) hj

/-- Raw natural class numbers are accepted only in the one-based interval. -/
def OneBasedBounds (classes : ℕ) (raw : Fin n → Fin 5 → ℕ) : Prop :=
  ∀ i k, 1 ≤ raw i k ∧ raw i k ≤ classes

instance (raw : Fin n → Fin 5 → ℕ) : Decidable (OneBasedBounds classes raw) := by
  unfold OneBasedBounds
  infer_instance

def decodedRanks (raw : Fin n → Fin 5 → ℕ) (h : OneBasedBounds classes raw)
    (i : Fin n) (k : Fin 5) : Fin classes :=
  ofOneBased (raw i k) (h i k).1 (h i k).2

@[simp] theorem decodedRanks_oneBased (raw : Fin n → Fin 5 → ℕ)
    (h : OneBasedBounds classes raw) (i : Fin n) (k : Fin 5) :
    oneBased (decodedRanks raw h i k) = raw i k := by
  exact oneBased_ofOneBased _ _ _

/-- Decode and validate the supplied indices. Failure returns `none`;
success returns the existing prediction type, never a replacement ranking. -/
def decodeReturnedIndices (scores : Fin n → Fin classes → ℚ)
    (raw : Fin n → Fin 5 → ℕ) : Option (RankedPredictions n classes) :=
  if hb : OneBasedBounds classes raw then
    if hv : ∀ i, TopFiveSpec (scores i) (decodedRanks raw hb i) then
      some { rank := decodedRanks raw hb, distinct := fun i => (hv i).2.1 }
    else none
  else none

def checkReturnedIndices (scores : Fin n → Fin classes → ℚ)
    (raw : Fin n → Fin 5 → ℕ) : Bool :=
  (decodeReturnedIndices scores raw).isSome

theorem decodeReturnedIndices_sound (scores : Fin n → Fin classes → ℚ)
    (raw : Fin n → Fin 5 → ℕ) (p : RankedPredictions n classes)
    (accepted : decodeReturnedIndices scores raw = some p) :
    (∀ i, TopFiveSpec (scores i) (p.rank i)) ∧
      (∀ i k, oneBased (p.rank i k) = raw i k) := by
  unfold decodeReturnedIndices at accepted
  split_ifs at accepted with hb hv
  · have hp := Option.some.inj accepted
    subst p
    exact ⟨hv, fun i k => decodedRanks_oneBased raw hb i k⟩

theorem decodeReturnedIndices_accepts (scores : Fin n → Fin classes → ℚ)
    (raw : Fin n → Fin 5 → ℕ) (hb : OneBasedBounds classes raw)
    (hv : ∀ i, TopFiveSpec (scores i) (decodedRanks raw hb i)) :
    ∃ p, decodeReturnedIndices scores raw = some p ∧
      ∀ i k, oneBased (p.rank i k) = raw i k := by
  refine ⟨{ rank := decodedRanks raw hb, distinct := fun i => (hv i).2.1 }, ?_, ?_⟩
  · simp [decodeReturnedIndices, hb, hv]
  · exact fun i k => decodedRanks_oneBased raw hb i k

theorem checkReturnedIndices_sound (scores : Fin n → Fin classes → ℚ)
    (raw : Fin n → Fin 5 → ℕ) (accepted : checkReturnedIndices scores raw = true) :
    ∃ p, decodeReturnedIndices scores raw = some p ∧
      (∀ i, TopFiveSpec (scores i) (p.rank i)) ∧
      (∀ i k, oneBased (p.rank i k) = raw i k) := by
  cases hd : decodeReturnedIndices scores raw with
  | none => simp [checkReturnedIndices, hd] at accepted
  | some p => exact ⟨p, rfl, decodeReturnedIndices_sound scores raw p hd⟩

theorem decodeReturnedIndices_rejects_bounds (scores : Fin n → Fin classes → ℚ)
    (raw : Fin n → Fin 5 → ℕ) (i : Fin n) (k : Fin 5)
    (invalid : raw i k = 0 ∨ classes < raw i k) :
    decodeReturnedIndices scores raw = none := by
  have hb : ¬ OneBasedBounds classes raw := by
    intro h
    have hk := h i k
    rcases invalid with hz | hi <;> omega
  simp [decodeReturnedIndices, hb]

theorem decodeReturnedIndices_rejects_repetition (scores : Fin n → Fin classes → ℚ)
    (raw : Fin n → Fin 5 → ℕ) (i : Fin n) (a b : Fin 5)
    (different : a ≠ b) (repeated : raw i a = raw i b) :
    decodeReturnedIndices scores raw = none := by
  by_cases hb : OneBasedBounds classes raw
  · have hv : ¬ ∀ j, TopFiveSpec (scores j) (decodedRanks raw hb j) := by
      intro h
      apply different
      apply (h i).2.1
      apply (oneBased_eq_iff _ _).mp
      simpa only [decodedRanks_oneBased] using repeated
    simp [decodeReturnedIndices, hb, hv]
  · simp [decodeReturnedIndices, hb]

theorem decodeReturnedIndices_rejects_order (scores : Fin n → Fin classes → ℚ)
    (raw : Fin n → Fin 5 → ℕ) (hb : OneBasedBounds classes raw)
    (invalid : ¬ ∀ i, TopFiveSpec (scores i) (decodedRanks raw hb i)) :
    decodeReturnedIndices scores raw = none := by
  simp [decodeReturnedIndices, hb, invalid]

theorem decodeReturnedIndices_rejects_few_classes (scores : Fin n → Fin classes → ℚ)
    (raw : Fin n → Fin 5 → ℕ) (i : Fin n) (tooFew : classes < 5) :
    decodeReturnedIndices scores raw = none := by
  cases hd : decodeReturnedIndices scores raw with
  | none => rfl
  | some p =>
    have hc := ((decodeReturnedIndices_sound scores raw p hd).1 i).1
    omega

/-- The row layout required by the crop reshape, with positive crop count. -/
structure CropOutput (n crops classes : ℕ) where
  crops_pos : 0 < crops
  values : Fin (n * crops) → Fin classes → ℚ

def cropRow (i : Fin n) (k : Fin crops) : Fin (n * crops) :=
  finProdFinEquiv (i, k)

theorem cropRow_val (i : Fin n) (k : Fin crops) :
    (cropRow i k).val = k.val + crops * i.val := rfl

/-- `view(..., nCrops, classes):sum(2):squeeze(2)`, without exponentiation. -/
def cropScores (output : CropOutput n crops classes) (i : Fin n) (c : Fin classes) : ℚ :=
  ∑ k : Fin crops, output.values (cropRow i k) c

theorem cropScores_one (output : CropOutput n 1 classes) (i : Fin n) (c : Fin classes) :
    cropScores output i c = output.values (cropRow i 0) c := by
  simp [cropScores]

theorem crop_batchSize (output : CropOutput n crops classes) :
    ((n * crops : ℕ) : ℚ) / (crops : ℚ) = n := by
  have hc : (crops : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt output.crops_pos
  simp [Nat.cast_mul, hc]

def cropWeight (_output : CropOutput n crops classes) : ℚ :=
  ((n * crops : ℕ) : ℚ) / (crops : ℚ)

@[simp] theorem cropWeight_eq_size (output : CropOutput n crops classes) :
    cropWeight output = (n : ℚ) := crop_batchSize output

def cropPredictions (output : CropOutput n crops classes)
    (orders : ∀ i, OrderedRanking (cropScores output i)) (h : 5 ≤ classes) :
    RankedPredictions n classes :=
  rankedPredictions (cropScores output) orders h

theorem successful_topFive_width : Nat.min 5 (Fintype.card (Fin 5)) = 5 := by decide

def top1Matches (s : EvaluationSet n classes) (p : RankedPredictions n classes)
    (i : Fin n) : ℕ :=
  classMatch (p.rank i 0) (s.target i)

def top5Matches (s : EvaluationSet n classes) (p : RankedPredictions n classes)
    (i : Fin n) : ℕ :=
  ∑ k : Fin 5, classMatch (p.rank i k) (s.target i)

/-- Injectivity makes the sum of five match entries a single hit indicator. -/
theorem sum_matches_eq_hit (rank : Fin 5 → Fin classes) (distinct : Function.Injective rank)
    (target : Fin classes) :
    (∑ k : Fin 5, classMatch (rank k) target) =
      if ∃ k, rank k = target then 1 else 0 := by
  by_cases hit : ∃ k, rank k = target
  · rw [if_pos hit]
    obtain ⟨k, hk⟩ := hit
    simp [classMatch_eq, ← hk, distinct.eq_iff]
  · have miss : ∀ k, rank k ≠ target := by
      intro k hk
      exact hit ⟨k, hk⟩
    simp [classMatch_eq, miss, hit]

theorem top1Matches_add_error (s : EvaluationSet n classes)
    (p : RankedPredictions n classes) (i : Fin n) :
    top1Matches s p i + (if p.rank i 0 ≠ s.target i then 1 else 0) = 1 := by
  by_cases h : p.rank i 0 = s.target i <;> simp [top1Matches, h]

theorem top5Matches_add_error (s : EvaluationSet n classes)
    (p : RankedPredictions n classes) (i : Fin n) :
    top5Matches s p i + (if ∀ k, p.rank i k ≠ s.target i then 1 else 0) = 1 := by
  rw [top5Matches, sum_matches_eq_hit (p.rank i) (p.distinct i)]
  by_cases hit : ∃ k, p.rank i k = s.target i
  · have miss : ¬ ∀ k, p.rank i k ≠ s.target i := by
      intro h
      obtain ⟨k, hk⟩ := hit
      exact h k hk
    simp [hit, miss]
  · have miss : ∀ k, p.rank i k ≠ s.target i := by
      intro k hk
      exact hit ⟨k, hk⟩
    simp [hit, miss]

theorem repeated_target_has_five_matches (target : Fin classes) :
    (∑ _k : Fin 5, classMatch target target) = 5 := by simp

def correctCount (metric : ClassificationMetric) (s : EvaluationSet n classes)
    (p : RankedPredictions n classes) : ℕ :=
  match metric with
  | .top1 => ∑ i : Fin n, top1Matches s p i
  | .top5 => ∑ i : Fin n, top5Matches s p i

def errorCount (metric : ClassificationMetric) (s : EvaluationSet n classes)
    (p : RankedPredictions n classes) : ℕ :=
  match metric with
  | .top1 => (checkedCounts s p).top1Errors
  | .top5 => (checkedCounts s p).top5Errors

theorem rate_eq_errorCount (metric : ClassificationMetric) (s : EvaluationSet n classes)
    (p : RankedPredictions n classes) :
    (checkedCounts s p).rate metric = (errorCount metric s p : ℚ) / (n : ℚ) := by
  cases metric <;> rfl

theorem correct_add_error (metric : ClassificationMetric) (s : EvaluationSet n classes)
    (p : RankedPredictions n classes) :
    correctCount metric s p + errorCount metric s p = n := by
  cases metric with
  | top1 =>
    change (∑ i : Fin n, top1Matches s p i) +
      (∑ i : Fin n, if p.rank i 0 ≠ s.target i then 1 else 0) = n
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin n, 1 := by
        apply Finset.sum_congr rfl
        intro i _
        exact top1Matches_add_error s p i
      _ = n := by simp
  | top5 =>
    change (∑ i : Fin n, top5Matches s p i) +
      (∑ i : Fin n, if ∀ k, p.rank i k ≠ s.target i then 1 else 0) = n
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin n, 1 := by
        apply Finset.sum_congr rfl
        intro i _
        exact top5Matches_add_error s p i
      _ = n := by simp

/-- The source's `(1 - correct / batchSize) * 100`, for either metric. -/
def batchPercent (metric : ClassificationMetric) (s : EvaluationSet n classes)
    (p : RankedPredictions n classes) : ℚ :=
  (1 - (correctCount metric s p : ℚ) / (n : ℚ)) * 100

theorem batchPercent_eq_rate (metric : ClassificationMetric) (s : EvaluationSet n classes)
    (p : RankedPredictions n classes) :
    batchPercent metric s p = 100 * (checkedCounts s p).rate metric := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt s.nonempty
  have hc : (correctCount metric s p : ℚ) + (errorCount metric s p : ℚ) = (n : ℚ) := by
    exact_mod_cast correct_add_error metric s p
  rw [batchPercent, rate_eq_errorCount]
  field_simp [hn]
  nlinarith

theorem batchPercent_mul_size (metric : ClassificationMetric) (s : EvaluationSet n classes)
    (p : RankedPredictions n classes) :
    batchPercent metric s p * (n : ℚ) = 100 * (errorCount metric s p : ℚ) := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt s.nonempty
  rw [batchPercent_eq_rate, rate_eq_errorCount]
  field_simp [hn]

/-- Every batch position identifies exactly one combined example, and every
combined example occurs once. Batch sizes need not be equal. -/
structure BatchPartition (n batches : ℕ) where
  size : Fin batches → ℕ
  positive : ∀ b, 0 < size b
  index : (Σ b : Fin batches, Fin (size b)) ≃ Fin n

namespace BatchPartition

def evaluationSet (B : BatchPartition n batches) (s : EvaluationSet n classes)
    (b : Fin batches) : EvaluationSet (B.size b) classes where
  nonempty := B.positive b
  exampleId i := s.exampleId (B.index ⟨b, i⟩)
  uniqueIds := by
    intro i j h
    have he := B.index.injective (s.uniqueIds h)
    simpa using he
  target i := s.target (B.index ⟨b, i⟩)

def predictions (B : BatchPartition n batches) (p : RankedPredictions n classes)
    (b : Fin batches) : RankedPredictions (B.size b) classes where
  rank i := p.rank (B.index ⟨b, i⟩)
  distinct i := p.distinct (B.index ⟨b, i⟩)

theorem evaluationSet_exampleId (B : BatchPartition n batches)
    (s : EvaluationSet n classes) (b : Fin batches) (i : Fin (B.size b)) :
    (B.evaluationSet s b).exampleId i = s.exampleId (B.index ⟨b, i⟩) := rfl

theorem evaluationSet_target (B : BatchPartition n batches)
    (s : EvaluationSet n classes) (b : Fin batches) (i : Fin (B.size b)) :
    (B.evaluationSet s b).target i = s.target (B.index ⟨b, i⟩) := rfl

theorem predictions_rank (B : BatchPartition n batches)
    (p : RankedPredictions n classes) (b : Fin batches) (i : Fin (B.size b)) (k : Fin 5) :
    (B.predictions p b).rank i k = p.rank (B.index ⟨b, i⟩) k := rfl

theorem sum_examples (B : BatchPartition n batches) {α : Type*} [AddCommMonoid α]
    (f : Fin n → α) :
    (∑ b : Fin batches, ∑ i : Fin (B.size b), f (B.index ⟨b, i⟩)) = ∑ i : Fin n, f i := by
  calc
    _ = ∑ x : (Σ b : Fin batches, Fin (B.size b)), f (B.index x) :=
      (Fintype.sum_sigma (fun x => f (B.index x))).symm
    _ = ∑ i : Fin n, f i := B.index.sum_comp f

theorem total_size (B : BatchPartition n batches) : (∑ b, B.size b) = n := by
  simpa using B.sum_examples (fun _ : Fin n => (1 : ℕ))

theorem sum_errorCount (B : BatchPartition n batches) (metric : ClassificationMetric)
    (s : EvaluationSet n classes) (p : RankedPredictions n classes) :
    (∑ b, errorCount metric (B.evaluationSet s b) (B.predictions p b)) =
      errorCount metric s p := by
  cases metric with
  | top1 =>
    change (∑ b, ∑ i : Fin (B.size b),
      if p.rank (B.index ⟨b, i⟩) 0 ≠ s.target (B.index ⟨b, i⟩) then (1 : ℕ) else 0) =
      ∑ i : Fin n, if p.rank i 0 ≠ s.target i then (1 : ℕ) else 0
    exact B.sum_examples (fun i : Fin n => if p.rank i 0 ≠ s.target i then (1 : ℕ) else 0)
  | top5 =>
    change (∑ b, ∑ i : Fin (B.size b),
      if ∀ k, p.rank (B.index ⟨b, i⟩) k ≠ s.target (B.index ⟨b, i⟩) then (1 : ℕ) else 0) =
      ∑ i : Fin n, if ∀ k, p.rank i k ≠ s.target i then (1 : ℕ) else 0
    exact B.sum_examples (fun i : Fin n => if ∀ k, p.rank i k ≠ s.target i then (1 : ℕ) else 0)

/-- The source's percentage-times-size accumulation, interpreted exactly. -/
def aggregatePercent (B : BatchPartition n batches) (metric : ClassificationMetric)
    (s : EvaluationSet n classes) (p : RankedPredictions n classes) : ℚ :=
  (∑ b, batchPercent metric (B.evaluationSet s b) (B.predictions p b) * (B.size b : ℚ)) /
    (∑ b, (B.size b : ℚ))

theorem weighted_sum (B : BatchPartition n batches) (metric : ClassificationMetric)
    (s : EvaluationSet n classes) (p : RankedPredictions n classes) :
    (∑ b, batchPercent metric (B.evaluationSet s b) (B.predictions p b) * (B.size b : ℚ)) =
      100 * (errorCount metric s p : ℚ) := by
  simp_rw [batchPercent_mul_size]
  rw [← Finset.mul_sum]
  have he : (∑ b, (errorCount metric (B.evaluationSet s b) (B.predictions p b) : ℚ)) =
      (errorCount metric s p : ℚ) := by
    exact_mod_cast B.sum_errorCount metric s p
  rw [he]

theorem aggregatePercent_eq_rate (B : BatchPartition n batches) (metric : ClassificationMetric)
    (s : EvaluationSet n classes) (p : RankedPredictions n classes) :
    B.aggregatePercent metric s p = 100 * (checkedCounts s p).rate metric := by
  have hn : (∑ b, (B.size b : ℚ)) = (n : ℚ) := by
    exact_mod_cast B.total_size
  rw [aggregatePercent, B.weighted_sum, hn, rate_eq_errorCount]
  ring

theorem aggregate_crop_scores (B : BatchPartition n batches) (metric : ClassificationMetric)
    (s : EvaluationSet n classes) (output : CropOutput n crops classes)
    (orders : ∀ i, OrderedRanking (cropScores output i)) (h : 5 ≤ classes) :
    B.aggregatePercent metric s (cropPredictions output orders h) =
      100 * (checkedCounts s (cropPredictions output orders h)).rate metric :=
  B.aggregatePercent_eq_rate metric s (cropPredictions output orders h)

/-- Independently supplied local identifiers and targets must agree pointwise
with the supplied combined set. Counts and rates are not premises. -/
def DataAgree (B : BatchPartition n batches) (s : EvaluationSet n classes)
    (localSets : ∀ b, EvaluationSet (B.size b) classes) : Prop :=
  ∀ b i, (localSets b).exampleId i = s.exampleId (B.index ⟨b, i⟩) ∧
    (localSets b).target i = s.target (B.index ⟨b, i⟩)

instance (B : BatchPartition n batches) (s : EvaluationSet n classes)
    (localSets : ∀ b, EvaluationSet (B.size b) classes) :
    Decidable (B.DataAgree s localSets) := by
  unfold DataAgree
  infer_instance

def checkDataAgreement (B : BatchPartition n batches) (s : EvaluationSet n classes)
    (localSets : ∀ b, EvaluationSet (B.size b) classes) : Bool :=
  decide (B.DataAgree s localSets)

@[simp] theorem checkDataAgreement_eq_true (B : BatchPartition n batches)
    (s : EvaluationSet n classes) (localSets : ∀ b, EvaluationSet (B.size b) classes) :
    B.checkDataAgreement s localSets = true ↔ B.DataAgree s localSets := by
  simp [checkDataAgreement]

theorem checkDataAgreement_rejects_mismatch (B : BatchPartition n batches)
    (s : EvaluationSet n classes) (localSets : ∀ b, EvaluationSet (B.size b) classes)
    (b : Fin batches) (i : Fin (B.size b))
    (mismatch : (localSets b).exampleId i ≠ s.exampleId (B.index ⟨b, i⟩) ∨
      (localSets b).target i ≠ s.target (B.index ⟨b, i⟩)) :
    B.checkDataAgreement s localSets = false := by
  have disagree : ¬ B.DataAgree s localSets := by
    intro h
    rcases mismatch with hid | ht
    · exact hid (h b i).1
    · exact ht (h b i).2
  simp [checkDataAgreement, disagree]

theorem supplied_identifiers_injective (B : BatchPartition n batches)
    (s : EvaluationSet n classes) (localSets : ∀ b, EvaluationSet (B.size b) classes)
    (agree : B.DataAgree s localSets) :
    Function.Injective (fun x : (Σ b, Fin (B.size b)) => (localSets x.1).exampleId x.2) := by
  intro x y hxy
  apply B.index.injective
  apply s.uniqueIds
  exact (agree x.1 x.2).1.symm.trans (hxy.trans (agree y.1 y.2).1)

theorem checkDataAgreement_rejects_repeated_identifier (B : BatchPartition n batches)
    (s : EvaluationSet n classes) (localSets : ∀ b, EvaluationSet (B.size b) classes)
    (x y : Σ b, Fin (B.size b)) (different : x ≠ y)
    (repeated : (localSets x.1).exampleId x.2 = (localSets y.1).exampleId y.2) :
    B.checkDataAgreement s localSets = false := by
  have disagree : ¬ B.DataAgree s localSets := by
    intro h
    exact different (B.supplied_identifiers_injective s localSets h repeated)
  simp [checkDataAgreement, disagree]

/-- Use the inverse bijection to retain each supplied local ranking exactly. -/
def combinedPredictions (B : BatchPartition n batches)
    (localPredictions : ∀ b, RankedPredictions (B.size b) classes) :
    RankedPredictions n classes where
  rank i := (localPredictions (B.index.symm i).1).rank (B.index.symm i).2
  distinct i := (localPredictions (B.index.symm i).1).distinct (B.index.symm i).2

@[simp] theorem combinedPredictions_rank (B : BatchPartition n batches)
    (localPredictions : ∀ b, RankedPredictions (B.size b) classes)
    (b : Fin batches) (i : Fin (B.size b)) (k : Fin 5) :
    (B.combinedPredictions localPredictions).rank (B.index ⟨b, i⟩) k =
      (localPredictions b).rank i k := by
  exact congrArg
    (fun x : (Σ b : Fin batches, Fin (B.size b)) =>
      (localPredictions x.1).rank x.2 k)
    (B.index.symm_apply_apply ⟨b, i⟩)

theorem predictions_combined_rank (B : BatchPartition n batches)
    (localPredictions : ∀ b, RankedPredictions (B.size b) classes)
    (b : Fin batches) (i : Fin (B.size b)) (k : Fin 5) :
    (B.predictions (B.combinedPredictions localPredictions) b).rank i k =
      (localPredictions b).rank i k :=
  B.combinedPredictions_rank localPredictions b i k

theorem sum_supplied_errorCount (B : BatchPartition n batches) (metric : ClassificationMetric)
    (s : EvaluationSet n classes) (localSets : ∀ b, EvaluationSet (B.size b) classes)
    (localPredictions : ∀ b, RankedPredictions (B.size b) classes)
    (agree : B.DataAgree s localSets) :
    (∑ b, errorCount metric (localSets b) (localPredictions b)) =
      errorCount metric s (B.combinedPredictions localPredictions) := by
  have ht : ∀ b i, (localSets b).target i = s.target (B.index ⟨b, i⟩) :=
    fun b i => (agree b i).2
  cases metric with
  | top1 =>
    change (∑ b, ∑ i, if (localPredictions b).rank i 0 ≠ (localSets b).target i then 1 else 0) =
      ∑ i, if (B.combinedPredictions localPredictions).rank i 0 ≠ s.target i then 1 else 0
    simpa only [combinedPredictions_rank, ← ht] using B.sum_examples
      (fun i => if (B.combinedPredictions localPredictions).rank i 0 ≠ s.target i
        then (1 : ℕ) else 0)
  | top5 =>
    change (∑ b, ∑ i, if ∀ k, (localPredictions b).rank i k ≠ (localSets b).target i
        then 1 else 0) =
      ∑ i, if ∀ k, (B.combinedPredictions localPredictions).rank i k ≠ s.target i
        then 1 else 0
    simpa only [combinedPredictions_rank, ← ht] using B.sum_examples
      (fun i => if ∀ k, (B.combinedPredictions localPredictions).rank i k ≠ s.target i
        then (1 : ℕ) else 0)

theorem sum_supplied_correctCount (B : BatchPartition n batches) (metric : ClassificationMetric)
    (s : EvaluationSet n classes) (localSets : ∀ b, EvaluationSet (B.size b) classes)
    (localPredictions : ∀ b, RankedPredictions (B.size b) classes)
    (agree : B.DataAgree s localSets) :
    (∑ b, correctCount metric (localSets b) (localPredictions b)) =
      correctCount metric s (B.combinedPredictions localPredictions) := by
  have ht : (∑ b, correctCount metric (localSets b) (localPredictions b)) +
      (∑ b, errorCount metric (localSets b) (localPredictions b)) = n := by
    rw [← Finset.sum_add_distrib]
    simp_rw [correct_add_error]
    exact B.total_size
  rw [B.sum_supplied_errorCount metric s localSets localPredictions agree] at ht
  have hc := correct_add_error metric s (B.combinedPredictions localPredictions)
  omega

def suppliedAggregatePercent (B : BatchPartition n batches) (metric : ClassificationMetric)
    (localSets : ∀ b, EvaluationSet (B.size b) classes)
    (localPredictions : ∀ b, RankedPredictions (B.size b) classes) : ℚ :=
  (∑ b, batchPercent metric (localSets b) (localPredictions b) * (B.size b : ℚ)) /
    (∑ b, (B.size b : ℚ))

theorem supplied_weighted_sum (B : BatchPartition n batches) (metric : ClassificationMetric)
    (s : EvaluationSet n classes) (localSets : ∀ b, EvaluationSet (B.size b) classes)
    (localPredictions : ∀ b, RankedPredictions (B.size b) classes)
    (agree : B.DataAgree s localSets) :
    (∑ b, batchPercent metric (localSets b) (localPredictions b) * (B.size b : ℚ)) =
      100 * (errorCount metric s (B.combinedPredictions localPredictions) : ℚ) := by
  simp_rw [batchPercent_mul_size]
  rw [← Finset.mul_sum]
  have he : (∑ b, (errorCount metric (localSets b) (localPredictions b) : ℚ)) =
      (errorCount metric s (B.combinedPredictions localPredictions) : ℚ) := by
    exact_mod_cast B.sum_supplied_errorCount metric s localSets localPredictions agree
  rw [he]

theorem total_weight_pos (B : BatchPartition n batches) (s : EvaluationSet n classes) :
    0 < ∑ b, (B.size b : ℚ) := by
  have hn : (∑ b, (B.size b : ℚ)) = (n : ℚ) := by exact_mod_cast B.total_size
  rw [hn]
  exact_mod_cast s.nonempty

theorem suppliedAggregatePercent_eq_rate (B : BatchPartition n batches)
    (metric : ClassificationMetric) (s : EvaluationSet n classes)
    (localSets : ∀ b, EvaluationSet (B.size b) classes)
    (localPredictions : ∀ b, RankedPredictions (B.size b) classes)
    (agree : B.DataAgree s localSets) :
    B.suppliedAggregatePercent metric localSets localPredictions =
      100 * (checkedCounts s (B.combinedPredictions localPredictions)).rate metric := by
  have hn : (∑ b, (B.size b : ℚ)) = (n : ℚ) := by exact_mod_cast B.total_size
  rw [suppliedAggregatePercent,
    B.supplied_weighted_sum metric s localSets localPredictions agree, hn, rate_eq_errorCount]
  ring

/-- A virtual matrix assembled from local rows. It need not be allocated by Torch. -/
def combinedCropOutput (B : BatchPartition n batches) (hc : 0 < crops)
    (outputs : ∀ b, CropOutput (B.size b) crops classes) : CropOutput n crops classes where
  crops_pos := hc
  values row c :=
    let pair : Fin n × Fin crops := finProdFinEquiv.symm row
    let position := B.index.symm pair.1
    (outputs position.1).values (cropRow position.2 pair.2) c

@[simp] theorem combinedCropOutput_row (B : BatchPartition n batches) (hc : 0 < crops)
    (outputs : ∀ b, CropOutput (B.size b) crops classes)
    (b : Fin batches) (i : Fin (B.size b)) (k : Fin crops) (c : Fin classes) :
    (B.combinedCropOutput hc outputs).values (cropRow (B.index ⟨b, i⟩) k) c =
      (outputs b).values (cropRow i k) c := by
  exact
    (congrArg
      (fun pair : Fin n × Fin crops =>
        (outputs (B.index.symm pair.1).1).values
          (cropRow (B.index.symm pair.1).2 pair.2) c)
      ((finProdFinEquiv : Fin n × Fin crops ≃ Fin (n * crops)).symm_apply_apply
        (B.index ⟨b, i⟩, k))).trans
      (congrArg
        (fun x : (Σ b : Fin batches, Fin (B.size b)) =>
          (outputs x.1).values (cropRow x.2 k) c)
        (B.index.symm_apply_apply ⟨b, i⟩))

@[simp] theorem combinedCropOutput_scores (B : BatchPartition n batches) (hc : 0 < crops)
    (outputs : ∀ b, CropOutput (B.size b) crops classes)
    (b : Fin batches) (i : Fin (B.size b)) (c : Fin classes) :
    cropScores (B.combinedCropOutput hc outputs) (B.index ⟨b, i⟩) c =
      cropScores (outputs b) i c := by
  simp only [cropScores, combinedCropOutput_row]

theorem total_crop_rows (B : BatchPartition n batches) (crops : ℕ) :
    (∑ b, B.size b * crops) = n * crops := by
  rw [← Finset.sum_mul, B.total_size]

theorem sum_crop_weights (B : BatchPartition n batches) (hc : 0 < crops)
    (outputs : ∀ b, CropOutput (B.size b) crops classes) :
    (∑ b, cropWeight (outputs b)) = cropWeight (B.combinedCropOutput hc outputs) := by
  simp only [cropWeight_eq_size]
  exact_mod_cast B.total_size

theorem sum_crop_weights_pos (B : BatchPartition n batches) (s : EvaluationSet n classes)
    (outputs : ∀ b, CropOutput (B.size b) crops classes) :
    0 < ∑ b, cropWeight (outputs b) := by
  simpa only [cropWeight_eq_size] using B.total_weight_pos s

/-- Supplied reduced scores are independent inputs, not definitions by crop sum. -/
def combinedReducedScores (B : BatchPartition n batches)
    (reduced : ∀ b, Fin (B.size b) → Fin classes → ℚ)
    (i : Fin n) (c : Fin classes) : ℚ :=
  reduced (B.index.symm i).1 (B.index.symm i).2 c

@[simp] theorem combinedReducedScores_at (B : BatchPartition n batches)
    (reduced : ∀ b, Fin (B.size b) → Fin classes → ℚ)
    (b : Fin batches) (i : Fin (B.size b)) (c : Fin classes) :
    B.combinedReducedScores reduced (B.index ⟨b, i⟩) c = reduced b i c := by
  exact congrArg
    (fun x : (Σ b : Fin batches, Fin (B.size b)) =>
      reduced x.1 x.2 c)
    (B.index.symm_apply_apply ⟨b, i⟩)

theorem combinedPredictions_spec (B : BatchPartition n batches)
    (reduced : ∀ b, Fin (B.size b) → Fin classes → ℚ)
    (localPredictions : ∀ b, RankedPredictions (B.size b) classes)
    (valid : ∀ b i, TopFiveSpec (reduced b i) ((localPredictions b).rank i)) (i : Fin n) :
    TopFiveSpec (B.combinedReducedScores reduced i)
      ((B.combinedPredictions localPredictions).rank i) :=
  valid (B.index.symm i).1 (B.index.symm i).2

/-- Exact reduction is an additional finite equality, not native arithmetic semantics. -/
def ExactReductionAgreement (B : BatchPartition n batches)
    (outputs : ∀ b, CropOutput (B.size b) crops classes)
    (reduced : ∀ b, Fin (B.size b) → Fin classes → ℚ) : Prop :=
  ∀ b i c, reduced b i c = cropScores (outputs b) i c

instance (B : BatchPartition n batches) (outputs : ∀ b, CropOutput (B.size b) crops classes)
    (reduced : ∀ b, Fin (B.size b) → Fin classes → ℚ) :
    Decidable (B.ExactReductionAgreement outputs reduced) := by
  unfold ExactReductionAgreement
  infer_instance

def checkExactReduction (B : BatchPartition n batches)
    (outputs : ∀ b, CropOutput (B.size b) crops classes)
    (reduced : ∀ b, Fin (B.size b) → Fin classes → ℚ) : Bool :=
  decide (B.ExactReductionAgreement outputs reduced)

@[simp] theorem checkExactReduction_eq_true (B : BatchPartition n batches)
    (outputs : ∀ b, CropOutput (B.size b) crops classes)
    (reduced : ∀ b, Fin (B.size b) → Fin classes → ℚ) :
    B.checkExactReduction outputs reduced = true ↔ B.ExactReductionAgreement outputs reduced := by
  simp [checkExactReduction]

theorem checkExactReduction_rejects_mismatch (B : BatchPartition n batches)
    (outputs : ∀ b, CropOutput (B.size b) crops classes)
    (reduced : ∀ b, Fin (B.size b) → Fin classes → ℚ)
    (b : Fin batches) (i : Fin (B.size b)) (c : Fin classes)
    (mismatch : reduced b i c ≠ cropScores (outputs b) i c) :
    B.checkExactReduction outputs reduced = false := by
  have disagree : ¬ B.ExactReductionAgreement outputs reduced := by
    intro h
    exact mismatch (h b i c)
  simp [checkExactReduction, disagree]

theorem combinedReducedScores_eq_cropScores (B : BatchPartition n batches) (hc : 0 < crops)
    (outputs : ∀ b, CropOutput (B.size b) crops classes)
    (reduced : ∀ b, Fin (B.size b) → Fin classes → ℚ)
    (exactReduction : B.ExactReductionAgreement outputs reduced) (i : Fin n) (c : Fin classes) :
    B.combinedReducedScores reduced i c = cropScores (B.combinedCropOutput hc outputs) i c := by
  calc
    _ = cropScores (outputs (B.index.symm i).1) (B.index.symm i).2 c :=
      exactReduction (B.index.symm i).1 (B.index.symm i).2 c
    _ = cropScores (B.combinedCropOutput hc outputs)
        (B.index ⟨(B.index.symm i).1, (B.index.symm i).2⟩) c :=
      (B.combinedCropOutput_scores hc outputs (B.index.symm i).1 (B.index.symm i).2 c).symm
    _ = _ := by simp

theorem combinedPredictions_exact_crop_spec (B : BatchPartition n batches) (hc : 0 < crops)
    (outputs : ∀ b, CropOutput (B.size b) crops classes)
    (reduced : ∀ b, Fin (B.size b) → Fin classes → ℚ)
    (localPredictions : ∀ b, RankedPredictions (B.size b) classes)
    (valid : ∀ b i, TopFiveSpec (reduced b i) ((localPredictions b).rank i))
    (exactReduction : B.ExactReductionAgreement outputs reduced) (i : Fin n) :
    TopFiveSpec (cropScores (B.combinedCropOutput hc outputs) i)
      ((B.combinedPredictions localPredictions).rank i) := by
  have he : B.combinedReducedScores reduced i = cropScores (B.combinedCropOutput hc outputs) i :=
    funext (fun c => B.combinedReducedScores_eq_cropScores hc outputs reduced exactReduction i c)
  rw [← he]
  exact B.combinedPredictions_spec reduced localPredictions valid i

/-- Weights are each local output's row count divided by its positive crop count. -/
def suppliedCropAggregatePercent (B : BatchPartition n batches) (metric : ClassificationMetric)
    (localSets : ∀ b, EvaluationSet (B.size b) classes)
    (localPredictions : ∀ b, RankedPredictions (B.size b) classes)
    (outputs : ∀ b, CropOutput (B.size b) crops classes) : ℚ :=
  (∑ b, batchPercent metric (localSets b) (localPredictions b) * cropWeight (outputs b)) /
    (∑ b, cropWeight (outputs b))

theorem suppliedCropAggregatePercent_eq_rate (B : BatchPartition n batches)
    (metric : ClassificationMetric) (s : EvaluationSet n classes)
    (localSets : ∀ b, EvaluationSet (B.size b) classes)
    (localPredictions : ∀ b, RankedPredictions (B.size b) classes)
    (outputs : ∀ b, CropOutput (B.size b) crops classes) (agree : B.DataAgree s localSets) :
    B.suppliedCropAggregatePercent metric localSets localPredictions outputs =
      100 * (checkedCounts s (B.combinedPredictions localPredictions)).rate metric := by
  simpa only [suppliedCropAggregatePercent, suppliedAggregatePercent, cropWeight_eq_size] using
    B.suppliedAggregatePercent_eq_rate metric s localSets localPredictions agree

/-- Compose supplied local ranks and reduced scores together with row-quotient
aggregation. No exact-reduction or freshly chosen global-ranking premise is used. -/
theorem supplied_crop_scoring (B : BatchPartition n batches) (metric : ClassificationMetric)
    (s : EvaluationSet n classes) (localSets : ∀ b, EvaluationSet (B.size b) classes)
    (localPredictions : ∀ b, RankedPredictions (B.size b) classes)
    (outputs : ∀ b, CropOutput (B.size b) crops classes)
    (reduced : ∀ b, Fin (B.size b) → Fin classes → ℚ)
    (agree : B.DataAgree s localSets)
    (valid : ∀ b i, TopFiveSpec (reduced b i) ((localPredictions b).rank i)) :
    (∀ b i k, (B.predictions (B.combinedPredictions localPredictions) b).rank i k =
      (localPredictions b).rank i k) ∧
    (∀ i, TopFiveSpec (B.combinedReducedScores reduced i)
      ((B.combinedPredictions localPredictions).rank i)) ∧
    B.suppliedCropAggregatePercent metric localSets localPredictions outputs =
      100 * (checkedCounts s (B.combinedPredictions localPredictions)).rate metric := by
  exact ⟨B.predictions_combined_rank localPredictions,
    B.combinedPredictions_spec reduced localPredictions valid,
    B.suppliedCropAggregatePercent_eq_rate metric s localSets localPredictions outputs agree⟩

/-- Successful checks on the independently supplied raw arrays preserve those
same one-based class numbers through global assembly and aggregation. -/
theorem supplied_checked_crop_scoring (B : BatchPartition n batches)
    (metric : ClassificationMetric) (s : EvaluationSet n classes)
    (localSets : ∀ b, EvaluationSet (B.size b) classes)
    (localPredictions : ∀ b, RankedPredictions (B.size b) classes)
    (outputs : ∀ b, CropOutput (B.size b) crops classes)
    (reduced : ∀ b, Fin (B.size b) → Fin classes → ℚ)
    (raw : ∀ b, Fin (B.size b) → Fin 5 → ℕ)
    (agree : B.DataAgree s localSets)
    (accepted : ∀ b, decodeReturnedIndices (reduced b) (raw b) = some (localPredictions b)) :
    (∀ b i k, oneBased ((B.combinedPredictions localPredictions).rank (B.index ⟨b, i⟩) k) =
      raw b i k) ∧
    (∀ i, TopFiveSpec (B.combinedReducedScores reduced i)
      ((B.combinedPredictions localPredictions).rank i)) ∧
    B.suppliedCropAggregatePercent metric localSets localPredictions outputs =
      100 * (checkedCounts s (B.combinedPredictions localPredictions)).rate metric := by
  have valid : ∀ b i, TopFiveSpec (reduced b i) ((localPredictions b).rank i) :=
    fun b => (decodeReturnedIndices_sound (reduced b) (raw b) (localPredictions b) (accepted b)).1
  refine ⟨?_, B.combinedPredictions_spec reduced localPredictions valid,
    B.suppliedCropAggregatePercent_eq_rate metric s localSets localPredictions outputs agree⟩
  intro b i k
  rw [combinedPredictions_rank]
  exact (decodeReturnedIndices_sound (reduced b) (raw b) (localPredictions b) (accepted b)).2 i k

end BatchPartition

theorem unequal_batch_weights_matter :
    ((100 : ℚ) * 1 + 0 * 3) / (1 + 3) = 25 ∧ ((100 : ℚ) + 0) / 2 = 50 := by
  norm_num

end AdamW.Scoring
