import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace AdamW

structure ClassificationCounts where
  examples : ℕ
  top1Errors : ℕ
  top5Errors : ℕ
  examples_pos : 0 < examples
  top5_le_top1 : top5Errors ≤ top1Errors
  top1_le_examples : top1Errors ≤ examples

def ClassificationCounts.top1Rate (c : ClassificationCounts) : ℚ :=
  (c.top1Errors : ℚ) / c.examples

def ClassificationCounts.top5Rate (c : ClassificationCounts) : ℚ :=
  (c.top5Errors : ℚ) / c.examples

theorem ClassificationCounts.rate_bounds (c : ClassificationCounts) :
    0 ≤ c.top5Rate ∧ c.top5Rate ≤ c.top1Rate ∧ c.top1Rate ≤ 1 := by
  have hn : (0 : ℚ) < c.examples := by exact_mod_cast c.examples_pos
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hn)
  constructor
  · apply (div_le_div_iff_of_pos_right hn).mpr
    exact_mod_cast c.top5_le_top1
  · exact (div_le_one hn).mpr (by exact_mod_cast c.top1_le_examples)

def ClassificationCounts.merge (a b : ClassificationCounts) : ClassificationCounts where
  examples := a.examples + b.examples
  top1Errors := a.top1Errors + b.top1Errors
  top5Errors := a.top5Errors + b.top5Errors
  examples_pos := Nat.add_pos_left a.examples_pos _
  top5_le_top1 := Nat.add_le_add a.top5_le_top1 b.top5_le_top1
  top1_le_examples := Nat.add_le_add a.top1_le_examples b.top1_le_examples

/-- Unequal batches are combined by their example counts, not equal weights. -/
theorem ClassificationCounts.merge_rate (a b : ClassificationCounts) :
    (a.merge b).top1Rate =
      ((a.examples : ℚ) * a.top1Rate + (b.examples : ℚ) * b.top1Rate) /
        (a.examples + b.examples) := by
  have ha : (a.examples : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt a.examples_pos
  have hb : (b.examples : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt b.examples_pos
  simp only [ClassificationCounts.top1Rate, ClassificationCounts.merge, Nat.cast_add]
  field_simp

def relativeImprovement (baseline candidate : ℚ) : ℚ :=
  (baseline - candidate) / baseline

theorem relativeImprovement_pos_iff (baseline candidate : ℚ) (h : 0 < baseline) :
    0 < relativeImprovement baseline candidate ↔ candidate < baseline := by
  rw [relativeImprovement, div_pos_iff_of_pos_right h, sub_pos]

structure EvaluationRecord where
  runId : String
  configurationId : String
  seedId : String
  checkpointId : String
  splitId : String
  epoch : ℕ
  updates : ℕ
  counts : ClassificationCounts

inductive RunStatus where
  | complete
  | «partial»
  | failed
  | missing
  deriving DecidableEq, Repr

/-- Membership and all alternatives are part of the selection proposition. -/
def IsMinimizer {ι : Type*} (eligible : Finset ι) (score : ι → ℚ) (selected : ι) : Prop :=
  selected ∈ eligible ∧ ∀ i ∈ eligible, score selected ≤ score i

theorem minimizers_equal_score {ι : Type*} (eligible : Finset ι) (score : ι → ℚ)
    {a b : ι} (ha : IsMinimizer eligible score a) (hb : IsMinimizer eligible score b) :
    score a = score b :=
  le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)

inductive ClassificationMetric where
  | top1
  | top5
  deriving DecidableEq, Repr

def ClassificationCounts.rate (c : ClassificationCounts) : ClassificationMetric → ℚ
  | .top1 => c.top1Rate
  | .top5 => c.top5Rate

/-- The exact finite examples and labels are shared by both evaluations.
An identifier's relationship to an external dataset is a separate obligation. -/
structure EvaluationSet (n classes : ℕ) where
  nonempty : 0 < n
  exampleId : Fin n → String
  uniqueIds : Function.Injective exampleId
  target : Fin n → Fin classes

structure RankedPredictions (n classes : ℕ) where
  rank : Fin n → Fin 5 → Fin classes
  distinct : ∀ i, Function.Injective (rank i)

variable {n classes : ℕ}

def top1ErrorCount (s : EvaluationSet n classes) (p : RankedPredictions n classes) : ℕ :=
  ∑ i : Fin n, if p.rank i 0 ≠ s.target i then 1 else 0

def top5ErrorCount (s : EvaluationSet n classes) (p : RankedPredictions n classes) : ℕ :=
  ∑ i : Fin n, if ∀ k, p.rank i k ≠ s.target i then 1 else 0

theorem prediction_error_bounds (s : EvaluationSet n classes)
    (p : RankedPredictions n classes) :
    top5ErrorCount s p ≤ top1ErrorCount s p ∧ top1ErrorCount s p ≤ n := by
  constructor
  · apply Finset.sum_le_sum
    intro i _
    by_cases h : ∀ k, p.rank i k ≠ s.target i
    · simp [h]
    · simp [h]
  · calc
      _ ≤ ∑ _i : Fin n, 1 := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> omega
      _ = n := by simp

def checkedCounts (s : EvaluationSet n classes) (p : RankedPredictions n classes) :
    ClassificationCounts where
  examples := n
  top1Errors := top1ErrorCount s p
  top5Errors := top5ErrorCount s p
  examples_pos := s.nonempty
  top5_le_top1 := (prediction_error_bounds s p).1
  top1_le_examples := (prediction_error_bounds s p).2

/-- An exact comparison on a shared finite evaluation set. This neither asserts
execution provenance nor establishes population generalization. -/
def ObservedImprovement (metric : ClassificationMetric) (s : EvaluationSet n classes)
    (baseline candidate : RankedPredictions n classes) : Prop :=
  (checkedCounts s candidate).rate metric < (checkedCounts s baseline).rate metric

theorem checkedCounts_same_examples (s : EvaluationSet n classes)
    (a b : RankedPredictions n classes) :
    (checkedCounts s a).examples = (checkedCounts s b).examples := rfl

/-- Cross multiplication is an exact checker target for rational finite rates. -/
theorem top1Rate_lt_iff (a b : ClassificationCounts) :
    a.top1Rate < b.top1Rate ↔ a.top1Errors * b.examples < b.top1Errors * a.examples := by
  have ha : (0 : ℚ) < a.examples := by exact_mod_cast a.examples_pos
  have hb : (0 : ℚ) < b.examples := by exact_mod_cast b.examples_pos
  rw [ClassificationCounts.top1Rate, ClassificationCounts.top1Rate,
    div_lt_div_iff₀ ha hb]
  norm_cast

end AdamW
