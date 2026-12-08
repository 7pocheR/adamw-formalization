import AdamW.BinaryFloat
import AdamW.Evidence
import Init.Data.Float.Model.Unpacked.Operations.Add
import Init.Data.Float.Model.Unpacked.Operations.Sub
import Init.Data.Float.Model.Unpacked.Operations.Mul
import Init.Data.Float.Model.Unpacked.Operations.Div
import Init.Data.Float.Model.Unpacked.Operations.OfNat

/-! Ordered binary64 model for the scalar classification metric sequence in
the released train.lua. Every operation packs before the next one. This is a
specified numerical interpretation, not a proof about an external LuaJIT/Torch
primitive or an authenticated trace. Original supplied words are kept intact. -/

namespace AdamW.MetricArithmetic

abbrev Scalar := BinaryFloat.Word BinaryFloat.binary64

private abbrev fmt := BinaryFloat.binary64

def nat64 (n : Nat) : Scalar :=
  Float.Model.UnpackedFloat.pack fmt (Float.Model.UnpackedFloat.ofNat fmt n)

def add64 (a b : Scalar) : Scalar :=
  Float.Model.UnpackedFloat.pack fmt (Float.Model.UnpackedFloat.add fmt
    (Float.Model.UnpackedFloat.unpack fmt a) (Float.Model.UnpackedFloat.unpack fmt b))

def sub64 (a b : Scalar) : Scalar :=
  Float.Model.UnpackedFloat.pack fmt (Float.Model.UnpackedFloat.sub fmt
    (Float.Model.UnpackedFloat.unpack fmt a) (Float.Model.UnpackedFloat.unpack fmt b))

def mul64 (a b : Scalar) : Scalar :=
  Float.Model.UnpackedFloat.pack fmt (Float.Model.UnpackedFloat.mul fmt
    (Float.Model.UnpackedFloat.unpack fmt a) (Float.Model.UnpackedFloat.unpack fmt b))

def div64 (a b : Scalar) : Scalar :=
  Float.Model.UnpackedFloat.pack fmt (Float.Model.UnpackedFloat.div fmt
    (Float.Model.UnpackedFloat.unpack fmt a) (Float.Model.UnpackedFloat.unpack fmt b))

structure BatchInput where
  examples : Nat
  correct : Nat
  positive : 0 < examples
  bounded : correct ≤ examples

def metricErrors (counts : ClassificationCounts) : ClassificationMetric → Nat
  | .top1 => counts.top1Errors
  | .top5 => counts.top5Errors

def BatchInput.ofCounts (counts : ClassificationCounts) (metric : ClassificationMetric) :
    BatchInput where
  examples := counts.examples
  correct := counts.examples - metricErrors counts metric
  positive := counts.examples_pos
  bounded := Nat.sub_le _ _

theorem BatchInput.ofCounts_errors (counts : ClassificationCounts)
    (metric : ClassificationMetric) :
    counts.examples - (BatchInput.ofCounts counts metric).correct =
      metricErrors counts metric := by
  have bound : metricErrors counts metric ≤ counts.examples := by
    cases metric
    · exact counts.top1_le_examples
    · exact counts.top5_le_top1.trans counts.top1_le_examples
  simp only [BatchInput.ofCounts]
  omega

structure BatchWords where
  correct : Scalar
  denominator : Scalar
  weight : Scalar
  ratio : Scalar
  fraction : Scalar
  percent : Scalar
  weighted : Scalar
  deriving DecidableEq, Repr

def BatchWords.words (w : BatchWords) : List Scalar :=
  [w.correct, w.denominator, w.weight, w.ratio, w.fraction, w.percent, w.weighted]

/-- One crop: the outer accumulation weight still performs division by one.
The scoring denominator is the original post-reduction row count. -/
def replayBatch (correct examples : Nat) : BatchWords :=
  let c := nat64 correct
  let n := nat64 examples
  let weight := div64 n (nat64 1)
  let ratio := div64 c n
  let fraction := sub64 (nat64 1) ratio
  let percent := mul64 fraction (nat64 100)
  ⟨c, n, weight, ratio, fraction, percent, mul64 percent weight⟩

/-- Node checks use exact word equality and independently check the input
integer meanings. Finiteness is required even for intermediate results. -/
def BatchAccepted (input : BatchInput) (w : BatchWords) : Prop :=
  w.correct = nat64 input.correct ∧ w.denominator = nat64 input.examples ∧
  w.weight = div64 w.denominator (nat64 1) ∧
  w.ratio = div64 w.correct w.denominator ∧
  w.fraction = sub64 (nat64 1) w.ratio ∧
  w.percent = mul64 w.fraction (nat64 100) ∧
  w.weighted = mul64 w.percent w.weight ∧
  BinaryFloat.toRat w.correct = some (input.correct : Rat) ∧
  BinaryFloat.toRat w.denominator = some (input.examples : Rat) ∧
  BinaryFloat.toRat w.weight = some (input.examples : Rat) ∧
  (w.words.all (fun word => (BinaryFloat.toRat word).isSome)) = true

instance (input : BatchInput) (w : BatchWords) : Decidable (BatchAccepted input w) := by
  unfold BatchAccepted
  infer_instance

theorem BatchAccepted.replay {input : BatchInput} {w : BatchWords}
    (accepted : BatchAccepted input w) : w = replayBatch input.correct input.examples := by
  obtain ⟨hc, hn, hw, hr, hf, hp, hweighted, _⟩ := accepted
  cases w
  simp_all only [replayBatch, BatchWords.mk.injEq]

structure State where
  sum : Scalar
  counter : Scalar
  deriving DecidableEq, Repr

def initial : State := ⟨nat64 0, nat64 0⟩

def advance (state : State) (input : BatchInput) : State :=
  let w := replayBatch input.correct input.examples
  ⟨add64 state.sum w.weighted, add64 state.counter w.weight⟩

structure StepWords where
  incoming : State
  batch : BatchWords
  outgoing : State
  deriving DecidableEq, Repr

def StepAccepted (seenExamples : Nat) (state : State) (input : BatchInput)
    (w : StepWords) : Prop :=
  w.incoming = state ∧ BatchAccepted input w.batch ∧
  w.outgoing.sum = add64 w.incoming.sum w.batch.weighted ∧
  w.outgoing.counter = add64 w.incoming.counter w.batch.weight ∧
  BinaryFloat.toRat w.incoming.counter = some (seenExamples : Rat) ∧
  BinaryFloat.toRat w.outgoing.counter = some ((seenExamples + input.examples : Nat) : Rat) ∧
  (BinaryFloat.toRat w.incoming.sum).isSome = true ∧
  (BinaryFloat.toRat w.outgoing.sum).isSome = true

instance (seenExamples : Nat) (state : State) (input : BatchInput) (w : StepWords) :
    Decidable (StepAccepted seenExamples state input w) := by
  unfold StepAccepted
  infer_instance

theorem StepAccepted.advance {seenExamples : Nat} {state : State} {input : BatchInput}
    {w : StepWords} (accepted : StepAccepted seenExamples state input w) :
    w.outgoing = advance state input := by
  obtain ⟨hi, hb, hs, hc, _⟩ := accepted
  have he := hb.replay
  cases w with
  | mk incoming batch outgoing =>
      cases outgoing
      simp_all only [MetricArithmetic.advance, State.mk.injEq]

/-- Each supplied step is checked at its original position, with adjacent
states joined. Length mismatch rejects instead of truncating either list. -/
def checkSteps : Nat → State → List BatchInput → List StepWords → Option State
  | _, state, [], [] => some state
  | seenExamples, state, input :: inputs, words :: rest =>
      if StepAccepted seenExamples state input words then
        checkSteps (seenExamples + input.examples) words.outgoing inputs rest
      else none
  | _, _, _, _ => none

theorem checkSteps_replay (seenExamples : Nat) (state : State)
    (inputs : List BatchInput) (words : List StepWords) (result : State)
    (accepted : checkSteps seenExamples state inputs words = some result) :
    result = inputs.foldl advance state := by
  induction inputs generalizing seenExamples state words with
  | nil =>
      cases words with
      | nil => exact (Option.some.inj accepted).symm
      | cons w ws => simp [checkSteps] at accepted
  | cons input inputs ih =>
      cases words with
      | nil => simp [checkSteps] at accepted
      | cons w ws =>
          simp only [checkSteps] at accepted
          split_ifs at accepted with step
          have tail := ih (seenExamples + input.examples) w.outgoing ws accepted
          simpa only [List.foldl_cons, step.advance] using tail

theorem checkSteps_length (seenExamples : Nat) (state : State)
    (inputs : List BatchInput) (words : List StepWords) (result : State)
    (accepted : checkSteps seenExamples state inputs words = some result) :
    words.length = inputs.length := by
  induction inputs generalizing seenExamples state words with
  | nil =>
      cases words with
      | nil => rfl
      | cons w ws => simp [checkSteps] at accepted
  | cons input inputs ih =>
      cases words with
      | nil => simp [checkSteps] at accepted
      | cons w ws =>
          simp only [checkSteps] at accepted
          split_ifs at accepted with step
          simpa only [List.length_cons] using
            congrArg Nat.succ (ih (seenExamples + input.examples) w.outgoing ws accepted)

def replayFinal (inputs : List BatchInput) : Scalar :=
  let state := inputs.foldl advance initial
  div64 state.sum state.counter

def totalExamples (inputs : List BatchInput) : Nat :=
  (inputs.map BatchInput.examples).sum

def totalErrors (inputs : List BatchInput) : Nat :=
  (inputs.map (fun input => input.examples - input.correct)).sum

def exactPercent (inputs : List BatchInput) : Rat :=
  100 * (totalErrors inputs : Rat) / (totalExamples inputs : Rat)

structure Result where
  originalWord : Scalar
  value : Rat
  exact : Rat
  discrepancy : Rat
  deriving DecidableEq, Repr

/-- The signed discrepancy is computed, never an assumed tolerance. -/
def checkMetric (inputs : List BatchInput) (words : List StepWords) (final : Scalar) :
    Option Result :=
  if inputs.isEmpty then none else
    match checkSteps 0 initial inputs words with
    | none => none
    | some state =>
        if final = div64 state.sum state.counter then
          match BinaryFloat.toRat final with
          | none => none
          | some value => some ⟨final, value, exactPercent inputs, value - exactPercent inputs⟩
        else none

theorem checkMetric_sound (inputs : List BatchInput) (words : List StepWords)
    (final : Scalar) (result : Result) (accepted : checkMetric inputs words final = some result) :
    inputs ≠ [] ∧ words.length = inputs.length ∧ final = replayFinal inputs ∧
    result.originalWord = final ∧ BinaryFloat.toRat final = some result.value ∧
    result.exact = exactPercent inputs ∧ result.discrepancy = result.value - result.exact := by
  unfold checkMetric at accepted
  split_ifs at accepted with empty
  cases hs : checkSteps 0 initial inputs words with
  | none => simp [hs] at accepted
  | some state =>
      simp only [hs] at accepted
      split_ifs at accepted with finalMatch
      cases hv : BinaryFloat.toRat final with
      | none => simp [hv] at accepted
      | some value =>
          simp only [hv] at accepted
          cases Option.some.inj accepted
          refine ⟨?_, checkSteps_length _ _ _ _ _ hs, ?_, rfl, rfl, rfl, rfl⟩
          · intro hnil
            simp [hnil] at empty
          · simpa only [replayFinal, ← checkSteps_replay _ _ _ _ _ hs] using finalMatch

theorem comparison_decomposition {baseline candidate : Result}
    (hb : baseline.discrepancy = baseline.value - baseline.exact)
    (hc : candidate.discrepancy = candidate.value - candidate.exact) :
    candidate.value - baseline.value =
      (candidate.exact - baseline.exact) + (candidate.discrepancy - baseline.discrepancy) := by
  rw [hb, hc]
  ring

end AdamW.MetricArithmetic
