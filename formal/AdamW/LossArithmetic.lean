import AdamW.MatchedLoss
import AdamW.MetricArithmetic

/-!
Ordered scalar loss aggregation from the released train.lua. The original
batch loss is read before the corresponding optimizer update. Each product,
sum, counter addition and final division is a separate binary64 model
operation. The exact comparison quantity is MatchedLoss.meanLoss on those
same decoded batch scalars, with their original unequal batch sizes.

This module starts at supplied finite Lua loss words. It proves neither the
criterion producer nor native LuaJIT instruction correspondence. The signed
rounding discrepancy is computed and is not assumed to vanish or be small.
-/

namespace AdamW.LossArithmetic

open MetricArithmetic (Scalar nat64 add64 mul64 div64)

structure Input where
  examples : Nat
  loss : Scalar
  value : Rat
  positive : 0 < examples
  decoded : BinaryFloat.toRat loss = some value

def Input.toBatchLoss (input : Input) : MatchedLoss.BatchLoss :=
  ⟨input.examples, input.value⟩

def batches (inputs : List Input) : List MatchedLoss.BatchLoss :=
  inputs.map Input.toBatchLoss

def totalExamples : List Input → Nat
  | [] => 0
  | input :: rest => input.examples + totalExamples rest

theorem batches_sizes (inputs : List Input) :
    (batches inputs).map MatchedLoss.BatchLoss.examples = inputs.map Input.examples := by
  simp [batches, Input.toBatchLoss, List.map_map, Function.comp_def]

theorem batches_total (inputs : List Input) :
    MatchedLoss.totalExamples (batches inputs) = totalExamples inputs := by
  induction inputs with
  | nil => rfl
  | cons input rest ih => simpa [batches, MatchedLoss.totalExamples, totalExamples,
      Input.toBatchLoss] using congrArg (input.examples + ·) ih

theorem batches_valid (inputs : List Input) (nonempty : inputs ≠ []) :
    MatchedLoss.validBatches (batches inputs) := by
  refine ⟨?_, ?_⟩
  · simpa [batches] using nonempty
  · intro batch member
    obtain ⟨input, _member, rfl⟩ := List.mem_map.mp member
    exact input.positive

def exactMean (inputs : List Input) : Rat :=
  MatchedLoss.weightedTotal (batches inputs) / (totalExamples inputs : Rat)

theorem exactMean_eq_meanLoss (inputs : List Input) (nonempty : inputs ≠ []) :
    MatchedLoss.meanLoss (batches inputs) = some (exactMean inputs) := by
  apply (MatchedLoss.meanLoss_eq_some_iff _ _).mpr
  exact ⟨batches_valid inputs nonempty, by rw [batches_total]; rfl⟩

structure BatchWords where
  size : Scalar
  weighted : Scalar
  deriving DecidableEq, Repr

def replayBatch (input : Input) : BatchWords :=
  let size := nat64 input.examples
  ⟨size, mul64 input.loss size⟩

def BatchAccepted (input : Input) (words : BatchWords) : Prop :=
  words.size = nat64 input.examples ∧
  BinaryFloat.toRat words.size = some (input.examples : Rat) ∧
  words.weighted = mul64 input.loss words.size ∧
  (BinaryFloat.toRat words.weighted).isSome = true

instance (input : Input) (words : BatchWords) : Decidable (BatchAccepted input words) := by
  unfold BatchAccepted
  infer_instance

theorem BatchAccepted.replay {input : Input} {words : BatchWords}
    (accepted : BatchAccepted input words) : words = replayBatch input := by
  obtain ⟨size, _decoded, weighted, _finite⟩ := accepted
  cases words
  simp_all only [replayBatch, BatchWords.mk.injEq]

abbrev State := MetricArithmetic.State
def initial : State := MetricArithmetic.initial

def advance (state : State) (input : Input) : State :=
  let words := replayBatch input
  ⟨add64 state.sum words.weighted, add64 state.counter words.size⟩

structure StepWords where
  incoming : State
  batch : BatchWords
  outgoing : State
  deriving DecidableEq, Repr

def StepAccepted (seenExamples : Nat) (state : State) (input : Input)
    (words : StepWords) : Prop :=
  words.incoming = state ∧ BatchAccepted input words.batch ∧
  words.outgoing.sum = add64 words.incoming.sum words.batch.weighted ∧
  words.outgoing.counter = add64 words.incoming.counter words.batch.size ∧
  BinaryFloat.toRat words.incoming.counter = some (seenExamples : Rat) ∧
  BinaryFloat.toRat words.outgoing.counter = some ((seenExamples + input.examples : Nat) : Rat) ∧
  (BinaryFloat.toRat words.incoming.sum).isSome = true ∧
  (BinaryFloat.toRat words.outgoing.sum).isSome = true

instance (seenExamples : Nat) (state : State) (input : Input) (words : StepWords) :
    Decidable (StepAccepted seenExamples state input words) := by
  unfold StepAccepted
  infer_instance

theorem StepAccepted.advance {seenExamples : Nat} {state : State} {input : Input}
    {words : StepWords} (accepted : StepAccepted seenExamples state input words) :
    words.outgoing = advance state input := by
  obtain ⟨incoming, batch, sum, counter, _⟩ := accepted
  have replay := batch.replay
  cases words with
  | mk incomingWords batchWords outgoingWords =>
      cases outgoingWords
      simp_all only [LossArithmetic.advance, MetricArithmetic.State.mk.injEq]

/-- Every transition retains the full original row and joins both accumulator
words to the next transition. This relation has no skipped or truncated rows. -/
inductive Trace : Nat → State → List Input → List StepWords → State → Prop
  | nil (seenExamples : Nat) (state : State) : Trace seenExamples state [] [] state
  | cons {seenExamples : Nat} {state result : State} {input : Input}
      {inputs : List Input} {words : StepWords} {rest : List StepWords}
      (step : StepAccepted seenExamples state input words)
      (tail : Trace (seenExamples + input.examples) words.outgoing inputs rest result) :
      Trace seenExamples state (input :: inputs) (words :: rest) result

def checkSteps : Nat → State → List Input → List StepWords → Option State
  | _, state, [], [] => some state
  | seenExamples, state, input :: inputs, words :: rest =>
      if StepAccepted seenExamples state input words then
        checkSteps (seenExamples + input.examples) words.outgoing inputs rest
      else none
  | _, _, _, _ => none

theorem checkSteps_sound (seenExamples : Nat) (state : State) (inputs : List Input)
    (words : List StepWords) (result : State)
    (accepted : checkSteps seenExamples state inputs words = some result) :
    Trace seenExamples state inputs words result := by
  induction inputs generalizing seenExamples state words with
  | nil =>
      cases words with
      | nil =>
          have same : state = result := Option.some.inj accepted
          subst result
          exact .nil _ _
      | cons w rest => simp [checkSteps] at accepted
  | cons input inputs ih =>
      cases words with
      | nil => simp [checkSteps] at accepted
      | cons w rest =>
          simp only [checkSteps] at accepted
          split_ifs at accepted with step
          exact .cons step (ih _ _ _ accepted)

theorem Trace.replay {seenExamples : Nat} {state result : State} {inputs : List Input}
    {words : List StepWords} (trace : Trace seenExamples state inputs words result) :
    result = inputs.foldl advance state := by
  induction trace with
  | nil => rfl
  | cons step _tail ih => simpa only [List.foldl_cons, step.advance] using ih

theorem Trace.length {seenExamples : Nat} {state result : State} {inputs : List Input}
    {words : List StepWords} (trace : Trace seenExamples state inputs words result) :
    words.length = inputs.length := by
  induction trace with
  | nil => rfl
  | cons _step _tail ih => exact congrArg Nat.succ ih

theorem Trace.counter {seenExamples : Nat} {state result : State} {inputs : List Input}
    {words : List StepWords} (trace : Trace seenExamples state inputs words result)
    (incoming : BinaryFloat.toRat state.counter = some (seenExamples : Rat)) :
    BinaryFloat.toRat result.counter = some ((seenExamples + totalExamples inputs : Nat) : Rat) := by
  induction trace with
  | nil => simpa [totalExamples] using incoming
  | cons step _tail ih =>
      simpa only [totalExamples, Nat.add_assoc] using ih step.2.2.2.2.2.1

def replayFinal (inputs : List Input) : Scalar :=
  let state := inputs.foldl advance initial
  div64 state.sum state.counter

abbrev Result := MetricArithmetic.Result

def checkLoss (inputs : List Input) (words : List StepWords) (final : Scalar) :
    Option Result :=
  if inputs.isEmpty then none else
    match checkSteps 0 initial inputs words with
    | none => none
    | some state =>
        if final = div64 state.sum state.counter then
          match BinaryFloat.toRat final with
          | none => none
          | some value => some ⟨final, value, exactMean inputs, value - exactMean inputs⟩
        else none

theorem checkLoss_sound (inputs : List Input) (words : List StepWords)
    (final : Scalar) (result : Result) (accepted : checkLoss inputs words final = some result) :
    inputs ≠ [] ∧ words.length = inputs.length ∧ final = replayFinal inputs ∧
    result.originalWord = final ∧ BinaryFloat.toRat final = some result.value ∧
    MatchedLoss.meanLoss (batches inputs) = some result.exact ∧
    result.discrepancy = result.value - result.exact ∧
    ∃ state, Trace 0 initial inputs words state ∧
      final = div64 state.sum state.counter ∧
      BinaryFloat.toRat state.counter = some (totalExamples inputs : Rat) := by
  unfold checkLoss at accepted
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
          have nonempty : inputs ≠ [] := by
            intro hnil
            simp [hnil] at empty
          have trace := checkSteps_sound _ _ _ _ _ hs
          refine ⟨nonempty, trace.length, ?_, rfl, rfl,
            exactMean_eq_meanLoss inputs nonempty, rfl, state, trace, finalMatch, ?_⟩
          · simpa only [replayFinal, ← trace.replay] using finalMatch
          · simpa only [Nat.zero_add] using trace.counter (by decide +kernel)

end AdamW.LossArithmetic
