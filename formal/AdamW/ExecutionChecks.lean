import AdamW.ExecutionResults

/-!
# Synthetic end-to-end example and discriminating checks

Everything in this module is synthetic. The arithmetic is a fixed-point
arithmetic on integers (an integer `z` denotes `z / 2 ^ bits`), not IEEE
binary floating point; the library members are a truncated cosine series and
a fixed-point square root; the training set has two examples, the test set is
the existing four-example `ExperimentComparisons.Examples.evaluation`, and
the network semantics `toyNetwork` is a toy: a quadratic loss towards a
label-dependent target, a running statistic of the targets as non-parameter
state (updated in training mode, read in evaluation mode, like the running
mean of a batch-normalization layer), and an error count that depends on the
parameter and the running statistic. None of these objects is an AdamW
measurement, a paper value or a historical observation; the numerical
outcomes say nothing about Adam or AdamW. The program is the released
program: its pinned source identity and its optimizer syntax for the `ADAM`
and `ADAMW` branches.

The example runs the released program on the synthetic input in the
synthetic environment with `toyNetwork` for a two-by-one grid of learning
rates under the options of both branches, writes the observations as
prediction records, derives the production premise for them by computation,
transfers it to the record premise with the execution-derived measurement
function, and computes the best-value comparison of the two imported
experiments (`end_to_end`).

Scope of the checks. The `changed_*`, `state_*`, `coupled_*` and `other_*`
checks are statements under the fixed synthetic network semantics
`toyNetwork` or the stated variant, whose choice type has one element, with
the declared synthetic loader. There the execution relation is the exact
output function (`Context.producedBy_iff_outputOf`), so each rejection holds
for every choice trace. They change one identity at a time: program
semantics, input, environment, options (learning rate, branch, and the weight
decay of the decoupled branch in `changed_options` and of the coupled branch
in `coupled_decay_changes_predictions`), output, a network-semantics
component, and the evaluation set, budgets and declared conditions of
supplied records. They say nothing about the network semantics designated for
the released model, which is a parameter of the interface. Every network
semantics reads only the network values of the options and the network view
of the input, so no semantics distinguishes the optimizer branch of a grid
cell (`branch_invisible`) or reads the test labels
(`NetworkSemantics.labels_eq`); a semantics that reads the branch or a test
label does not type-check. Under `unconstrainedNetwork`, whose choices carry
the outputs, every observation of the two-epoch, one-batch shape is produced,
whatever its losses and predictions, for every program that interprets the
options, every input with two training examples, every environment and every
interpreted option value of that shape (`unconstrained_produces_any_general`):
there no change of output, options, input, environment or program is
rejected. With explicit choices that matter (`shakeNetwork`) the same
options admit permitted results with different observations
(`rerun_two_results`).
-/

namespace AdamW.Execution.Synthetic

open ExperimentComparisons ExperimentDesign MatchedLoss RecordPremise
open ExperimentComparisons.Examples (evaluation predictions)

/-! ## Synthetic environment -/

/-- Scale of the synthetic fixed-point arithmetic with `bits` fractional bits. -/
def scale (bits : ℕ) : ℤ := 2 ^ bits

/-- Floor of the square root by binary search on `[lo, hi)`, with `fuel`
halvings. -/
def sqrtSearch (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if hi ≤ lo + 1 then lo
      else if (lo + hi) / 2 * ((lo + hi) / 2) ≤ n then sqrtSearch n fuel ((lo + hi) / 2) hi
      else sqrtSearch n fuel lo ((lo + hi) / 2)

/-- Synthetic integer square root: the floor of the square root for arguments
below `2 ^ 64`, zero for nonpositive arguments. -/
def isqrt (z : ℤ) : ℤ := if z ≤ 0 then 0 else (sqrtSearch z.toNat 64 0 (z.toNat + 1) : ℤ)

/-- Synthetic fixed-point operations: rounding by Euclidean division after
every multiplication and division; compound operations round their inner
product or quotient first, as written. -/
def fixedOps (bits : ℕ) : Source.NumericOps ℤ where
  constant q := q.num * scale bits / q.den
  add a b := a + b
  sub a b := a - b
  mul a b := a * b / scale bits
  div a b := a * scale bits / b
  sqrt a := isqrt (a * scale bits)
  pow a k := (fun x => x * a / scale bits)^[k] (scale bits)
  scaledAdd x c y := x + c * y / scale bits
  productAdd x c y z := x + c * (y * z / scale bits) / scale bits
  quotientAdd x c y z := x + c * (y * scale bits / z) / scale bits

/-- Synthetic cosine: the series `1 - x^2/2 + x^4/24` in fixed point. -/
def fixedCos (bits : ℕ) (x : ℤ) : ℤ :=
  let x2 := x * x / scale bits
  scale bits - x2 / 2 + x2 * x2 / scale bits / 24

def fixedLibrary (bits : ℕ) : ScalarLibrary ℤ where
  pi := 355 * scale bits / 113
  cos := fixedCos bits
  pow x y := if y = scale bits / 2 then isqrt (x * scale bits) else x
  le x y := decide (x ≤ y)
  eq x y := decide (x = y)

/-- The synthetic environment with `bits` fractional bits. -/
def fixedEnvironment (bits : ℕ) : Environment ℤ where
  identity := ⟨"synthetic fixed-point arithmetic, fractional bits " ++ toString bits, [], "none"⟩
  ops := fixedOps bits
  library := fixedLibrary bits

/-! ## Synthetic input and network semantics -/

def trainingLabels : Fin 2 → Fin 6 := fun i => if i = 0 then 0 else 1

def training (labels : Fin 2 → Fin 6) : TrainingSet 2 6 where
  exampleId i := if i = 0 then "t0" else "t1"
  uniqueIds := by decide +kernel
  label := labels

/-- The synthetic input: two training examples, the existing four-example test
set, and identity strings. -/
def input (labels : Fin 2 → Fin 6) : Input 2 4 6 :=
  ⟨training labels, evaluation, "synthetic image bytes", ⟨"none", 0, false, 1⟩⟩

/-- Synthetic number of test errors at an evaluation value `x`: one within
`1/20` of `11/20`, two within `1/10`, three within `1/5`, otherwise four. -/
def errorsFrom (E : Environment ℤ) (x : ℤ) : ℕ :=
  let d := if x ≤ E.ops.constant (11 / 20) then E.ops.sub (E.ops.constant (11 / 20)) x
    else E.ops.sub x (E.ops.constant (11 / 20))
  if d < E.ops.constant (1 / 20) then 1 else if d < E.ops.constant (1 / 10) then 2
  else if d < E.ops.constant (1 / 5) then 3 else 4

/-- Synthetic target of a training example: one plus its label. -/
def target (E : Environment ℤ) (D : NetworkInput 2 4 6) (i : Fin 2) : ℤ :=
  E.ops.constant (1 + ((D.training.label i : ℕ) : ℚ))

/-- One synthetic training pass towards the target `t`: the quadratic loss and
its gradient at the parameter, and the running statistic `(s + t) / 2`. -/
def trainStep (E : Environment ℤ) (θ : Fin 1 → ℤ) (s t : ℤ) : ℚ × (Fin 1 → ℤ) × ℤ :=
  let g := E.ops.sub (θ 0) t
  ((g : ℚ) ^ 2 / (2 * (E.ops.constant 1 : ℚ) ^ 2), fun _ => g,
    E.ops.mul (E.ops.constant (1 / 2)) (E.ops.add s t))

/-- Synthetic evaluation: the error count at the parameter shifted by a quarter
of the running statistic. -/
def evaluateAt (E : Environment ℤ) (θ : Fin 1 → ℤ) (s : ℤ) : RankedPredictions 4 6 :=
  predictions (errorsFrom E (E.ops.sub (θ 0) (E.ops.mul (E.ops.constant (1 / 4)) s))) 0

/-- The synthetic network semantics: initial parameter `1/2` and running
statistic `0`; training on the target of the batch's first example;
evaluation from the parameter and the running statistic. Its choice type has
one element. -/
def toyNetwork : NetworkSemantics ℤ ℤ Unit 1 2 4 6 where
  identity := "synthetic toy network with a running statistic"
  initialization _ E _ _ := (fun _ => E.ops.constant (1 / 2), 0)
  train _ E D θ s b _ := trainStep E θ s (target E D (b.headD 0))
  evaluate _ E _ θ s _ := evaluateAt E θ s

/-- A changed network-semantics component: the running statistic is never
updated in training mode. -/
def frozenNetwork : NetworkSemantics ℤ ℤ Unit 1 2 4 6 where
  identity := "synthetic toy network without running-statistic update"
  initialization _ E _ _ := (fun _ => E.ops.constant (1 / 2), 0)
  train _ E D θ s b _ :=
    ((trainStep E θ s (target E D (b.headD 0))).1, (trainStep E θ s (target E D (b.headD 0))).2.1, s)
  evaluate _ E _ θ s _ := evaluateAt E θ s

/-- A synthetic network semantics with an explicit choice per call: with the
choice `true` the target is that of the batch's last example, as a random
augmentation of the batch might change it. -/
def shakeNetwork : NetworkSemantics ℤ ℤ Bool 1 2 4 6 where
  identity := "synthetic network with a choice per call"
  initialization _ E _ _ := (fun _ => E.ops.constant (1 / 2), 0)
  train _ E D θ s b r := trainStep E θ s (target E D (if r then b.getLastD 0 else b.headD 0))
  evaluate _ E _ θ s _ := evaluateAt E θ s

/-- The batch list of the declared synthetic loader: the consecutive chunks of
the training examples in index order. -/
def syntheticBatches (o : Options) : List (List (Fin 2)) := chunks o.batchSize (List.finRange 2)

/-- The declared synthetic loader admits exactly `syntheticBatches`. -/
def syntheticLoader (o : Options) (_epoch : ℕ) (bs : List (List (Fin 2))) : Prop :=
  bs = syntheticBatches o

theorem syntheticLoader_iff (o : Options) (e : ℕ) (bs : List (List (Fin 2))) :
    syntheticLoader o e bs ↔ bs = syntheticBatches o := Iff.rfl

def context {σ ρ : Type} (bits : ℕ) (P : Program) (D : Input 2 4 6)
    (net : NetworkSemantics ℤ σ ρ 1 2 4 6) : Context ℤ σ ρ 1 2 4 6 :=
  ⟨P, D, fixedEnvironment bits, net, syntheticLoader⟩

/-- In a synthetic context with a single-element choice type, the production
premise is the exact output relation. -/
theorem produced_iff {σ ρ : Type} [Unique ρ] (bits : ℕ) (P : Program) (D : Input 2 4 6)
    (net : NetworkSemantics ℤ σ ρ 1 2 4 6) (o : Options) (obs : Observation 4 6) :
    (context bits P D net).ProducedBy o obs ↔
      (context bits P D net).outputOf syntheticBatches o = some obs :=
  Context.producedBy_iff_outputOf syntheticLoader_iff obs

/-! ## Synthetic options, grid and design -/

/-- Synthetic base options of the `ADAMW` branch: two epochs, batch size two,
constant schedule of the cosine trainer branch (`LRdec` false), the
shake-shake network of depth 26 and widening factor 4. -/
def adamwBase : Options where
  algorithm := .adamw
  learningRate := 1 / 10
  weightDecay := 1 / 10
  momentum := 0
  annealing := false
  initialPeriod := 1
  periodMultiplier := 2
  startEpoch := 1
  finalEpoch := 2
  batchSize := 2
  seed := 0
  lrShape := .cosine
  nCycles := 1
  dataset := .cifar10
  netType := "shakeshake"
  depth := 26
  widenFactor := 4
  shortcutType := "A"
  forwardShake := true
  backwardShake := true
  shakeImage := true
  tenCrop := false
  nThreads := 3
  nClasses := 0
  cudnn := .deterministic
  precision := .single
  nGPU := 1
  backend := .cudnn
  testOnly := false
  resume := "none"
  retrain := "none"
  optnet := false
  shareGradInput := false
  resetClassifier := false
  runIndex := 1

def adamBase : Options := { adamwBase with algorithm := .adam }

/-- Synthetic grid: learning rates `1/10` and `1/5`, weight decay `1/10`. -/
def grid : ParameterGrid 2 1 where
  learningRate a := (a.val + 1 : ℚ) / 10
  decay _ := 1 / 10
  learningRate_unique := by
    intro a b h
    apply Fin.ext
    have heq : (a.val : ℚ) = b.val := by dsimp at h; linarith
    exact_mod_cast heq
  decay_unique := fun a b _ => Subsingleton.elim a b

def plan : CheckpointPlan .epochs 2 where
  budget i := if i = 0 then 1 else 2
  budget_nonneg := by decide +kernel
  budget_monotone := by decide +kernel
  eligible := Finset.univ

/-- Synthetic declared conditions, matching the synthetic options and input:
depth 26, two branches, first stage width 64, two training examples, batch
size two, one evaluation crop, all shake options, constant schedule. -/
def conditions : DeclaredConditions := ⟨26, 2, 64, 2, 2, 1, true, true, true, .fixed⟩

/-- Synthetic design: checkpoints after epochs one and two, final eligible
endpoint, horizon two epochs. -/
def design : Design .epochs 2 :=
  ⟨plan, 2, by norm_num, by decide +kernel, .finalEligible, conditions⟩

abbrev ctx : Context ℤ ℤ Unit 1 2 4 6 := context 16 releasedProgram (input trainingLabels) toyNetwork

theorem adamw_syntax (cell : Fin 2 × Fin 1) :
    ctx.program.optimizer (gridOptions adamwBase grid cell) = some Source.adamWProgram := rfl

theorem conditions_match : adamwBase.MatchesConditions 2 conditions := by decide +kernel

/-! ## Observations of the executions -/

/-- The observation of the exact output of a synthetic context with a
single-element choice type, or the empty observation. -/
def outputIn {σ ρ : Type} [Inhabited ρ] (c : Context ℤ σ ρ 1 2 4 6) (o : Options) : Observation 4 6 :=
  (c.outputOf syntheticBatches o).getD ⟨[]⟩

/-- The observations that the executions under the `ADAMW` options produce. -/
def adamwObs (cell : Fin 2 × Fin 1) : Observation 4 6 := outputIn ctx (gridOptions adamwBase grid cell)

/-- The observations that the executions under the `ADAM` options produce. -/
def adamObs (cell : Fin 2 × Fin 1) : Observation 4 6 := outputIn ctx (gridOptions adamBase grid cell)

/-- Epoch, batch records and number of top-1 errors at every checkpoint. -/
def summary (obs : Observation 4 6) : List (ℕ × List BatchLoss × ℕ) :=
  obs.checkpoints.map fun c => (c.1, c.2.batches, top1ErrorCount evaluation c.2.predictions)

theorem adamw_runs :
    ∀ cell : Fin 2 × Fin 1,
      ctx.outputOf syntheticBatches (gridOptions adamwBase grid cell) = some (adamwObs cell) := by
  decide +kernel

theorem adam_runs :
    ∀ cell : Fin 2 × Fin 1,
      ctx.outputOf syntheticBatches (gridOptions adamBase grid cell) = some (adamObs cell) := by
  decide +kernel

theorem adamw_produced (cell : Fin 2 × Fin 1) :
    ctx.ProducedBy (gridOptions adamwBase grid cell) (adamwObs cell) :=
  (produced_iff _ _ _ _ _ _).mpr (adamw_runs cell)

theorem adam_produced (cell : Fin 2 × Fin 1) :
    ctx.ProducedBy (gridOptions adamBase grid cell) (adamObs cell) :=
  (produced_iff _ _ _ _ _ _).mpr (adam_runs cell)

theorem adamw_length (cell : Fin 2 × Fin 1) : (adamwObs cell).checkpoints.length = 2 := by
  revert cell
  decide +kernel

theorem adam_length (cell : Fin 2 × Fin 1) : (adamObs cell).checkpoints.length = 2 := by
  revert cell
  decide +kernel

/-- The observation of the `ADAMW` execution of cell `(0, 0)`, written out:
batch size two with loss `1/8` and three top-1 errors after epoch one; loss
`3381921/33554432` and three top-1 errors after epoch two. -/
theorem adamw_values :
    summary (adamwObs (0, 0)) = [(1, [⟨2, 1 / 8⟩], 3), (2, [⟨2, 3381921 / 33554432⟩], 3)] := by
  decide +kernel

/-- The other observations, written out. -/
theorem observation_values :
    summary (adamwObs (1, 0)) = [(1, [⟨2, 1 / 8⟩], 1), (2, [⟨2, 2024929 / 33554432⟩], 2)] ∧
      summary (adamObs (0, 0)) = [(1, [⟨2, 1 / 8⟩], 2), (2, [⟨2, 42758521 / 536870912⟩], 1)] ∧
      summary (adamObs (1, 0)) = [(1, [⟨2, 1 / 8⟩], 1), (2, [⟨2, 23785129 / 536870912⟩], 3)] := by
  decide +kernel

/-- A changed weight decay changes the observation (under `toyNetwork`): with
weight decay `1/2` instead of `1/10` the `ADAMW` execution of cell `(0, 0)`
records the loss `1808885961/8589934592` after epoch two and four top-1 errors
after both epochs. -/
theorem decay_changes_observation :
    summary (outputIn ctx { gridOptions adamwBase grid (0, 0) with weightDecay := 1 / 2 }) =
      [(1, [⟨2, 1 / 8⟩], 4), (2, [⟨2, 1808885961 / 8589934592⟩], 4)] := by
  decide +kernel

/-- The non-parameter state matters (changed network component): without the
running-statistic update the `ADAMW` execution of cell `(0, 0)` records the
same losses and one top-1 error after both epochs instead of three. -/
theorem state_changes_observation :
    summary (outputIn (context 16 releasedProgram (input trainingLabels) frozenNetwork)
        (gridOptions adamwBase grid (0, 0))) =
      [(1, [⟨2, 1 / 8⟩], 1), (2, [⟨2, 3381921 / 33554432⟩], 1)] := by
  decide +kernel


/-! ## End to end -/

/-- Records written from the `ADAMW` observations. -/
def adamwRecords : PredictionRecords evaluation design grid :=
  predictionRecordsOf .adamw .normalizedDecay adamwObs

def adamRecords : PredictionRecords evaluation design grid :=
  predictionRecordsOf .adam .l2 adamObs

theorem adamw_records_produced : PredictionRecords.Produced adamwRecords ctx adamwBase :=
  ⟨by decide +kernel, rfl, rfl, by decide +kernel, by decide +kernel, conditions_match,
    adamwObs, adamw_produced, adamw_length, rfl⟩

theorem adam_records_produced : PredictionRecords.Produced adamRecords ctx adamBase :=
  ⟨by decide +kernel, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    adamObs, adam_produced, adam_length, rfl⟩

theorem adamw_records_complete : complete adamwRecords.entries = true := by decide +kernel

theorem adam_records_complete : complete adamRecords.entries = true := by decide +kernel

theorem adam_records_measures :
    adamRecords.Measures ⟨.adam, .l2⟩ (executionMeasure adamObs adam_length) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [show adamRecords.entries = predictionEntries adamObs from rfl,
    predictionEntries_eq adamObs adam_length]
  exact measuredEntries_supplies _

theorem adamw_records_measures :
    adamwRecords.Measures ⟨.adamw, .normalizedDecay⟩ (executionMeasure adamwObs adamw_length) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [show adamwRecords.entries = predictionEntries adamwObs from rfl,
    predictionEntries_eq adamwObs adamw_length]
  exact measuredEntries_supplies _

/-- End to end through the exact interface (synthetic): the records written
from the observations of the executions satisfy the production premise
(`adam_records_produced`, `adamw_records_produced`), hence the record premise
with the execution-derived measurement functions; the experiments imported
from the records are the experiments of those measurements; and their
best-value comparison (baseline `ADAM`, candidate `ADAMW`) has minimum rates
`1/4` and `1/2`, difference `1/4` and relative value `-1`, with the minimizing
cell `(0, 0)` for the baseline and `(1, 0)` for the candidate. -/
theorem end_to_end :
    adamRecords.Measures ⟨.adam, .l2⟩ (executionMeasure adamObs adam_length) ∧
      adamRecords.experiment adam_records_complete = experimentOf .adam .l2 adamObs adam_length ∧
      adamwRecords.Measures ⟨.adamw, .normalizedDecay⟩ (executionMeasure adamwObs adamw_length) ∧
      adamwRecords.experiment adamw_records_complete =
        experimentOf .adamw .normalizedDecay adamwObs adamw_length ∧
      (bestComparison .top1 (adamRecords.experiment adam_records_complete)
          (adamwRecords.experiment adamw_records_complete)).map
        (fun r => (r.baseline.minimumRate, r.candidate.minimumRate, r.difference)) =
        some (1 / 4, 1 / 2, 1 / 4) ∧
      (bestComparison .top1 (adamRecords.experiment adam_records_complete)
          (adamwRecords.experiment adamw_records_complete)).map (·.relative) = some (some (-1)) ∧
      (bestComparison .top1 (adamRecords.experiment adam_records_complete)
          (adamwRecords.experiment adamw_records_complete)).map
        (fun r => (r.baseline.witnesses, r.candidate.witnesses)) = some ({(0, 0)}, {(1, 0)}) := by
  refine ⟨adam_records_measures,
    PredictionRecords.experiment_eq adam_records_measures adam_records_complete,
    adamw_records_measures,
    PredictionRecords.experiment_eq adamw_records_measures adamw_records_complete, ?_, ?_, ?_⟩ <;>
  · rw [PredictionRecords.experiment_eq adam_records_measures adam_records_complete,
      PredictionRecords.experiment_eq adamw_records_measures adamw_records_complete]
    decide +kernel


/-! ## Changed identities -/

/-- A program with the same pinned source whose `ADAMW` branch is interpreted by
the coupled syntax. Its interpretation identity is that of the released
program, so the program keys coincide. -/
def coupledProgram : Program :=
  { releasedProgram with
    optimizer := fun o => if o.algorithm = .adamw then some (adamL2Program true) else
      releasedOptimizer o }

theorem coupledProgram_same_key : coupledProgram.key = releasedProgram.key := rfl

/-- Changed program semantics (under `toyNetwork`): under the `ADAMW` options of
cell `(0, 0)` the coupled interpretation produces a different observation, so
the released program's observation is not produced by it, for every choice
trace, although the program keys coincide. -/
theorem changed_program :
    ¬ (context 16 coupledProgram (input trainingLabels) toyNetwork).ProducedBy
      (gridOptions adamwBase grid (0, 0)) (adamwObs (0, 0)) := by
  rw [produced_iff]
  decide +kernel

/-- A changed source identity or interpretation identity changes the run key. -/
theorem changed_program_key :
    (context 16 { releasedProgram with source := { releasedSource with revision := "0" } }
        (input trainingLabels) toyNetwork).key adamwBase ≠ ctx.key adamwBase ∧
      (context 16 { releasedProgram with interpretation := "other" }
        (input trainingLabels) toyNetwork).key adamwBase ≠ ctx.key adamwBase := by
  decide +kernel

/-- Changed input (under `toyNetwork`): the first training label `1` instead of
`0` changes the target; the observation of cell `(0, 0)` is not produced, for
every choice trace, and the run key differs. -/
theorem changed_input :
    ¬ (context 16 releasedProgram (input fun _ => 1) toyNetwork).ProducedBy
        (gridOptions adamwBase grid (0, 0)) (adamwObs (0, 0)) ∧
      (context 16 releasedProgram (input fun _ => 1) toyNetwork).key adamwBase ≠ ctx.key adamwBase := by
  refine ⟨?_, by decide +kernel⟩
  rw [produced_iff]
  decide +kernel

/-- Changed environment (under `toyNetwork`): twelve fractional bits instead of
sixteen; the observation is not produced, for every choice trace, and the key
differs. -/
theorem changed_environment :
    ¬ (context 12 releasedProgram (input trainingLabels) toyNetwork).ProducedBy
        (gridOptions adamwBase grid (0, 0)) (adamwObs (0, 0)) ∧
      (context 12 releasedProgram (input trainingLabels) toyNetwork).key adamwBase ≠
        ctx.key adamwBase := by
  refine ⟨?_, by decide +kernel⟩
  rw [produced_iff]
  decide +kernel

/-- Changed options (under `toyNetwork`): the observation of cell `(0, 0)` is
produced neither under the learning rate of cell `(1, 0)`, nor under the
`ADAM` branch, nor under the weight decay `1/2` instead of `1/10`, for every
choice trace. -/
theorem changed_options :
    ¬ ctx.ProducedBy (gridOptions adamwBase grid (1, 0)) (adamwObs (0, 0)) ∧
      ¬ ctx.ProducedBy (gridOptions adamBase grid (0, 0)) (adamwObs (0, 0)) ∧
      ¬ ctx.ProducedBy { gridOptions adamwBase grid (0, 0) with weightDecay := 1 / 2 }
        (adamwObs (0, 0)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [produced_iff]
    decide +kernel

/-- A changed network-semantics component (the running statistic is never
updated): the observation of cell `(0, 0)` is not produced, for every choice
trace, and the network identity in the run key differs. -/
theorem changed_network :
    ¬ (context 16 releasedProgram (input trainingLabels) frozenNetwork).ProducedBy
        (gridOptions adamwBase grid (0, 0)) (adamwObs (0, 0)) ∧
      (context 16 releasedProgram (input trainingLabels) frozenNetwork).key adamwBase ≠
        ctx.key adamwBase := by
  refine ⟨?_, by decide +kernel⟩
  rw [produced_iff]
  decide +kernel

/-- Options outside the interpreted domain have no execution: the `multistep`
trainer branch is not read as the cosine branch. -/
theorem multistep_not_produced (obs : Observation 4 6) :
    ¬ ctx.ProducedBy { adamwBase with lrShape := .multistep } obs := by
  rintro ⟨τ, R, ⟨-, hrun⟩, -⟩
  obtain ⟨hi, -⟩ := Context.run_eq_some hrun
  exact absurd hi.1 (by decide)

/-- A changed configuration value that the interpreted parts do not read still
changes the run key: depth 32 instead of 26. -/
theorem changed_depth_key :
    ctx.key { adamwBase with depth := 32 } ≠ ctx.key adamwBase := by
  decide +kernel

/-! ## Changed outputs and records -/

/-- The observation with the predictions of the epoch-two checkpoint replaced
by a table with another number of top-1 errors. -/
def changePrediction (obs : Observation 4 6) : Observation 4 6 :=
  ⟨obs.checkpoints.map fun c => if c.1 = 2 then
    (c.1, ⟨c.2.batches, predictions (if top1ErrorCount evaluation c.2.predictions = 4 then 3 else 4) 0⟩)
    else c⟩

/-- The observation with every batch loss of the epoch-one checkpoint increased
by one. -/
def changeLoss (obs : Observation 4 6) : Observation 4 6 :=
  ⟨obs.checkpoints.map fun c => if c.1 = 1 then
    (c.1, ⟨c.2.batches.map fun b => ⟨b.examples, b.value + 1⟩, c.2.predictions⟩) else c⟩

/-- Changed output (under `toyNetwork`): the observation of cell `(0, 0)` with
one prediction table changed, or with one batch loss changed, is not
produced, for every choice trace. -/
theorem changed_output :
    ¬ ctx.ProducedBy (gridOptions adamwBase grid (0, 0)) (changePrediction (adamwObs (0, 0))) ∧
      ¬ ctx.ProducedBy (gridOptions adamwBase grid (0, 0)) (changeLoss (adamwObs (0, 0))) := by
  constructor <;>
  · rw [produced_iff]
    decide +kernel

/-- Records with one entry that differs from the executions' predictions do not
satisfy the production premise. -/
theorem changed_records :
    ¬ PredictionRecords.Produced ({ adamwRecords with
          entries := fun i => if i = (0, 0, 1) then
            ⟨.complete, some (predictions
              (if (adamwObs (0, 0)).checkpoints.map (fun c => top1ErrorCount evaluation c.2.predictions) =
                [4, 4] then 3 else 4) 0)⟩
            else adamwRecords.entries i } : PredictionRecords evaluation design grid)
        ctx adamwBase := by
  rintro ⟨-, -, -, -, -, -, obs, hprod, -, hentries⟩
  have hobs : ∀ cell, obs cell = adamwObs cell := by
    intro cell
    have h := (produced_iff _ _ _ _ _ _).mp (hprod cell)
    rw [adamw_runs cell] at h
    exact (Option.some.inj h).symm
  have hfun : obs = adamwObs := funext hobs
  subst hfun
  have h := congrArg (fun e : ResultEntry (RankedPredictions 4 6) =>
    e.payload.map RankedPredictions.rank) (congrFun hentries (0, 0, 1))
  revert h
  decide +kernel

/-- Four test examples with other identifiers and the label `1`. -/
def otherEvaluation : EvaluationSet 4 6 where
  nonempty := by decide
  exampleId i := if i = 0 then "w" else if i = 1 then "x" else if i = 2 then "y" else "z"
  uniqueIds := by decide
  target _ := 1

/-- Records scored on an evaluation set other than the input's test set do not
satisfy the production premise, although the same observations are produced. -/
theorem other_evaluation_rejected :
    ¬ PredictionRecords.Produced (predictionRecordsOf .adamw .normalizedDecay adamwObs :
        PredictionRecords otherEvaluation design grid) ctx adamwBase := by
  rintro ⟨-, h, -, -, -, -, -⟩
  have h0 := congrArg (fun s : EvaluationSet 4 6 => s.exampleId 0) h
  revert h0
  decide +kernel

/-- A plan declaring checkpoints at 50 and 100 epochs. -/
def longPlan : CheckpointPlan .epochs 2 where
  budget i := if i = 0 then 50 else 100
  budget_nonneg := by decide +kernel
  budget_monotone := by decide +kernel
  eligible := Finset.univ

def longDesign : Design .epochs 2 :=
  ⟨longPlan, 100, by norm_num, by decide +kernel, .finalEligible, conditions⟩

/-- Records of the two-epoch executions do not satisfy the production premise
over a design declaring 50 and 100 epochs. -/
theorem other_budgets_rejected :
    ¬ PredictionRecords.Produced (predictionRecordsOf .adamw .normalizedDecay adamwObs :
        PredictionRecords evaluation longDesign grid) ctx adamwBase := by
  rintro ⟨-, -, -, hb, -, -, -⟩
  have h0 := hb 0
  revert h0
  decide +kernel

/-- A design whose declared conditions name four training examples. -/
def fourExampleDesign : Design .epochs 2 :=
  ⟨plan, 2, by norm_num, by decide +kernel, .finalEligible, ExperimentDesign.Examples.conditions⟩

/-- Records of the executions on the two-example input do not satisfy the
production premise over a design that declares four training examples. -/
theorem other_conditions_rejected :
    ¬ PredictionRecords.Produced (predictionRecordsOf .adamw .normalizedDecay adamwObs :
        PredictionRecords evaluation fourExampleDesign grid) ctx adamwBase := by
  rintro ⟨-, -, -, -, -, hc, -⟩
  revert hc
  decide +kernel

/-! ## Keys, labels and seeds -/

def keyed (label : String) (o : Options) (obs : Observation 4 6) : KeyedObservation 4 6 :=
  ⟨label, ctx.key o, obs⟩

/-- Same label, different options: lookup by the key of cell `(1, 0)` returns
only the run with that key, and with that run absent it returns nothing,
although a run with the same label is supplied. -/
theorem same_label_different_runs :
    lookup [keyed "run-1" (gridOptions adamwBase grid (0, 0)) (adamwObs (0, 0)),
        keyed "run-1" (gridOptions adamwBase grid (1, 0)) (adamwObs (1, 0))]
        (ctx.key (gridOptions adamwBase grid (1, 0))) = some (adamwObs (1, 0)) ∧
      lookup [keyed "run-1" (gridOptions adamwBase grid (0, 0)) (adamwObs (0, 0))]
        (ctx.key (gridOptions adamwBase grid (1, 0))) = none := by
  decide +kernel

/-- Two supplied runs under the same key are rejected. -/
theorem same_key_duplicate :
    lookup [keyed "a" adamwBase (adamwObs (0, 0)), keyed "b" adamwBase (adamwObs (1, 0))]
      (ctx.key adamwBase) = none := by
  decide +kernel

/-- Seed assembly over the declared seeds `0` and `1`: the runs supplied under
the designated key with those seeds are collected in order; a run with
another learning rate is ignored even when its seed is declared; a missing
declared seed rejects the assembly. The mean of two values is a descriptive
value. -/
theorem seed_assembly :
    (assembleSeeds (ctx.key adamwBase)
        [keyed "s1" { adamwBase with seed := 1 } (adamwObs (0, 0)),
          keyed "other" { adamwBase with seed := 1, learningRate := 1 / 5 } (adamwObs (1, 0)),
          keyed "s0" adamwBase (adamwObs (0, 0))] [0, 1]).map (List.map Prod.fst) =
        some [0, 1] ∧
      assembleSeeds (ctx.key adamwBase)
        [keyed "other" { adamwBase with seed := 1, learningRate := 1 / 5 } (adamwObs (1, 0)),
          keyed "s0" adamwBase (adamwObs (0, 0))] [0, 1] = none ∧
      seedMean [3 / 4, 1 / 2] = some (5 / 8) := by
  decide +kernel

/-! ## Explicit choices and the unconstrained semantics -/

/-- The synthetic context with `shakeNetwork`. -/
abbrev shakeContext : Context ℤ ℤ Bool 1 2 4 6 :=
  context 16 releasedProgram (input trainingLabels) shakeNetwork

/-- A trace of cell `(0, 0)` with the given choice for the first call. -/
def shakeTrace (r : Bool) : ChoiceTrace Bool 2 :=
  ⟨false, [⟨[[0, 1]], [r], false⟩, ⟨[[0, 1]], [false], false⟩]⟩

theorem shake_loader (o : Options) (e : ℕ) (bs : List (List (Fin 2))) :
    shakeContext.loader o e bs ↔ decide (bs = syntheticBatches o) = true := by
  simp [shakeContext, context, syntheticLoader]

/-- Two permitted traces with identical options, hence the same seed, that
differ in one explicit choice yield different observations: the realized
choices, not the options, determine the result. A rerun is a new observation
of the same network semantics. -/
theorem rerun_two_results :
    ∃ R R', shakeContext.Executes (gridOptions adamwBase grid (0, 0)) (shakeTrace false) R ∧
      shakeContext.Executes (gridOptions adamwBase grid (0, 0)) (shakeTrace true) R' ∧
      R.observe ≠ R'.observe := by
  have p0 := (Context.checkPermitted_iff (fun o _ bs => decide (bs = syntheticBatches o))
    shake_loader).mp (by decide +kernel :
      shakeContext.checkPermitted (fun o _ bs => decide (bs = syntheticBatches o))
        (gridOptions adamwBase grid (0, 0)) (shakeTrace false) = true)
  have p1 := (Context.checkPermitted_iff (fun o _ bs => decide (bs = syntheticBatches o))
    shake_loader).mp (by decide +kernel :
      shakeContext.checkPermitted (fun o _ bs => decide (bs = syntheticBatches o))
        (gridOptions adamwBase grid (0, 0)) (shakeTrace true) = true)
  obtain ⟨R, hR⟩ : ∃ R, shakeContext.run (gridOptions adamwBase grid (0, 0)) (shakeTrace false) = some R :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  obtain ⟨R', hR'⟩ : ∃ R', shakeContext.run (gridOptions adamwBase grid (0, 0)) (shakeTrace true) = some R' :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  refine ⟨R, R', ⟨p0, hR⟩, ⟨p1, hR'⟩, ?_⟩
  have h : (shakeContext.run (gridOptions adamwBase grid (0, 0)) (shakeTrace false)).map RunResult.observe ≠
      (shakeContext.run (gridOptions adamwBase grid (0, 0)) (shakeTrace true)).map RunResult.observe := by
    decide +kernel
  rw [hR, hR'] at h
  intro heq
  exact h (by simp only [Option.map_some, heq])

/-- The choice type of `unconstrainedNetwork` on the synthetic sizes. -/
abbrev FreeChoice : Type := (Fin 1 → ℤ) × ℚ × (Fin 1 → ℤ) × RankedPredictions 4 6

/-- The released program with the released loader and the unconstrained
network semantics, on the synthetic input and environment. -/
abbrev freeContext : Context ℤ Unit FreeChoice 1 2 4 6 :=
  releasedContext (input trainingLabels) (fixedEnvironment 16) (unconstrainedNetwork ℤ 1 2 4 6)

/-- A two-epoch trace whose choices carry the given losses and predictions. -/
def anyTrace (l1 l2 : ℚ) (p1 p2 : RankedPredictions 4 6) : ChoiceTrace FreeChoice 2 :=
  ⟨(fun _ => 0, 0, fun _ => 0, p1),
    [⟨[[0, 1]], [(fun _ => 0, l1, fun _ => 0, p1)], (fun _ => 0, 0, fun _ => 0, p1)⟩,
     ⟨[[0, 1]], [(fun _ => 0, l2, fun _ => 0, p2)], (fun _ => 0, 0, fun _ => 0, p2)⟩]⟩

/-- An observation of the two-epoch, one-batch shape with any losses and
predictions. -/
def anyObs (l1 l2 : ℚ) (p1 p2 : RankedPredictions 4 6) : Observation 4 6 :=
  ⟨[(1, ⟨[⟨2, l1⟩], p1⟩), (2, ⟨[⟨2, l2⟩], p2⟩)]⟩

/-- Vacuity of an unconstrained network semantics: with the released program,
the released loader and `unconstrainedNetwork`, every observation of the
two-epoch, one-batch shape is produced under the synthetic `ADAMW` options,
whatever its losses and test predictions. A production premise has content
for losses and predictions only through a designated network semantics. -/
theorem unconstrained_produces_any (l1 l2 : ℚ) (p1 p2 : RankedPredictions 4 6) :
    freeContext.ProducedBy adamwBase (anyObs l1 l2 p1 p2) := by
  have hs : freeContext.program.optimizer adamwBase = some Source.adamWProgram := rfl
  have hi : adamwBase.Interpreted := by decide
  refine ⟨anyTrace l1 l2 p1 p2, _, ⟨⟨rfl, ?_, _, Context.runLog_eq hi hs, ?_⟩, rfl⟩, ?_⟩
  · intro e he
    simp only [anyTrace, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  · intro r hr
    have hmem := List.mem_map_of_mem (f := EpochRecord.batches) hr
    rw [runEpochs_batches] at hmem
    have hb : r.batches = [[0, 1]] := by
      simp only [anyTrace, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, or_self] at hmem
      exact hmem
    show releasedLoader 2 adamwBase r.epoch r.batches
    rw [hb]
    exact ⟨by decide, [0, 1], by decide +kernel, by decide +kernel⟩
  · rfl

/-! ## Network values, coupled weight decay, seeds, capture, comparisons -/

/-- No network semantics distinguishes the optimizer branch: the `ADAMW` and the
`ADAM` options of a grid cell have the same network values, so every network
semantics gives the same initialization, training pass and evaluation under
both, for every environment and input. -/
theorem branch_invisible {σ ρ : Type} (net : NetworkSemantics ℤ σ ρ 1 2 4 6) (cell : Fin 2 × Fin 1)
    (E : Environment ℤ) (D : Input 2 4 6) :
    net.initialization (gridOptions adamwBase grid cell).network E D.networkView =
        net.initialization (gridOptions adamBase grid cell).network E D.networkView ∧
      net.train (gridOptions adamwBase grid cell).network E D.networkView =
        net.train (gridOptions adamBase grid cell).network E D.networkView ∧
      net.evaluate (gridOptions adamwBase grid cell).network E D.networkView =
        net.evaluate (gridOptions adamBase grid cell).network E D.networkView :=
  NetworkSemantics.functions_eq net rfl E D

/-- A changed weight decay of the coupled branch changes a prediction table
(under `toyNetwork`): with weight decay `2` instead of `1/10` the `ADAM`
execution of cell `(0, 0)` records other numbers of top-1 errors. -/
theorem coupled_decay_changes_predictions :
    (outputIn ctx { gridOptions adamBase grid (0, 0) with weightDecay := 2 }).checkpoints.map
        (fun c => top1ErrorCount evaluation c.2.predictions) ≠
      (adamObs (0, 0)).checkpoints.map (fun c => top1ErrorCount evaluation c.2.predictions) := by
  decide +kernel

/-- `ADAM` prediction records written from the executions with weight decay `2`
do not satisfy the production premise for the base options with weight decay
`1/10`. -/
theorem coupled_decay_records_rejected :
    ¬ PredictionRecords.Produced (predictionRecordsOf .adam .l2
        (fun cell => outputIn ctx { gridOptions adamBase grid cell with weightDecay := 2 }) :
          PredictionRecords evaluation design grid) ctx adamBase := by
  rintro ⟨-, -, -, -, -, -, obs, hprod, -, hentries⟩
  have hobs : ∀ cell, obs cell = adamObs cell := by
    intro cell
    have h := (produced_iff _ _ _ _ _ _).mp (hprod cell)
    rw [adam_runs cell] at h
    exact (Option.some.inj h).symm
  have hfun : obs = adamObs := funext hobs
  subst hfun
  have h := congrArg (fun f : Fin 2 × Fin 1 × Fin 2 → ResultEntry (RankedPredictions 4 6) =>
    (f (0, 0, 0)).payload.map RankedPredictions.rank) hentries
  revert h
  decide +kernel

/-- A declared seed list with a repeated seed is rejected, so no supplied run is
used twice. -/
theorem duplicate_seeds_rejected :
    assembleSeeds (ctx.key adamwBase) [keyed "s0" adamwBase (adamwObs (0, 0))] [0, 0] = none := by
  decide +kernel

/-- A synthetic capture file identity (not a file of the released tree). -/
def syntheticCapture : List PinnedFile :=
  [⟨"capture/record.lua", "0000000000000000000000000000000000000000000000000000000000000000"⟩]

/-- The instrumented program produces exactly the observations of the program
in the formal model, and its run key differs. -/
theorem capture_same_observations (cell : Fin 2 × Fin 1) :
    (context 16 (releasedProgram.withCapture syntheticCapture "synthetic capture")
        (input trainingLabels) toyNetwork).ProducedBy (gridOptions adamwBase grid cell) (adamwObs cell) ∧
      (context 16 (releasedProgram.withCapture syntheticCapture "synthetic capture")
        (input trainingLabels) toyNetwork).key adamwBase ≠ ctx.key adamwBase := by
  refine ⟨(Context.producedBy_withCapture (ctx := ctx) syntheticCapture "synthetic capture" _).mpr
    (adamw_produced cell), ?_⟩
  decide +kernel

/-- The comparison premise for the end-to-end example: both record tables in the
one synthetic context, with base options of equal network values. -/
theorem comparison_produced : ComparisonProduced adamRecords adamwRecords ctx adamBase adamwBase :=
  ⟨adam_records_produced, adamw_records_produced, rfl⟩

/-- The choice type of `unconstrainedNetwork` with one parameter, four test
examples and six classes, on any carrier. -/
abbrev FreeChoiceOn (C : Type) : Type := (Fin 1 → C) × ℚ × (Fin 1 → C) × RankedPredictions 4 6

/-- A program, an input with two training examples and an environment on any
carrier, with the unconstrained network semantics and the released loader. -/
def freeContextOf {C : Type} (P : Program) (D : Input 2 4 6) (E : Environment C) :
    Context C Unit (FreeChoiceOn C) 1 2 4 6 :=
  ⟨P, D, E, unconstrainedNetwork C 1 2 4 6, releasedLoader 2⟩

/-- A two-epoch trace whose choices carry the given losses and predictions. -/
def anyTraceOn {C : Type} (z : C) (l1 l2 : ℚ) (p1 p2 : RankedPredictions 4 6) :
    ChoiceTrace (FreeChoiceOn C) 2 :=
  ⟨(fun _ => z, 0, fun _ => z, p1),
    [⟨[[0, 1]], [(fun _ => z, l1, fun _ => z, p1)], (fun _ => z, 0, fun _ => z, p1)⟩,
     ⟨[[0, 1]], [(fun _ => z, l2, fun _ => z, p2)], (fun _ => z, 0, fun _ => z, p2)⟩]⟩

/-- Vacuity of an unconstrained network semantics, general form: for every
program that interprets the options, every input with two training examples,
every environment on any carrier and every interpreted option value with
batch size two and final epoch two, every observation of the two-epoch,
one-batch shape is produced, whatever its losses and predictions. -/
theorem unconstrained_produces_any_general {C : Type} (P : Program) (D : Input 2 4 6)
    (E : Environment C) (o : Options) {syn : ℕ → List Source.Assignment}
    (hs : P.optimizer o = some syn) (hi : o.Interpreted) (hb : o.batchSize = 2)
    (h2 : o.finalEpoch = 2) (l1 l2 : ℚ) (p1 p2 : RankedPredictions 4 6) :
    (freeContextOf P D E).ProducedBy o (anyObs l1 l2 p1 p2) := by
  have h1 : o.startEpoch = 1 := hi.2.2.1
  have hlog := Context.runLog_eq (ctx := freeContextOf P D E)
    (τ := anyTraceOn (E.ops.constant 0) l1 l2 p1 p2) hi hs
  have hrun : (freeContextOf P D E).run o (anyTraceOn (E.ops.constant 0) l1 l2 p1 p2) =
      some ⟨(freeContextOf P D E).key o,
        (runEpochs (freeContextOf P D E).network (freeContextOf P D E).environment
          (freeContextOf P D E).input (freeContextOf P D E).program.constants o syn
          (trainSize 2 o.batchSize) o.startEpoch (anyTraceOn (E.ops.constant 0) l1 l2 p1 p2).epochs
          ((freeContextOf P D E).startState o
            (anyTraceOn (E.ops.constant 0) l1 l2 p1 p2).initial)).map EpochRecord.result⟩ := by
    simp only [Context.run, hlog, Option.map_some]
  refine ⟨anyTraceOn (E.ops.constant 0) l1 l2 p1 p2, _, ⟨⟨?_, ?_, _, hlog, ?_⟩, hrun⟩, ?_⟩
  · simp [anyTraceOn, Options.epochCount, h1, h2]
  · intro e he
    simp only [anyTraceOn, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  · intro r hr
    have hmem := List.mem_map_of_mem (f := EpochRecord.batches) hr
    rw [runEpochs_batches] at hmem
    have hb' : r.batches = [[0, 1]] := by
      simp only [anyTraceOn, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, or_self] at hmem
      exact hmem
    show releasedLoader 2 o r.epoch r.batches
    rw [hb']
    refine ⟨by omega, [0, 1], by decide +kernel, ?_⟩
    rw [hb]
    decide +kernel
  · rw [h1]
    rfl

/-- Under the unconstrained semantics no change is rejected: the coupled-syntax
program, the input whose labels are all `1`, twelve fractional bits and the
options of cell `(1, 0)` produce every observation of the two-epoch shape. -/
theorem unconstrained_accepts_changes (l1 l2 : ℚ) (p1 p2 : RankedPredictions 4 6) :
    (freeContextOf coupledProgram (input fun _ => 1) (fixedEnvironment 12)).ProducedBy
      (gridOptions adamwBase grid (1, 0)) (anyObs l1 l2 p1 p2) :=
  unconstrained_produces_any_general coupledProgram (input fun _ => 1) (fixedEnvironment 12)
    (gridOptions adamwBase grid (1, 0)) (syn := adamL2Program true) rfl (by decide) rfl rfl
    l1 l2 p1 p2

end AdamW.Execution.Synthetic
