import ModernClassifierRandomness
import ModernClassifierTrainingSequence

/-!
# Successive classifier batches with the designated coefficient rule

`DataBatch` supplies only a positive size, images and labels. `prepare` retains those data in
order and supplies `ModernClassifierRandomness.selection` at each batch's own size. At index `i`
the environment is `Nat.iterate advance i initial`, including a nonzero initial counter.

The four sequence wrappers call the existing Adam, AdamW, SGD and SGDW sequence actions on these
prepared inputs. Their success characterizations reuse the actual-action `Chronology`: tensors,
optimizer states and world tokens pass from each returned batch to the next. Only a successful
whole sequence returns its original records/final state paired with the next `SeedCounter`.
Returned failures retain their index and content; thrown IO errors retain their error and token.
The successful prefix before either kind of failure is the existing sequence's prefix.

Preparation is pure indexed generation of batch inputs; coefficient selection is a pure function
of each environment. It is not a mutable random generator, an IO draw-consumption event or a
rollback mechanism. Failure returns
no successful state or next counter, but this does not undo effects of the preceding IO actions.
The number of advances in a successful result equals the number of completed batches.

Inputs and starting state remain supplied. Method coefficients remain fixed as in the existing
sequence API. No initialization, loader order, augmentation, schedule, evaluation, distribution
or independence property, native/GPU/PyTorch agreement or historical observation is established.
Initializer seeds in `ClassifierConfig` are separate from this coefficient rule; no initializer
or key derivation is changed.
-/

namespace ModernClassifierSeededSequence

open Spec TorchLean
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer
open ModernClassifierTrainingBatch
open ModernClassifierTrainingSequence
open ModernClassifierRandomness

/-- Supplied data for one batch, without a selector or coefficient environment. -/
structure DataBatch where
  size : Nat
  positive : 0 < size
  images : TorchLean.Tensor Binary32 (ModernClassifierObjective.imageShape size)
  labels : Fin size → Fin 10

/-- Retain the data and supply the fixed selector at this batch's own size. -/
def prepareBatch (g : SeedCounter) (batch : DataBatch) : BatchInput SeedCounter where
  size := batch.size
  positive := batch.positive
  sel := selection batch.size
  env := g
  images := batch.images
  labels := batch.labels

/-- Forget only the selector and environment, retaining the complete dependent data record. -/
def batchData (input : BatchInput SeedCounter) : DataBatch where
  size := input.size
  positive := input.positive
  images := input.images
  labels := input.labels

/-- Pure preparation in input order, advancing once between successive batches. -/
def prepare (g : SeedCounter) : List DataBatch → List (BatchInput SeedCounter)
  | [] => []
  | batch :: rest => prepareBatch g batch :: prepare (advance g) rest

theorem prepare_length (g : SeedCounter) (batches : List DataBatch) :
    (prepare g batches).length = batches.length := by
  induction batches generalizing g with
  | nil => rfl
  | cons batch rest ih => simp only [prepare, List.length_cons, ih]

/-- Equality of the entire data list preserves sizes, tensors, label functions and their order. -/
theorem prepare_data (g : SeedCounter) (batches : List DataBatch) :
    (prepare g batches).map batchData = batches := by
  induction batches generalizing g with
  | nil => rfl
  | cons batch rest ih =>
      change batch :: (prepare (advance g) rest).map batchData = batch :: rest
      rw [ih]

theorem prepare_sizes (g : SeedCounter) (batches : List DataBatch) :
    (prepare g batches).map BatchInput.size = batches.map DataBatch.size := by
  induction batches generalizing g with
  | nil => rfl
  | cons batch rest ih =>
      change batch.size :: (prepare (advance g) rest).map BatchInput.size =
        batch.size :: rest.map DataBatch.size
      rw [ih]

/-- At each index, the actual prepared input is the original batch with its indexed environment.
Out-of-range positions remain absent. -/
theorem prepare_getElem? (g : SeedCounter) (batches : List DataBatch) (i : Nat) :
    (prepare g batches)[i]? =
      (batches[i]?).map (prepareBatch (Nat.iterate advance i g)) := by
  induction batches generalizing g i with
  | nil => cases i <;> rfl
  | cons batch rest ih =>
      cases i with
      | zero => rfl
      | succ i =>
          change (prepare (advance g) rest)[i]? =
            (rest[i]?).map (prepareBatch (Nat.iterate advance (i + 1) g))
          rw [ih, Function.iterate_succ_apply]

/-- Every present prepared input has the designated selector/environment and exactly the
original data at its index. This applies equally to an input in a stopped sequence's prefix. -/
theorem prepare_input_at (g : SeedCounter) (batches : List DataBatch) (i : Nat)
    (input : BatchInput SeedCounter) (present : (prepare g batches)[i]? = some input) :
    input.env = Nat.iterate advance i g ∧ input.sel = selection input.size ∧
      batches[i]? = some (batchData input) := by
  rw [prepare_getElem?] at present
  cases original : batches[i]? with
  | none =>
      have impossible : (none : Option (BatchInput SeedCounter)) = some input := by
        simpa only [original, Option.map_none] using present
      cases impossible
  | some batch =>
      have same : prepareBatch (Nat.iterate advance i g) batch = input := by
        simpa only [original, Option.map_some, Option.some.injEq] using present
      subst input
      refine ⟨rfl, rfl, ?_⟩
      simp only [batchData, prepareBatch, original]

/-- The counter formula describes the environments actually placed in the input list. -/
theorem prepare_input_counter (g : SeedCounter) (batches : List DataBatch) (i : Nat)
    (input : BatchInput SeedCounter) (present : (prepare g batches)[i]? = some input) :
    input.env.seed = g.seed ∧ input.env.counter = g.counter + 24 * i := by
  rw [(prepare_input_at g batches i input present).1]
  exact iterate_advance g i

section Result

variable {Result Failure : Type}

/-- Attach a next counter only to success. The action's failures and IO errors are unchanged. -/
def withNextCounter (next : SeedCounter) (action : IO (Except Failure Result)) :
    IO (Except Failure (Result × SeedCounter)) :=
  action >>= fun result => pure (match result with
    | .error failure => .error failure
    | .ok value => .ok (value, next))

theorem withNextCounter_world (next : SeedCounter) (action : IO (Except Failure Result))
    (s : Void IO.RealWorld) :
    withNextCounter next action s =
      match action s with
      | .error e s' => EST.Out.error e s'
      | .ok (.error failure) s' => EST.Out.ok (.error failure) s'
      | .ok (.ok value) s' => EST.Out.ok (.ok (value, next)) s' := by
  cases h : action s with
  | error e token => exact io_bind_error h
  | ok result token =>
      cases result with
      | error failure => exact io_bind_ok h
      | ok value => exact io_bind_ok h

theorem withNextCounter_ok_iff (next : SeedCounter) (action : IO (Except Failure Result))
    (s s' : Void IO.RealWorld) (value : Result) (returnedNext : SeedCounter) :
    withNextCounter next action s = EST.Out.ok (.ok (value, returnedNext)) s' ↔
      action s = EST.Out.ok (.ok value) s' ∧ returnedNext = next := by
  cases h : action s with
  | error e token => simp [withNextCounter_world, h]
  | ok result token =>
      cases result with
      | error failure => simp [withNextCounter_world, h]
      | ok result =>
          simp [withNextCounter_world, h, and_assoc, and_left_comm, and_comm, eq_comm]

theorem withNextCounter_failure_iff (next : SeedCounter) (action : IO (Except Failure Result))
    (s s' : Void IO.RealWorld) (failure : Failure) :
    withNextCounter next action s = EST.Out.ok (.error failure) s' ↔
      action s = EST.Out.ok (.error failure) s' := by
  cases h : action s with
  | error e token => simp [withNextCounter_world, h]
  | ok result token => cases result <;> simp [withNextCounter_world, h]

theorem withNextCounter_throw_iff (next : SeedCounter) (action : IO (Except Failure Result))
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    withNextCounter next action s = EST.Out.error e s' ↔
      action s = EST.Out.error e s' := by
  cases h : action s with
  | error error token => simp [withNextCounter_world, h]
  | ok result token => cases result <;> simp [withNextCounter_world, h]

end Result

/-! The helpers above do not choose the training action. Each application below calls the
existing concrete method, with its coefficients unchanged for the entire sequence. -/

def adamSequence (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter)
    (batches : List DataBatch) :=
  withNextCounter (Nat.iterate advance batches.length g)
    (ModernClassifierTrainingSequence.adamSequence cfg lam start (prepare g batches))

def adamWSequence (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter)
    (batches : List DataBatch) :=
  withNextCounter (Nat.iterate advance batches.length g)
    (ModernClassifierTrainingSequence.adamWSequence cfg start (prepare g batches))

def sgdSequence (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter)
    (batches : List DataBatch) :=
  withNextCounter (Nat.iterate advance batches.length g)
    (ModernClassifierTrainingSequence.sgdSequence cfg α lam η start (prepare g batches))

def sgdwSequence (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter)
    (batches : List DataBatch) :=
  withNextCounter (Nat.iterate advance batches.length g)
    (ModernClassifierTrainingSequence.sgdwSequence cfg α lam η start (prepare g batches))

/-- Success of the actual coupled Adam action, with the designated inputs and next counter. -/
theorem adamSequence_ok_iff (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter)
    (batches : List DataBatch) (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamFamily Binary32)) (next : SeedCounter) :
    adamSequence cfg lam start g batches s = EST.Out.ok (.ok ((records, final), next)) s' ↔
      Chronology (adamOptimize cfg lam) (adamAction cfg lam) start (prepare g batches)
        s records final s' ∧ next = Nat.iterate advance batches.length g := by
  rw [adamSequence, withNextCounter_ok_iff,
    ModernClassifierTrainingSequence.adamSequence_ok_iff]

/-- Success of the actual AdamW action, with the designated inputs and next counter. -/
theorem adamWSequence_ok_iff (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter)
    (batches : List DataBatch) (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32)) (next : SeedCounter) :
    adamWSequence cfg start g batches s = EST.Out.ok (.ok ((records, final), next)) s' ↔
      Chronology (adamWOptimize cfg) (adamWAction cfg) start (prepare g batches)
        s records final s' ∧ next = Nat.iterate advance batches.length g := by
  rw [adamWSequence, withNextCounter_ok_iff,
    ModernClassifierTrainingSequence.adamWSequence_ok_iff]

/-- Success of the actual coupled SGD action, with the designated inputs and next counter. -/
theorem sgdSequence_ok_iff (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter)
    (batches : List DataBatch) (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter) :
    sgdSequence cfg α lam η start g batches s = EST.Out.ok (.ok ((records, final), next)) s' ↔
      Chronology (sgdOptimize cfg α lam η) (sgdAction cfg α lam η) start (prepare g batches)
        s records final s' ∧ next = Nat.iterate advance batches.length g := by
  rw [sgdSequence, withNextCounter_ok_iff,
    ModernClassifierTrainingSequence.sgdSequence_ok_iff]

/-- Success of the actual SGDW action, with the designated inputs and next counter. -/
theorem sgdwSequence_ok_iff (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter)
    (batches : List DataBatch) (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter) :
    sgdwSequence cfg α lam η start g batches s = EST.Out.ok (.ok ((records, final), next)) s' ↔
      Chronology (sgdwOptimize cfg α lam η) (sgdwAction cfg α lam η) start (prepare g batches)
        s records final s' ∧ next = Nat.iterate advance batches.length g := by
  rw [sgdwSequence, withNextCounter_ok_iff,
    ModernClassifierTrainingSequence.sgdwSequence_ok_iff]

/-- A successful chronology has one loss record per supplied data batch, in the same size order.
Its returned counter is advanced by the number of completed batches, with no seed reset. -/
theorem prepared_chronology_result {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    {optimize : BatchOptimize SeedCounter cfg State} {action : BatchAction optimize}
    {start final : TrainingState cfg State} {g next : SeedCounter} {batches : List DataBatch}
    {s s' : Void IO.RealWorld} {records : List StepRecord}
    (chronology : Chronology optimize action start (prepare g batches) s records final s')
    (next_eq : next = Nat.iterate advance batches.length g) :
    records.length = batches.length ∧ records.map StepRecord.size = batches.map DataBatch.size ∧
      next = Nat.iterate advance records.length g ∧
      next.seed = g.seed ∧ next.counter = g.counter + 24 * records.length := by
  have count := chronology.length_eq.trans (prepare_length g batches)
  refine ⟨count, chronology.sizes.trans (prepare_sizes g batches), ?_, ?_, ?_⟩
  · rw [count]; exact next_eq
  · rw [next_eq]; exact (iterate_advance g batches.length).1
  · rw [next_eq, count]; exact (iterate_advance g batches.length).2

/-! The following two abbreviations spell out the existing sequence's stopping characterizations.
They introduce no alternative step function or independent per-step return premise. -/

/-- A successful prefix followed by the actual action's returned failure, with its token. -/
abbrev FailurePrefix {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (optimize : BatchOptimize SeedCounter cfg State) (action : BatchAction optimize)
    (start : TrainingState cfg State) (g : SeedCounter) (batches : List DataBatch)
    (s s' : Void IO.RealWorld) (position : Nat) (failure : BatchFailure) : Prop :=
  ∃ (done : List (BatchInput SeedCounter)) (failing : BatchInput SeedCounter)
    (remaining : List (BatchInput SeedCounter)) (records : List StepRecord)
    (reached : TrainingState cfg State) (s₁ : Void IO.RealWorld),
    prepare g batches = done ++ failing :: remaining ∧ position = done.length ∧
    Chronology optimize action start done s records reached s₁ ∧
    action failing (suppliedTensors reached failing) (suppliedStates reached failing) s₁ =
      EST.Out.ok (.error failure) s'

/-- A successful prefix followed by the actual action's thrown IO error, with its token. -/
abbrev ThrowPrefix {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (optimize : BatchOptimize SeedCounter cfg State) (action : BatchAction optimize)
    (start : TrainingState cfg State) (g : SeedCounter) (batches : List DataBatch)
    (s s' : Void IO.RealWorld) (e : IO.Error) : Prop :=
  ∃ (done : List (BatchInput SeedCounter)) (failing : BatchInput SeedCounter)
    (remaining : List (BatchInput SeedCounter)) (records : List StepRecord)
    (reached : TrainingState cfg State) (s₁ : Void IO.RealWorld),
    prepare g batches = done ++ failing :: remaining ∧
    Chronology optimize action start done s records reached s₁ ∧
    action failing (suppliedTensors reached failing) (suppliedStates reached failing) s₁ =
      EST.Out.error e s'

theorem adamSequence_failure_iff (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter)
    (batches : List DataBatch) (s s' : Void IO.RealWorld) (position : Nat)
    (failure : BatchFailure) :
    adamSequence cfg lam start g batches s =
        EST.Out.ok (.error { index := position, failure := failure }) s' ↔
      FailurePrefix (adamOptimize cfg lam) (adamAction cfg lam)
        start g batches s s' position failure :=
  (withNextCounter_failure_iff _ _ s s' _).trans
    (ModernClassifierTrainingSequence.adamSequence_failure_iff
      cfg lam start (prepare g batches) s s' position failure)

theorem adamWSequence_failure_iff (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter)
    (batches : List DataBatch) (s s' : Void IO.RealWorld) (position : Nat)
    (failure : BatchFailure) :
    adamWSequence cfg start g batches s =
        EST.Out.ok (.error { index := position, failure := failure }) s' ↔
      FailurePrefix (adamWOptimize cfg) (adamWAction cfg)
        start g batches s s' position failure :=
  (withNextCounter_failure_iff _ _ s s' _).trans
    (ModernClassifierTrainingSequence.adamWSequence_failure_iff
      cfg start (prepare g batches) s s' position failure)

theorem sgdSequence_failure_iff (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter)
    (batches : List DataBatch) (s s' : Void IO.RealWorld) (position : Nat)
    (failure : BatchFailure) :
    sgdSequence cfg α lam η start g batches s =
        EST.Out.ok (.error { index := position, failure := failure }) s' ↔
      FailurePrefix (sgdOptimize cfg α lam η) (sgdAction cfg α lam η)
        start g batches s s' position failure :=
  (withNextCounter_failure_iff _ _ s s' _).trans
    (ModernClassifierTrainingSequence.sgdSequence_failure_iff
      cfg α lam η start (prepare g batches) s s' position failure)

theorem sgdwSequence_failure_iff (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η : Binary32) (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter)
    (batches : List DataBatch) (s s' : Void IO.RealWorld) (position : Nat)
    (failure : BatchFailure) :
    sgdwSequence cfg α lam η start g batches s =
        EST.Out.ok (.error { index := position, failure := failure }) s' ↔
      FailurePrefix (sgdwOptimize cfg α lam η) (sgdwAction cfg α lam η)
        start g batches s s' position failure :=
  (withNextCounter_failure_iff _ _ s s' _).trans
    (ModernClassifierTrainingSequence.sgdwSequence_failure_iff
      cfg α lam η start (prepare g batches) s s' position failure)

theorem adamSequence_throw_iff (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter)
    (batches : List DataBatch) (s s' : Void IO.RealWorld) (e : IO.Error) :
    adamSequence cfg lam start g batches s = EST.Out.error e s' ↔
      ThrowPrefix (adamOptimize cfg lam) (adamAction cfg lam) start g batches s s' e :=
  (withNextCounter_throw_iff _ _ s s' e).trans
    (ModernClassifierTrainingSequence.adamSequence_throw_iff
      cfg lam start (prepare g batches) s s' e)

theorem adamWSequence_throw_iff (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter)
    (batches : List DataBatch) (s s' : Void IO.RealWorld) (e : IO.Error) :
    adamWSequence cfg start g batches s = EST.Out.error e s' ↔
      ThrowPrefix (adamWOptimize cfg) (adamWAction cfg) start g batches s s' e :=
  (withNextCounter_throw_iff _ _ s s' e).trans
    (ModernClassifierTrainingSequence.adamWSequence_throw_iff
      cfg start (prepare g batches) s s' e)

theorem sgdSequence_throw_iff (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter)
    (batches : List DataBatch) (s s' : Void IO.RealWorld) (e : IO.Error) :
    sgdSequence cfg α lam η start g batches s = EST.Out.error e s' ↔
      ThrowPrefix (sgdOptimize cfg α lam η) (sgdAction cfg α lam η) start g batches s s' e :=
  (withNextCounter_throw_iff _ _ s s' e).trans
    (ModernClassifierTrainingSequence.sgdSequence_throw_iff
      cfg α lam η start (prepare g batches) s s' e)

theorem sgdwSequence_throw_iff (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter)
    (batches : List DataBatch) (s s' : Void IO.RealWorld) (e : IO.Error) :
    sgdwSequence cfg α lam η start g batches s = EST.Out.error e s' ↔
      ThrowPrefix (sgdwOptimize cfg α lam η) (sgdwAction cfg α lam η) start g batches s s' e :=
  (withNextCounter_throw_iff _ _ s s' e).trans
    (ModernClassifierTrainingSequence.sgdwSequence_throw_iff
      cfg α lam η start (prepare g batches) s s' e)

/-- In either stopping characterization the failing action has the next indexed environment.
The complete data decomposition preserves the successful prefix, failing batch and unrun suffix. -/
theorem prepare_stopping_input (g : SeedCounter) (batches : List DataBatch)
    (done : List (BatchInput SeedCounter)) (failing : BatchInput SeedCounter)
    (remaining : List (BatchInput SeedCounter))
    (splitInputs : prepare g batches = done ++ failing :: remaining) :
    failing.env = Nat.iterate advance done.length g ∧ failing.sel = selection failing.size ∧
      batches = done.map batchData ++ batchData failing :: remaining.map batchData := by
  have present : (prepare g batches)[done.length]? = some failing := by
    rw [splitInputs, List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  have atIndex := prepare_input_at g batches done.length failing present
  refine ⟨atIndex.1, atIndex.2.1, ?_⟩
  rw [← prepare_data g batches, splitInputs, List.map_append, List.map_cons]

theorem adamSequence_nil (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter) :
    adamSequence cfg lam start g [] = pure (.ok (([], start), g)) := rfl

theorem adamWSequence_nil (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter) :
    adamWSequence cfg start g [] = pure (.ok (([], start), g)) := rfl

theorem sgdSequence_nil (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) :
    sgdSequence cfg α lam η start g [] = pure (.ok (([], start), g)) := rfl

theorem sgdwSequence_nil (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) :
    sgdwSequence cfg α lam η start g [] = pure (.ok (([], start), g)) := rfl

end ModernClassifierSeededSequence
