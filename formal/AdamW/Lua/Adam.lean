import AdamW.Lua.AdamSyntax
import AdamW.Lua.Semantics

noncomputable section
namespace AdamW.Lua

variable {n : Nat}

/-- Separate or shared config/state storage, with fresh or initialized buffers.
The callback's output is allocated later and cannot alias an incoming moment. -/
def inputStore (c : AdamConfig) (lrd decayCurrent kind : ℝ)
    (s : AdamState n) (shared fresh : Bool := false) : Store n where
  locals := [[("opfunc", .builtin .callback), ("x", .tensorRef 0),
    ("config", .tableRef 0), ("state", if shared then .nil else .tableRef 1),
    ("math", .mathLib), ("torch", .torchLib)]]
  tables := fun ref key => match ref, key with
    | 0, .name "learningRate" => .number c.learningRate
    | 0, .name "learningRateDecay" => .number lrd
    | 0, .name "beta1" => .number c.beta1
    | 0, .name "beta2" => .number c.beta2
    | 0, .name "epsilon" => .number c.epsilon
    | 0, .name "weightDecay" => .number c.regularization
    | 0, .name "weightDecaycurrent" => .number decayCurrent
    | 0, .name "adam_type" => .number kind
    | r, .name "t" => if r = (if shared then 0 else 1) && !fresh then .number s.step else .nil
    | r, .name "m" => if r = (if shared then 0 else 1) && !fresh then .tensorRef 1 else .nil
    | r, .name "v" => if r = (if shared then 0 else 1) && !fresh then .tensorRef 2 else .nil
    | r, .name "denom" => if r = (if shared then 0 else 1) && !fresh then .tensorRef 3 else .nil
    | _, _ => .nil
  nextTable := if shared then 1 else 2
  tensors := fun ref => match ref with
    | 0 => ⟨true, some s.param⟩
    | 1 => if fresh then ⟨false, none⟩ else ⟨true, some s.firstMoment⟩
    | 2 => if fresh then ⟨false, none⟩ else ⟨true, some s.secondMoment⟩
    | 3 => if fresh then ⟨false, none⟩ else ⟨true, some (fun _ => 0)⟩
    | _ => ⟨false, none⟩
  nextTensor := if fresh then 1 else 4

structure Observation (n : Nat) where
  param : Option (Vec n)
  firstMoment : Option (Vec n)
  secondMoment : Option (Vec n)
  denominator : Option (Vec n)
  oldParam : Option (Vec n)
  counter : Value
  flow : Flow
  returnedLoss : Value

def observe (shared fresh : Bool) (result : Flow × Store n) : Observation n :=
  let (flow, s) := result
  ⟨readTensor s 0, readTensor s (if fresh then 2 else 1),
    readTensor s (if fresh then 3 else 2), readTensor s (if fresh then 4 else 3),
    readTensor s 5, s.tables (if shared then 0 else 1) (.name "t"), flow,
    s.tables (if shared then 1 else 2) (.index 1)⟩

def realObservation (c : AdamConfig) (lrd decayCurrent : ℝ)
    (s : AdamState n) (g : Vec n) (fx : ℝ) (shared : Bool := false) : Observation n :=
  let updated := sourceAdamStep c lrd decayCurrent true s g
  ⟨some updated.param, some updated.firstMoment, some updated.secondMoment,
    some (fun i => Real.sqrt (updated.secondMoment i) + c.epsilon),
    some s.param, .number (s.step + 1 : Nat),
    .returned [.tensorRef 0, .tableRef (if shared then 1 else 2)], .number fx⟩

@[simp] theorem decimal_zero : decimal "0" = some 0 := by decide +kernel
@[simp] theorem decimal_one : decimal "1" = some 1 := by decide +kernel

def prologueStore (c : AdamConfig) (lrd decayCurrent kind : ℝ)
    (s : AdamState n) (g : Vec n) (fx : ℝ) (shared fresh : Bool) : Store n :=
  let base := bindLocals (inputStore c lrd decayCurrent kind s shared fresh)
    ["config", "state", "lr", "lrd", "beta1", "beta2", "epsilon", "wd"]
    [.tableRef 0, .tableRef (if shared then 0 else 1), .number c.learningRate,
      .number lrd, .number c.beta1, .number c.beta2, .number c.epsilon,
      .number c.regularization]
  let (gradientRef, base) := allocTensor base ⟨true, some g⟩
  bindLocals base ["fx", "dfdx"] [.number fx, gradientRef]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem exec_prologue (c : AdamConfig) (lrd decayCurrent kind : ℝ)
    (s : AdamState n) (g : Vec n) (fx : ℝ) (shared fresh : Bool) (k : Nat) :
    exec (fun _ => (fx, g)) (k + 16) AdamSyntax.prologue
      (inputStore c lrd decayCurrent kind s shared fresh) =
      some (.next, prologueStore c lrd decayCurrent kind s g fx shared fresh) := by
  cases shared <;> cases fresh <;>
    simp (maxSteps := 150000) [AdamSyntax.prologue, AdamSyntax.bind, AdamSyntax.v,
      AdamSyntax.num, AdamSyntax.field, AdamSyntax.fallback, exec, execStmt, eval,
      evalList, inputStore, prologueStore, lookupLocal, lookupFrame, firstValue,
      bindLocals, bindLocal, getField, callBuiltin, allocTensor, readTensor, Value.truthy]

def knownFieldWrite (s : Store n) (ref : Nat) (key : String) (v : Value) : Store n :=
  {s with tables := (_root_.Function.update s.tables ref
    (_root_.Function.update (s.tables ref) (.name key) v))}

def initializedStore (c : AdamConfig) (lrd decayCurrent kind : ℝ)
    (s : AdamState n) (g : Vec n) (fx : ℝ) (shared fresh : Bool) : Store n :=
  let ref := if shared then 0 else 1
  let base := prologueStore c lrd decayCurrent kind s g fx shared fresh
  let base := knownFieldWrite base ref "t" (.number (if fresh then 0 else s.step))
  let (mref, base) := if fresh then allocTensor base ⟨true, some (fun _ => 0)⟩
    else (.tensorRef 1, base)
  let base := knownFieldWrite base ref "m" mref
  let (vref, base) := if fresh then allocTensor base ⟨true, some (fun _ => 0)⟩
    else (.tensorRef 2, base)
  let base := knownFieldWrite base ref "v" vref
  let (dref, base) := if fresh then allocTensor base ⟨true, some (fun _ => 0)⟩
    else (.tensorRef 3, base)
  knownFieldWrite base ref "denom" dref

/-- Only the ordinary lookups and storage bounds needed by initialization. -/
private structure InitializationAccess (heap : Store n) (stateRef xRef gradRef : Nat) : Prop where
  stateLocal : lookupLocal heap.locals "state" = .tableRef stateRef
  xLocal : lookupLocal heap.locals "x" = .tensorRef xRef
  gradLocal : lookupLocal heap.locals "dfdx" = .tensorRef gradRef
  stateBound : stateRef < heap.nextTable
  xBound : xRef < heap.nextTensor
  gradBound : gradRef < heap.nextTensor
  gradShaped : (heap.tensors gradRef).shaped = true

private def initializationBuffer (heap : Store n) (stateRef : Nat) (key : String)
    (oldRef : Nat) (fresh : Bool) : Store n :=
  let (value, out) := if fresh then allocTensor heap ⟨true, some (fun _ => 0)⟩
    else (.tensorRef oldRef, heap)
  knownFieldWrite out stateRef key value

private theorem initializationAccess_write (heap : Store n) (stateRef xRef gradRef : Nat)
    (ha : InitializationAccess heap stateRef xRef gradRef) (key : String) (value : Value) :
    InitializationAccess (knownFieldWrite heap stateRef key value) stateRef xRef gradRef :=
  ⟨ha.stateLocal, ha.xLocal, ha.gradLocal, ha.stateBound, ha.xBound, ha.gradBound,
    ha.gradShaped⟩

private theorem initializationAccess_buffer (heap : Store n) (stateRef xRef gradRef : Nat)
    (ha : InitializationAccess heap stateRef xRef gradRef) (key : String)
    (oldRef : Nat) (fresh : Bool) :
    InitializationAccess (initializationBuffer heap stateRef key oldRef fresh)
      stateRef xRef gradRef := by
  cases fresh with
  | false => exact initializationAccess_write heap stateRef xRef gradRef ha key (.tensorRef oldRef)
  | true =>
      refine ⟨ha.stateLocal, ha.xLocal, ha.gradLocal, ha.stateBound, ?_, ?_, ?_⟩
      · exact Nat.lt_succ_of_lt ha.xBound
      · exact Nat.lt_succ_of_lt ha.gradBound
      · simp [initializationBuffer, knownFieldWrite, allocTensor,
          ne_of_lt ha.gradBound, ha.gradShaped]

private theorem initializationBuffer_other (heap : Store n) (stateRef : Nat)
    (key other : String) (oldRef : Nat) (fresh : Bool) (h : other ≠ key) :
    (initializationBuffer heap stateRef key oldRef fresh).tables stateRef (.name other) =
      heap.tables stateRef (.name other) := by
  cases fresh <;> simp [initializationBuffer, knownFieldWrite, allocTensor, h]

/-- Evaluate new/size/zero with an abstract heap. No incoming cell data is read. -/
private theorem eval_initialization_newZeros (cb : Vec n → ℝ × Vec n) (heap : Store n)
    (stateRef xRef gradRef : Nat) (ha : InitializationAccess heap stateRef xRef gradRef)
    (k : Nat) :
    eval cb (k + 8) AdamSyntax.newZeros heap =
      some ([.tensorRef heap.nextTensor],
        (allocTensor heap ⟨true, some (fun _ => 0)⟩).2) := by
  simp [AdamSyntax.newZeros, AdamSyntax.field, AdamSyntax.v, eval, evalList,
    firstValue, ha.xLocal, ha.gradLocal, getField, ha.xBound,
    Nat.not_le_of_lt ha.gradBound,
    callBuiltin, callMethod, ha.gradShaped, allocTensor, writeTensor]

private theorem exec_initialization_counter (cb : Vec n → ℝ × Vec n) (heap : Store n)
    (stateRef xRef gradRef : Nat) (ha : InitializationAccess heap stateRef xRef gradRef)
    (old : ℝ) (fresh : Bool)
    (ht : heap.tables stateRef (.name "t") = if fresh then .nil else .number old)
    (k : Nat) :
    execStmt cb (k + 12)
      (.assignField (AdamSyntax.v "state") "t"
        (AdamSyntax.fallback (AdamSyntax.field "state" "t") (AdamSyntax.num "0"))) heap =
      some (.next, knownFieldWrite heap stateRef "t" (.number (if fresh then 0 else old))) := by
  cases fresh <;>
    simp [execStmt, eval, AdamSyntax.v, AdamSyntax.field, AdamSyntax.fallback,
      AdamSyntax.num, firstValue, ha.stateLocal, getField, ha.stateBound, ht,
      Value.truthy, setField, knownFieldWrite]

private theorem exec_initialization_buffer (cb : Vec n → ℝ × Vec n) (heap : Store n)
    (stateRef xRef gradRef : Nat) (ha : InitializationAccess heap stateRef xRef gradRef)
    (key : String) (oldRef : Nat) (fresh : Bool)
    (hf : heap.tables stateRef (.name key) = if fresh then .nil else .tensorRef oldRef)
    (k : Nat) :
    execStmt cb (k + 12)
      (.assignField (AdamSyntax.v "state") key
        (AdamSyntax.fallback (AdamSyntax.field "state" key) AdamSyntax.newZeros)) heap =
      some (.next, initializationBuffer heap stateRef key oldRef fresh) := by
  have hbase : eval cb (k + 11) (AdamSyntax.v "state") heap =
      some ([.tableRef stateRef], heap) := by
    simp [eval, AdamSyntax.v, ha.stateLocal]
  have hfield : eval cb (k + 10) (AdamSyntax.field "state" key) heap =
      some ([if fresh then .nil else .tensorRef oldRef], heap) := by
    simp [eval, AdamSyntax.field, AdamSyntax.v, ha.stateLocal, getField,
      ha.stateBound, hf, firstValue]
  cases fresh with
  | false =>
      have hvalue : eval cb (k + 11)
          (AdamSyntax.fallback (AdamSyntax.field "state" key) AdamSyntax.newZeros) heap =
          some ([.tensorRef oldRef], heap) := by
        rw [AdamSyntax.fallback, eval, hfield]
        rfl
      rw [execStmt, hbase]
      change (do
        let (values, out) ← eval cb (k + 11)
          (AdamSyntax.fallback (AdamSyntax.field "state" key) AdamSyntax.newZeros) heap
        let out ← setField out (.tableRef stateRef) key (firstValue values)
        pure (Flow.next, out)) = _
      rw [hvalue]
      simp [firstValue, setField, ha.stateBound,
        initializationBuffer, knownFieldWrite]
  | true =>
      have hz : eval cb (k + 10) AdamSyntax.newZeros heap =
          some ([.tensorRef heap.nextTensor],
            (allocTensor heap ⟨true, some (fun _ => 0)⟩).2) := by
        simpa only [Nat.add_assoc] using
          eval_initialization_newZeros cb heap stateRef xRef gradRef ha (k + 2)
      have hvalue : eval cb (k + 11)
          (AdamSyntax.fallback (AdamSyntax.field "state" key) AdamSyntax.newZeros) heap =
          some ([.tensorRef heap.nextTensor],
            (allocTensor heap ⟨true, some (fun _ => 0)⟩).2) := by
        rw [AdamSyntax.fallback, eval, hfield]
        simp [firstValue, Value.truthy, hz]
      rw [execStmt, hbase]
      change (do
        let (values, out) ← eval cb (k + 11)
          (AdamSyntax.fallback (AdamSyntax.field "state" key) AdamSyntax.newZeros) heap
        let out ← setField out (.tableRef stateRef) key (firstValue values)
        pure (Flow.next, out)) = _
      rw [hvalue]
      simp [firstValue, setField, allocTensor, ha.stateBound,
        initializationBuffer, knownFieldWrite]

private theorem exec_initialization_of_access (cb : Vec n → ℝ × Vec n) (heap : Store n)
    (stateRef xRef gradRef : Nat) (ha : InitializationAccess heap stateRef xRef gradRef)
    (old : ℝ) (fresh : Bool)
    (ht : heap.tables stateRef (.name "t") = if fresh then .nil else .number old)
    (hm : heap.tables stateRef (.name "m") = if fresh then .nil else .tensorRef 1)
    (hv : heap.tables stateRef (.name "v") = if fresh then .nil else .tensorRef 2)
    (hd : heap.tables stateRef (.name "denom") = if fresh then .nil else .tensorRef 3)
    (k : Nat) :
    exec cb (k + 16) AdamSyntax.initialization heap =
      some (.next,
        initializationBuffer
          (initializationBuffer
            (initializationBuffer
              (knownFieldWrite heap stateRef "t" (.number (if fresh then 0 else old)))
              stateRef "m" 1 fresh)
            stateRef "v" 2 fresh)
          stateRef "denom" 3 fresh) := by
  let tHeap := knownFieldWrite heap stateRef "t" (.number (if fresh then 0 else old))
  let mHeap := initializationBuffer tHeap stateRef "m" 1 fresh
  let vHeap := initializationBuffer mHeap stateRef "v" 2 fresh
  have hat : InitializationAccess tHeap stateRef xRef gradRef :=
    initializationAccess_write heap stateRef xRef gradRef ha "t" _
  have ham : InitializationAccess mHeap stateRef xRef gradRef :=
    initializationAccess_buffer tHeap stateRef xRef gradRef hat "m" 1 fresh
  have hav : InitializationAccess vHeap stateRef xRef gradRef :=
    initializationAccess_buffer mHeap stateRef xRef gradRef ham "v" 2 fresh
  have hm' : tHeap.tables stateRef (.name "m") = if fresh then .nil else .tensorRef 1 := by
    simpa [tHeap, knownFieldWrite] using hm
  have hv' : mHeap.tables stateRef (.name "v") = if fresh then .nil else .tensorRef 2 := by
    rw [initializationBuffer_other tHeap stateRef "m" "v" 1 fresh (by decide)]
    simpa [tHeap, knownFieldWrite] using hv
  have hd' : vHeap.tables stateRef (.name "denom") = if fresh then .nil else .tensorRef 3 := by
    rw [initializationBuffer_other mHeap stateRef "v" "denom" 2 fresh (by decide),
      initializationBuffer_other tHeap stateRef "m" "denom" 1 fresh (by decide)]
    simpa [tHeap, knownFieldWrite] using hd
  have et := exec_initialization_counter cb heap stateRef xRef gradRef ha old fresh ht (k + 3)
  have em := exec_initialization_buffer cb tHeap stateRef xRef gradRef hat "m" 1 fresh hm' (k + 2)
  have ev := exec_initialization_buffer cb mHeap stateRef xRef gradRef ham "v" 2 fresh hv' (k + 1)
  have ed := exec_initialization_buffer cb vHeap stateRef xRef gradRef hav "denom" 3 fresh hd' k
  change exec cb (k + 16) AdamSyntax.initialization heap =
    some (.next, initializationBuffer vHeap stateRef "denom" 3 fresh)
  simp only [Nat.add_assoc] at et em ev
  dsimp only [tHeap, mHeap, vHeap] at em ev ed ⊢
  simp only [AdamSyntax.initialization, exec, et, em, ev, ed,
    Bind.bind, Pure.pure, Option.bind]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem exec_initialization (c : AdamConfig) (lrd decayCurrent kind : ℝ)
    (s : AdamState n) (g : Vec n) (fx : ℝ) (shared fresh : Bool) (k : Nat) :
    exec (fun _ => (fx, g)) (k + 16) AdamSyntax.initialization
      (prologueStore c lrd decayCurrent kind s g fx shared fresh) =
      some (.next, initializedStore c lrd decayCurrent kind s g fx shared fresh) := by
  change exec (fun _ => (fx, g)) (k + 16) AdamSyntax.initialization
      (prologueStore c lrd decayCurrent kind s g fx shared fresh) =
    some (.next,
      initializationBuffer
        (initializationBuffer
          (initializationBuffer
            (knownFieldWrite (prologueStore c lrd decayCurrent kind s g fx shared fresh)
              (if shared then 0 else 1) "t" (.number (if fresh then 0 else s.step)))
            (if shared then 0 else 1) "m" 1 fresh)
          (if shared then 0 else 1) "v" 2 fresh)
        (if shared then 0 else 1) "denom" 3 fresh)
  refine exec_initialization_of_access (fun _ => (fx, g))
    (prologueStore c lrd decayCurrent kind s g fx shared fresh)
    (if shared then 0 else 1) 0 (if fresh then 1 else 4) ?_ s.step fresh ?_ ?_ ?_ ?_ k
  · cases shared <;> cases fresh <;>
      constructor <;>
      simp [prologueStore, inputStore, bindLocals, bindLocal, firstValue,
        lookupLocal, lookupFrame, allocTensor]
  all_goals
    cases shared <;> cases fresh <;>
      simp [prologueStore, inputStore, bindLocals, bindLocal, firstValue, allocTensor]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem exec_coupled_skipped (c : AdamConfig) (lrd decayCurrent kind : ℝ)
    (s : AdamState n) (g : Vec n) (fx : ℝ) (shared fresh : Bool) (k : Nat)
    (hkind : 0 < kind) :
    exec (fun _ => (fx, g)) (k + 8) [AdamSyntax.coupledBranch]
      (prologueStore c lrd decayCurrent kind s g fx shared fresh) =
      some (.next, prologueStore c lrd decayCurrent kind s g fx shared fresh) := by
  cases shared <;> cases fresh <;>
    simp (maxSteps := 150000) [AdamSyntax.coupledBranch, AdamSyntax.v, AdamSyntax.num,
      AdamSyntax.field, exec, execStmt, eval, inputStore, prologueStore,
      lookupLocal, lookupFrame, firstValue, bindLocals, bindLocal, getField,
      allocTensor, binary, valueEq, Value.truthy, ne_of_gt hkind]

def counterStore (c : AdamConfig) (lrd decayCurrent kind : ℝ)
    (s : AdamState n) (g : Vec n) (fx : ℝ) (shared fresh : Bool) : Store n :=
  let old : ℝ := if fresh then 0 else s.step
  let base := bindLocal (initializedStore c lrd decayCurrent kind s g fx shared fresh)
    "clr" (.number (c.learningRate / (1 + old * lrd)))
  knownFieldWrite base (if shared then 0 else 1) "t" (.number (old + 1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem exec_counter (c : AdamConfig) (lrd decayCurrent kind : ℝ)
    (s : AdamState n) (g : Vec n) (fx : ℝ) (shared fresh : Bool) (k : Nat) :
    exec (fun _ => (fx, g)) (k + 12) (AdamSyntax.updates.take 2)
      (initializedStore c lrd decayCurrent kind s g fx shared fresh) =
      some (.next, counterStore c lrd decayCurrent kind s g fx shared fresh) := by
  cases shared <;> cases fresh <;>
    simp (maxSteps := 150000) [AdamSyntax.updates, AdamSyntax.bind, AdamSyntax.v,
      AdamSyntax.num, AdamSyntax.field, AdamSyntax.add, AdamSyntax.mul, AdamSyntax.div,
      exec, execStmt, eval, evalList, inputStore, prologueStore, initializedStore,
      counterStore, knownFieldWrite, lookupLocal, lookupFrame, firstValue,
      bindLocals, bindLocal, getField, setField, allocTensor, binary]

def adamInitialSegment : List Stmt :=
  AdamSyntax.prologue ++ [AdamSyntax.coupledBranch] ++ AdamSyntax.initialization ++
    AdamSyntax.updates.take 2

theorem adamInitialSegment_is_prefix : adamFunction.body.take 16 = adamInitialSegment := rfl

theorem exec_adamInitialSegment (c : AdamConfig) (lrd decayCurrent kind : ℝ)
    (s : AdamState n) (g : Vec n) (fx : ℝ) (shared fresh : Bool) (hkind : 0 < kind) :
    exec (fun _ => (fx, g)) 40 adamInitialSegment
      (inputStore c lrd decayCurrent kind s shared fresh) =
      some (.next, counterStore c lrd decayCurrent kind s g fx shared fresh) := by
  unfold adamInitialSegment
  simp only [List.append_assoc]
  rw [exec_append _ _ _ _ _ _ (exec_prologue c lrd decayCurrent kind s g fx shared fresh 24)]
  change exec _ 31 _ _ = _
  rw [exec_append _ _ _ _ _ _
    (exec_coupled_skipped c lrd decayCurrent kind s g fx shared fresh 23 hkind)]
  change exec _ 30 _ _ = _
  rw [exec_append _ _ _ _ _ _ (exec_initialization c lrd decayCurrent kind s g fx shared fresh 14)]
  exact exec_counter c lrd decayCurrent kind s g fx shared fresh 14

end AdamW.Lua
