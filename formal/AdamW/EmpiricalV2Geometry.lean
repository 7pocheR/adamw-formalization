import AdamW.EmpiricalV2Records

/-! Expected geometry and original tensor relationships for complete arithmetic
inputs. Capture completeness and success of optional attachments are not gates. -/

namespace AdamW.EmpiricalV2

open EmpiricalTensor EmpiricalClassification

structure Geometry where
  size : Nat
  batchSize : Nat
  crops : Nat
  deriving DecidableEq, Repr

def geometry (e : Expected) : PassKind → Geometry
  | .train => ⟨e.trainingSize, e.trainingBatchSize, 1⟩
  | .test => ⟨e.evaluationSize, e.conditionBatchSize / e.evaluationCrops,
      e.evaluationCrops⟩

def Geometry.jobs (g : Geometry) : Nat :=
  ScheduleProperties.batchCount g.size g.batchSize

def Geometry.jobSize (g : Geometry) (j : Fin g.jobs) : Nat :=
  min g.batchSize (g.size - j.val * g.batchSize)

def Geometry.position (g : Geometry) (j : Fin g.jobs) (i : Fin (g.jobSize j)) :
    Fin g.size :=
  ⟨j.val * g.batchSize + i.val, by
    have hi : i.val < g.size - j.val * g.batchSize :=
      lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)
    omega⟩

def ExpectedGeometry (e : Expected) : Prop :=
  0 < e.trainingSize ∧ 0 < e.trainingBatchSize ∧ 0 < e.evaluationSize ∧
  5 ≤ e.classes ∧ e.trainingSize = e.conditionTrainingExamples ∧
  e.trainingBatchSize = e.conditionBatchSize ∧
  0 < e.evaluationCrops ∧ e.evaluationCrops ≤ e.conditionBatchSize

instance (e : Expected) : Decidable (ExpectedGeometry e) := by
  unfold ExpectedGeometry
  infer_instance

def GeometryMatches (e : Expected) (kind : PassKind) (p : Pass) : Prop :=
  ExpectedGeometry e ∧ p.kind = kind ∧ p.size = (geometry e kind).size ∧
  p.batchSize = (geometry e kind).batchSize ∧ p.crops = (geometry e kind).crops ∧
  0 < (geometry e kind).size ∧ 0 < (geometry e kind).batchSize ∧
  p.ended = true ∧ p.batches.length = (geometry e kind).jobs

instance (e : Expected) (kind : PassKind) (p : Pass) :
    Decidable (GeometryMatches e kind p) := by
  unfold GeometryMatches
  infer_instance

/-- A finite inverse is constructed only after an executable bijection check. -/
def finitePermutation {n : Nat} (f : Fin n → Fin n) : Option (Equiv.Perm (Fin n)) :=
  if h : Function.Bijective f then
    some { toFun := f
           invFun := Fintype.bijInv h
           left_inv := Fintype.leftInverse_bijInv h
           right_inv := Fintype.rightInverse_bijInv h }
  else none

def readConsumption (n : Nat) (raw : List Nat) : Option (Equiv.Perm (Fin n)) := do
  let values ← collectFin (fun i : Fin n => do
    let v ← raw[i.val]?
    if h : v < n then some (⟨v, h⟩ : Fin n) else none)
  finitePermutation values

def readPermutation (n : Nat) (t : Tensor) : Option (Equiv.Perm (Fin n)) := do
  let values ← targetValues t n n
  finitePermutation values

/-- All fields are derived from one pass; original tensors are not packed,
cast, sorted, or replaced. The partition comes from the existing reader. -/
structure PassData (g : Geometry) where
  jobs : Fin g.jobs → Batch
  indices : Fin g.jobs → Tensor
  targets : Fin g.jobs → Tensor
  drawn : Tensor
  effective : Tensor
  drawnOrder : Equiv.Perm (Fin g.size)
  effectiveOrder : Equiv.Perm (Fin g.size)
  consumption : Equiv.Perm (Fin g.jobs)
  partition : Scoring.BatchPartition g.size g.jobs
  partition_checked : EmpiricalBatches.projectPartition g.jobSize indices = some partition

def readPassData (g : Geometry) (p : Pass) : Option (PassData g) := do
  let jobs ← collectFin (fun j : Fin g.jobs => p.batches[j.val]?)
  let indices ← collectFin (fun j => (jobs j).indices.atSite .loader_indices)
  let targets ← collectFin (fun j => (jobs j).targets.atSite .loader_targets)
  let drawn ← p.drawnPermutation.atSite .loader_drawn_permutation
  let effective ← p.effectivePermutation.atSite .loader_effective_permutation
  let drawnOrder ← readPermutation g.size drawn
  let effectiveOrder ← readPermutation g.size effective
  let consumption ← readConsumption g.jobs p.consumption
  match hp : EmpiricalBatches.projectPartition g.jobSize indices with
  | none => none
  | some partition =>
      some ⟨jobs, indices, targets, drawn, effective, drawnOrder, effectiveOrder,
        consumption, partition, hp⟩

def RawLinks (g : Geometry) (p : Pass) (d : PassData g) : Prop :=
  (∀ j, p.batches[j.val]? = some (d.jobs j) ∧ (d.jobs j).enqueue = j.val ∧
    (d.jobs j).indices = .observed .loader_indices (d.indices j) ∧
    (d.jobs j).targets = .observed .loader_targets (d.targets j)) ∧
  p.drawnPermutation = .observed .loader_drawn_permutation d.drawn ∧
  p.effectivePermutation = .observed .loader_effective_permutation d.effective ∧
  p.consumption = List.ofFn (fun c => (d.consumption c).val)

instance (g : Geometry) (p : Pass) (d : PassData g) : Decidable (RawLinks g p d) := by
  unfold RawLinks
  infer_instance

def TensorRole (t : Tensor) (role : Role) : Prop :=
  WellFormed t ∧ RoleCompatible t.descriptor role ∧ Contiguous t

instance (t : Tensor) (role : Role) : Decidable (TensorRole t role) := by
  unfold TensorRole
  infer_instance

def PermutationChecks (kind : PassKind) (g : Geometry) (d : PassData g) : Prop :=
  TensorRole d.drawn (.indices g.size) ∧ TensorRole d.effective (.indices g.size) ∧
  (∀ i, nativeRead d.drawn g.size [i.val] = .ok (d.drawnOrder i)) ∧
  (∀ i, nativeRead d.effective g.size [i.val] = .ok (d.effectiveOrder i)) ∧
  (kind = .test → ∀ i, d.effectiveOrder i = i) ∧
  (∀ j (i : Fin (g.jobSize j)),
    nativeRead (d.indices j) g.size [i.val] =
      .ok (d.effectiveOrder (g.position j i)))

instance (kind : PassKind) (g : Geometry) (d : PassData g) :
    Decidable (PermutationChecks kind g d) := by
  unfold PermutationChecks
  infer_instance

def TargetChecks (classes : Nat) (g : Geometry) (d : PassData g) : Prop :=
  ∀ j, TensorRole (d.targets j) (.targets (g.jobSize j)) ∧
    (targetValues (d.targets j) (g.jobSize j) classes).isSome = true

instance (classes : Nat) (g : Geometry) (d : PassData g) :
    Decidable (TargetChecks classes g d) := by
  unfold TargetChecks
  infer_instance

def PassChecks (e : Expected) (kind : PassKind) (p : Pass)
    (d : PassData (geometry e kind)) : Prop :=
  GeometryMatches e kind p ∧ RawLinks (geometry e kind) p d ∧
  PermutationChecks kind (geometry e kind) d ∧ TargetChecks e.classes (geometry e kind) d

instance (e : Expected) (kind : PassKind) (p : Pass) :
    DecidablePred (PassChecks e kind p) := fun _ => by
  unfold PassChecks
  infer_instance

abbrev CheckedPass (e : Expected) (kind : PassKind) (p : Pass) :=
  {d : PassData (geometry e kind) // PassChecks e kind p d}

def projectPass (e : Expected) (kind : PassKind) (p : Pass) :
    Option (CheckedPass e kind p) :=
  certify (PassChecks e kind p) (readPassData (geometry e kind) p)

theorem projectPass_acceptance (e : Expected) (kind : PassKind) (p : Pass) :
    (projectPass e kind p).isSome = true ↔
      ∃ d, readPassData (geometry e kind) p = some d ∧ PassChecks e kind p d :=
  certify_isSome _ _

theorem CheckedPass.jobs_positive {e : Expected} {kind : PassKind} {p : Pass}
    (d : CheckedPass e kind p) : 0 < (geometry e kind).jobs :=
  ScheduleProperties.batchCount_pos _ _ d.property.1.2.2.2.2.2.1
    d.property.1.2.2.2.2.2.2.1

theorem projectPass_geometry (e : Expected) (kind : PassKind) (p : Pass)
    (d : CheckedPass e kind p) (_accepted : projectPass e kind p = some d) :
    GeometryMatches e kind p ∧
    d.val.partition.size = (geometry e kind).jobSize ∧
    (∑ j, (geometry e kind).jobSize j) = (geometry e kind).size := by
  have sizes := (EmpiricalBatches.projectPartition_sound _ _ _
    d.val.partition_checked).2.1
  refine ⟨d.property.1, sizes, ?_⟩
  rw [← sizes]
  exact d.val.partition.total_size

theorem projectPass_original_jobs (e : Expected) (kind : PassKind) (p : Pass)
    (d : CheckedPass e kind p) (_accepted : projectPass e kind p = some d)
    (j : Fin (geometry e kind).jobs) :
    p.batches[j.val]? = some (d.val.jobs j) ∧ (d.val.jobs j).enqueue = j.val ∧
    (d.val.jobs j).indices = .observed .loader_indices (d.val.indices j) ∧
    (d.val.jobs j).targets = .observed .loader_targets (d.val.targets j) :=
  d.property.2.1.1 j

theorem projectPass_consumption (e : Expected) (kind : PassKind) (p : Pass)
    (d : CheckedPass e kind p) (_accepted : projectPass e kind p = some d) :
    p.consumption = List.ofFn (fun c => (d.val.consumption c).val) ∧
    Function.Bijective d.val.consumption :=
  ⟨d.property.2.1.2.2.2, d.val.consumption.bijective⟩

end AdamW.EmpiricalV2
