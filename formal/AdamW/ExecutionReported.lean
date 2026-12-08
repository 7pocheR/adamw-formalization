import AdamW.ExperimentDesign
import AdamW.RunStatistics

/-!
# Reported observations, replicated values and their comparison

Two routes enter the same quantities.

* Reported route. A `ReportedObservation` is a value printed in, or read from,
  the pinned paper: its `PaperLocation`, its `MeasurementMeaning` and its
  `Reading`. `ReportedHolds obs runs` is the reported-observation premise: the
  quantity that the meaning denotes for the designated runs is defined and lies
  in the reading's interval. It is a premise about the historical experiment;
  nothing here establishes it.
* Replication route. A replicated value is the same quantity, computed by
  `MeasurementMeaning.quantity` from runs whose experiments are built from new
  observations (`replicatedOf`). A rerun is a new observation, not a record of
  the historical runs.

A measurement meaning states what a reported number is a value of:

* the classification metric and the unit (fraction or percent);
* the method label and, when declared, the admitted coefficient conventions
  (for example both decoupled conventions when the source prints decoupled
  weight decay without saying whether it is normalized);
* the selection domain: the declared values of both grid coordinates (the exact
  values, or only their number when the values are not printed) and the cells
  selected by their coordinate values, never by indices (`CellDomain`);
* the checkpoint plan: budget unit, horizon and endpoint rule, and, when
  declared, the checkpoint budgets, the eligible checkpoints and the budget of
  every selected endpoint (`PlanDeclaration`);
* the declared experimental conditions, each when declared
  (`ConditionsDeclaration`);
* the identity of the evaluation set: dataset and split names, and the example
  identifiers and labels when they are available (`EvaluationIdentity`);
* the seed convention: one run, the mean over a declared list of seeds, or one
  run or a mean over several runs with distinct seeds, which of the two not
  being stated (`SeedConvention`). Seed labels are not run identities: the
  quantity requires distinct designated execution identifiers (`RunsDistinct`).
  Two executions may have identical predictions. Identifiers do not establish
  provenance or independence: their correspondence to distinct executions is
  part of the external observation premise, not proved by this module.

`MeasurementMeaning.quantity` checks every declared part against the runs, the
shared evaluation set, design and grid, and is otherwise the minimum over the
selected cells of the cell score: the unit times the mean over the runs
(`seedMean`) of the endpoint rate at the cell. Absent declarations constrain
nothing; their absence is part of the meaning and is reported with each
observation. The dataset and split names of an evaluation identity without
example identifiers are not compared with anything: such an observation
identifies its evaluation set by name only.

Readings. A printed decimal denotes the closed interval allowed by a stated
rounding assumption (`PrintedRounding`): within half a unit of the last printed
digit for rounding to nearest, within one unit when the rounding rule is not
known. A figure reading is a justified interval with a proof that its lower
bound does not exceed its upper bound, so a malformed reading cannot be formed
(`Reading.lower_le_upper`).

Order from readings alone: the readings of two observations determine the strict
order of every pair of admitted values exactly when the intervals are separated
(`readings_order_iff`); otherwise neither order is determined
(`readings_order_not_determined`, `readings_both_strict_orders`). `orderStatus`
computes the classification and the `orderStatus_*_iff` theorems show that it is
exactly what the readings determine.

Agreement. `Agrees obs rep tolerance` is a separate mathematical relation
between a reading and a replicated value: the replicated meaning is complete and
refines the reported one (every declared part equal, compatible seed
conventions), and the value lies within the recorded tolerance of the interval.
The tolerance carries its justification. With the reported-observation premise,
agreement bounds the difference between the historical and the replicated
quantity by the interval width plus the tolerance (`agrees_bound`). It does not
state that the replicated value came from an execution, that the historical
quantity equals it (`agreement_leaves_history_open`), or that the rerun
establishes historical provenance.
-/

namespace AdamW.Execution

open ExperimentComparisons ExperimentDesign

/-! ## Locations and readings -/

/-- Location of a reported value in the pinned paper: the paper identifier with
its version, the file of the paper source that carries the value (a figure file
or the TeX source) with the SHA-256 digest of its bytes, and the item within it
(figure, panel, series or node; or a TeX line with the quoted words). A digest
identifies bytes; it does not establish what a figure depicts. -/
structure PaperLocation where
  paper : String
  file : String
  sha256 : String
  item : String
  deriving DecidableEq, Repr

/-- Rounding assumption under which a printed decimal is read. -/
inductive PrintedRounding where
  /-- The value was rounded to the nearest unit of the last printed digit: it
  lies within half a unit of the printed number. The interval is closed, so
  either resolution of a tie is admitted. -/
  | nearest
  /-- The rounding rule is not known: the value differs from the printed number
  by at most one unit of the last printed digit. This covers rounding to
  nearest, truncation and rounding up. -/
  | withinOneUnit
  deriving DecidableEq, Repr

/-- Half the width of the admitted interval, in units of the last printed digit. -/
def PrintedRounding.halfWidth : PrintedRounding → ℚ
  | nearest => 1 / 2
  | withinOneUnit => 1

theorem PrintedRounding.halfWidth_pos (rounding : PrintedRounding) : 0 < rounding.halfWidth := by
  cases rounding <;> norm_num [halfWidth]

/-- How a reported number determines an interval. -/
inductive Reading where
  /-- A printed decimal `digits / 10 ^ decimals` read under a rounding assumption. -/
  | printed (digits : ℤ) (decimals : ℕ) (rounding : PrintedRounding)
  /-- A value read from a figure: the justified interval, with a proof that it
  is not empty and the reading procedure and its assumptions stated in
  `justification`. -/
  | figure (lower upper : ℚ) (ordered : lower ≤ upper) (justification : String)

namespace Reading

def lower : Reading → ℚ
  | printed digits decimals rounding =>
      (digits : ℚ) / 10 ^ decimals - rounding.halfWidth * (1 / 10 ^ decimals)
  | figure lower _ _ _ => lower

def upper : Reading → ℚ
  | printed digits decimals rounding =>
      (digits : ℚ) / 10 ^ decimals + rounding.halfWidth * (1 / 10 ^ decimals)
  | figure _ upper _ _ => upper

/-- The reading admits the value. -/
def Admits (reading : Reading) (q : ℚ) : Prop := reading.lower ≤ q ∧ q ≤ reading.upper

instance (reading : Reading) (q : ℚ) : Decidable (reading.Admits q) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Every reading has a nonempty interval. -/
theorem lower_le_upper (reading : Reading) : reading.lower ≤ reading.upper := by
  cases reading with
  | printed digits decimals rounding =>
      have h : (0 : ℚ) < rounding.halfWidth * (1 / 10 ^ decimals) :=
        mul_pos rounding.halfWidth_pos (by positivity)
      simp only [lower, upper]
      linarith
  | figure lower upper ordered _ => exact ordered

/-- No reading has its lower bound above its upper bound: a malformed reading
cannot be formed. -/
theorem not_malformed (reading : Reading) : ¬ reading.upper < reading.lower :=
  not_lt.mpr reading.lower_le_upper

/-- A printed decimal read as rounded to nearest admits an interval whose width
is one unit of the last printed digit. -/
theorem printed_width (digits : ℤ) (decimals : ℕ) :
    (printed digits decimals .nearest).upper - (printed digits decimals .nearest).lower =
      1 / 10 ^ decimals := by
  simp only [upper, lower, PrintedRounding.halfWidth]
  ring

/-- A printed decimal read without a known rounding rule admits an interval
whose width is two units of the last printed digit. -/
theorem printed_width_withinOneUnit (digits : ℤ) (decimals : ℕ) :
    (printed digits decimals .withinOneUnit).upper -
        (printed digits decimals .withinOneUnit).lower = 2 / 10 ^ decimals := by
  simp only [upper, lower, PrintedRounding.halfWidth]
  ring

theorem printed_admits_center (digits : ℤ) (decimals : ℕ) (rounding : PrintedRounding) :
    (printed digits decimals rounding).Admits ((digits : ℚ) / 10 ^ decimals) := by
  have h : (0 : ℚ) < rounding.halfWidth * (1 / 10 ^ decimals) :=
    mul_pos rounding.halfWidth_pos (by positivity)
  constructor <;> simp only [lower, upper] <;> linarith

/-- Rounding to nearest admits a subset of what an unknown rounding rule admits. -/
theorem printed_nearest_admits {digits : ℤ} {decimals : ℕ} {q : ℚ}
    (h : (printed digits decimals .nearest).Admits q) :
    (printed digits decimals .withinOneUnit).Admits q := by
  have hp : (0 : ℚ) < 1 / 10 ^ decimals := by positivity
  obtain ⟨h1, h2⟩ := h
  simp only [lower, upper, PrintedRounding.halfWidth] at h1 h2
  refine ⟨?_, ?_⟩ <;> simp only [lower, upper, PrintedRounding.halfWidth] <;> linarith

end Reading

/-! ## Measurement meanings -/

/-- Unit of a reported value: an error fraction, or a percentage. -/
inductive ReportedUnit where
  | fraction
  | percent
  deriving DecidableEq, Repr

def ReportedUnit.scale : ReportedUnit → ℚ
  | fraction => 1
  | percent => 100

/-- A declared requirement on one actual value: an absent declaration
constrains nothing, a present one must hold of the actual value. -/
def IfDeclared {α : Type*} (declared : Option α) (holds : α → Prop) : Prop :=
  ∀ v, declared = some v → holds v

instance {α : Type*} (declared : Option α) (holds : α → Prop) [DecidablePred holds] :
    Decidable (IfDeclared declared holds) :=
  match declared with
  | none => isTrue fun _ h => by cases h
  | some v => decidable_of_iff (holds v)
      ⟨fun h w hw => by obtain rfl := Option.some.inj hw; exact h, fun h => h v rfl⟩

@[simp] theorem ifDeclared_none {α : Type*} (holds : α → Prop) : IfDeclared none holds :=
  fun _ h => by cases h

@[simp] theorem ifDeclared_some {α : Type*} (v : α) (holds : α → Prop) :
    IfDeclared (some v) holds ↔ holds v :=
  ⟨fun h => h v rfl, fun h w hw => by obtain rfl := Option.some.inj hw; exact h⟩

/-- The values of one grid coordinate as the source declares them: the exact
values, each listed once; only their number; or neither. -/
inductive CoordinateDeclaration where
  | values (vs : List ℚ)
  | count (c : ℕ)
  | unstated
  deriving DecidableEq, Repr

/-- The grid's values of a coordinate, listed in index order, are the declared
values (as many, and the same values in any order), or as many as declared; an
unstated declaration constrains nothing. -/
def CoordinateDeclaration.Fits : CoordinateDeclaration → List ℚ → Prop
  | values vs, ws => ws.length = vs.length ∧ (∀ w ∈ ws, w ∈ vs) ∧ ∀ v ∈ vs, v ∈ ws
  | count c, ws => ws.length = c
  | unstated, _ => True

instance (D : CoordinateDeclaration) (ws : List ℚ) : Decidable (D.Fits ws) :=
  match D with
  | .values _ => inferInstanceAs (Decidable (_ ∧ _))
  | .count _ => inferInstanceAs (Decidable (_ = _))
  | .unstated => isTrue trivial

/-- Cells of a grid selected by their coordinate values. -/
inductive CellDomain where
  /-- every cell -/
  | all
  /-- the cells with this learning rate -/
  | rateEq (v : ℚ)
  /-- the cells with another learning rate -/
  | rateNe (v : ℚ)
  /-- the cells with this decay coefficient -/
  | decayEq (v : ℚ)
  /-- the cells with another decay coefficient -/
  | decayNe (v : ℚ)
  /-- the cells selected by both -/
  | both (p q : CellDomain)
  deriving DecidableEq, Repr

/-- Whether a cell with learning rate `a` and decay coefficient `x` is selected. -/
def CellDomain.holds : CellDomain → ℚ → ℚ → Bool
  | all, _, _ => true
  | rateEq v, a, _ => decide (a = v)
  | rateNe v, a, _ => decide (a ≠ v)
  | decayEq v, _, x => decide (x = v)
  | decayNe v, _, x => decide (x ≠ v)
  | both p q, a, x => p.holds a x && q.holds a x

variable {n classes k r d : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {grid : ParameterGrid r d}

/-- The cells of the grid whose coordinate values the domain selects. -/
def CellDomain.cells (D : CellDomain) (grid : ParameterGrid r d) : Finset (Fin r × Fin d) :=
  Finset.univ.filter fun c => D.holds (grid.learningRate c.1) (grid.decay c.2) = true

theorem CellDomain.mem_cells (D : CellDomain) (grid : ParameterGrid r d) (c : Fin r × Fin d) :
    c ∈ D.cells grid ↔ D.holds (grid.learningRate c.1) (grid.decay c.2) = true := by
  simp [CellDomain.cells]

/-- A domain that fixes both coordinate values selects at most one cell. -/
theorem CellDomain.node_subsingleton (a x : ℚ) (grid : ParameterGrid r d)
    {c c' : Fin r × Fin d} (hc : c ∈ (both (rateEq a) (decayEq x)).cells grid)
    (hc' : c' ∈ (both (rateEq a) (decayEq x)).cells grid) : c = c' := by
  simp only [CellDomain.mem_cells, CellDomain.holds, Bool.and_eq_true, decide_eq_true_eq] at hc hc'
  exact Prod.ext (grid.learningRate_unique (hc.1.trans hc'.1.symm))
    (grid.decay_unique (hc.2.trans hc'.2.symm))

/-- The checkpoint plan as the source declares it: the budget unit; and, each
when declared, the horizon, the endpoint rule, the budgets of all checkpoints in
chronological order, the eligible checkpoints as a mask in the same order, and
the budget of every selected endpoint. -/
structure PlanDeclaration where
  unit : BudgetUnit
  horizon : Option ℚ
  rule : Option EndpointRule
  budgets : Option (List ℚ)
  eligible : Option (List Bool)
  endpointBudget : Option ℚ
  deriving DecidableEq, Repr

/-- The design fits the declared plan. -/
def PlanDeclaration.Fits (P : PlanDeclaration) (unit : BudgetUnit) (design : Design unit k) : Prop :=
  unit = P.unit ∧ IfDeclared P.horizon (design.horizon = ·) ∧ IfDeclared P.rule (design.rule = ·) ∧
    IfDeclared P.budgets (fun bs => List.ofFn design.plan.budget = bs) ∧
    IfDeclared P.eligible (fun m => List.ofFn (fun i => decide (i ∈ design.plan.eligible)) = m)

instance (P : PlanDeclaration) (unit : BudgetUnit) (design : Design unit k) :
    Decidable (P.Fits unit design) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The pattern of a learning-rate schedule as the source declares it: a fixed
rate, drops at the listed epochs (the drop factor not declared), or cosine
annealing (the periods not declared). -/
inductive SchedulePattern where
  | fixed
  | stepDropAt (epochs : List ℚ)
  | cosine
  deriving DecidableEq, Repr

def SchedulePattern.fits : SchedulePattern → ScheduleDeclaration → Bool
  | .fixed, .fixed => true
  | .stepDropAt epochs, .stepDrop epochs' _ => decide (epochs' = epochs)
  | .cosine, .cosine _ _ => true
  | _, _ => false

/-- The experimental conditions as the source declares them, each when declared. -/
structure ConditionsDeclaration where
  depth : Option ℕ
  residualBranches : Option ℕ
  firstBlockWidth : Option ℕ
  trainingExamples : Option ℕ
  batchSize : Option ℕ
  evaluationCrops : Option ℕ
  forwardShake : Option Bool
  backwardShake : Option Bool
  shakeImage : Option Bool
  schedule : Option SchedulePattern
  deriving DecidableEq, Repr

/-- The declared conditions of a design fit every declared field. -/
def ConditionsDeclaration.Fits (C : ConditionsDeclaration) (c : DeclaredConditions) : Prop :=
  IfDeclared C.depth (c.depth = ·) ∧ IfDeclared C.residualBranches (c.residualBranches = ·) ∧
    IfDeclared C.firstBlockWidth (c.firstBlockWidth = ·) ∧
    IfDeclared C.trainingExamples (c.trainingExamples = ·) ∧ IfDeclared C.batchSize (c.batchSize = ·) ∧
    IfDeclared C.evaluationCrops (c.evaluationCrops = ·) ∧
    IfDeclared C.forwardShake (c.forwardShake = ·) ∧ IfDeclared C.backwardShake (c.backwardShake = ·) ∧
    IfDeclared C.shakeImage (c.shakeImage = ·) ∧ IfDeclared C.schedule (fun p => p.fits c.schedule = true)

instance (C : ConditionsDeclaration) (c : DeclaredConditions) : Decidable (C.Fits c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Identity of an evaluation set: dataset and split names, and the identifiers
and labels of its examples in index order when they are available. -/
structure EvaluationIdentity where
  dataset : String
  split : String
  examples : Option (List String × List ℕ)
  deriving DecidableEq, Repr

/-- The example identifiers and labels of an evaluation set, in index order. -/
def evaluationExamples (s : EvaluationSet n classes) : List String × List ℕ :=
  (List.ofFn s.exampleId, List.ofFn fun i => (s.target i : ℕ))

/-- The evaluation set has the declared examples and labels, when declared. -/
def EvaluationIdentity.Fits (E : EvaluationIdentity) (s : EvaluationSet n classes) : Prop :=
  IfDeclared E.examples (evaluationExamples s = ·)

instance (E : EvaluationIdentity) (s : EvaluationSet n classes) : Decidable (E.Fits s) :=
  inferInstanceAs (Decidable (IfDeclared _ _))

/-- How a reported value aggregates repeated runs. -/
inductive SeedConvention where
  /-- the value of one run -/
  | single
  /-- the mean over runs with exactly these distinct seeds, in this order -/
  | mean (seeds : List ℕ)
  /-- the value of one run or the mean over several runs with distinct seeds;
  which of the two is not stated -/
  | unstated
  deriving DecidableEq, Repr

/-- The seeds of the supplied runs, in order, fit the convention. -/
def SeedConvention.Fits : SeedConvention → List ℕ → Prop
  | single, seeds => seeds.length = 1
  | mean declared, seeds => declared ≠ [] ∧ declared.Nodup ∧ seeds = declared
  | unstated, seeds => seeds ≠ [] ∧ seeds.Nodup

instance (S : SeedConvention) (seeds : List ℕ) : Decidable (S.Fits seeds) :=
  match S with
  | .single => inferInstanceAs (Decidable (_ = _))
  | .mean _ => inferInstanceAs (Decidable (_ ∧ _))
  | .unstated => inferInstanceAs (Decidable (_ ∧ _))

theorem SeedConvention.Fits.ne_nil {S : SeedConvention} {seeds : List ℕ} (h : S.Fits seeds) :
    seeds ≠ [] := by
  cases S with
  | single =>
      intro he
      have h' : seeds.length = 1 := h
      rw [he] at h'
      exact absurd h' (by decide)
  | mean declared =>
      obtain ⟨hne, -, rfl⟩ := h
      exact hne
  | unstated => exact (show seeds ≠ [] ∧ seeds.Nodup from h).1

/-- Measurement meaning of a reported or replicated value. -/
structure MeasurementMeaning where
  metric : ClassificationMetric
  unit : ReportedUnit
  method : Method
  conventions : Option (List CoefficientConvention)
  learningRates : CoordinateDeclaration
  decays : CoordinateDeclaration
  domain : CellDomain
  plan : PlanDeclaration
  conditions : ConditionsDeclaration
  evaluation : EvaluationIdentity
  seeds : SeedConvention
  deriving DecidableEq, Repr

namespace MeasurementMeaning

/-- The parts of a meaning shared by all runs fit the evaluation set, the design
and the grid: grid coordinate values, plan, declared conditions and examples. -/
def FitsSetting (μ : MeasurementMeaning) (s : EvaluationSet n classes) (unit : BudgetUnit)
    (design : Design unit k) (grid : ParameterGrid r d) : Prop :=
  μ.learningRates.Fits (List.ofFn grid.learningRate) ∧ μ.decays.Fits (List.ofFn grid.decay) ∧
    μ.plan.Fits unit design ∧ μ.conditions.Fits design.conditions ∧ μ.evaluation.Fits s

instance (μ : MeasurementMeaning) (s : EvaluationSet n classes) (unit : BudgetUnit)
    (design : Design unit k) (grid : ParameterGrid r d) :
    Decidable (μ.FitsSetting s unit design grid) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- One run's experiment carries the meaning's method and one of its admitted
conventions, when declared. -/
def FitsRun (μ : MeasurementMeaning) (e : Experiment s design grid) : Prop :=
  e.method = μ.method ∧ IfDeclared μ.conventions (e.coefficientConvention ∈ ·)

instance (μ : MeasurementMeaning) (e : Experiment s design grid) : Decidable (μ.FitsRun e) :=
  inferInstanceAs (Decidable (_ ∧ _))

end MeasurementMeaning

/-- An execution identifier within the designated collection, separate from its
seed. Neither field authenticates an execution or establishes independence.
When a collection represents actual trials, the observation premise must relate
these identifiers faithfully to those trials. -/
structure RunLabel where
  executionId : ℕ
  seed : ℕ
  deriving DecidableEq, Repr

/-- The prediction tables of a run's experiment: its ranked test predictions at
every cell and checkpoint, listed in index order (an injective encoding of the
tables). -/
def runTable (e : Experiment s design grid) : List (List (List (List (List ℕ)))) :=
  List.ofFn fun a => List.ofFn fun b => List.ofFn fun i =>
    List.ofFn fun ex => List.ofFn fun j => ((((e.curves a b).predictions i).rank ex j : Fin classes) : ℕ)

/-- No designated execution identifier is listed twice. Identical outcomes of
different designated executions are allowed and retain their multiplicity.
This checks identifiers, not their authenticity or statistical independence. -/
def RunsDistinct (runs : List (RunLabel × Experiment s design grid)) : Prop :=
  runs.Pairwise fun p q => p.1.executionId ≠ q.1.executionId

instance (runs : List (RunLabel × Experiment s design grid)) : Decidable (RunsDistinct runs) :=
  inferInstanceAs (Decidable (List.Pairwise _ _))

/-- Reusing an execution identifier is rejected even if the seeds or outcomes
differ. -/
theorem not_runsDistinct_repeated (id a b : ℕ) (e f : Experiment s design grid) :
    ¬ RunsDistinct [(⟨id, a⟩, e), (⟨id, b⟩, f)] := by
  simp [RunsDistinct]

/-- Distinct designated executions may have equal prediction tables. -/
theorem runsDistinct_equal_outcomes (id₁ id₂ a b : ℕ) (h : id₁ ≠ id₂)
    (e : Experiment s design grid) :
    RunsDistinct [(⟨id₁, a⟩, e), (⟨id₂, b⟩, e)] := by
  simp [RunsDistinct, h]

/-- The score of one cell: the unit times the mean over the runs, as computed by
`seedMean`, of the endpoint rate of the metric at the cell; zero for no runs. -/
def cellScore (metric : ClassificationMetric) (unit : ReportedUnit)
    (runs : List (RunLabel × Experiment s design grid)) (h : design.plan.eligible.Nonempty)
    (cell : Fin r × Fin d) : ℚ :=
  unit.scale * (seedMean (runs.map fun p => (p.2.surface h).rate metric cell.1 cell.2)).getD 0

/-- For a nonempty list of runs the cell score is the unit times the mean that
`seedMean` returns. -/
theorem cellScore_seedMean (metric : ClassificationMetric) (unit : ReportedUnit)
    {runs : List (RunLabel × Experiment s design grid)} (hr : runs ≠ [])
    (h : design.plan.eligible.Nonempty) (cell : Fin r × Fin d) :
    seedMean (runs.map fun p => (p.2.surface h).rate metric cell.1 cell.2) =
      some (cellScore metric unit runs h cell / unit.scale) := by
  have hs : unit.scale ≠ 0 := by cases unit <;> norm_num [ReportedUnit.scale]
  have hm : runs.map (fun p => (p.2.surface h).rate metric cell.1 cell.2) ≠ [] := by
    simpa using hr
  simp only [cellScore, seedMean, if_neg hm, Option.getD_some]
  rw [mul_div_cancel_left₀ _ hs]

/-- The cell score of one run is the unit times the run's endpoint rate. -/
theorem cellScore_single (metric : ClassificationMetric) (unit : ReportedUnit) (label : RunLabel)
    (e : Experiment s design grid) (h : design.plan.eligible.Nonempty) (cell : Fin r × Fin d) :
    cellScore metric unit [(label, e)] h cell = unit.scale * (e.surface h).rate metric cell.1 cell.2 := by
  simp [cellScore, seedMean]

namespace MeasurementMeaning

/-- Every selected endpoint of every run at every selected cell has the declared
endpoint budget, when declared. -/
def FitsEndpoints (μ : MeasurementMeaning) (runs : List (RunLabel × Experiment s design grid))
    (h : design.plan.eligible.Nonempty) : Prop :=
  IfDeclared μ.plan.endpointBudget fun b =>
    ∀ p ∈ runs, ∀ c ∈ μ.domain.cells grid, design.plan.budget (p.2.checkpoint h c.1 c.2) = b

instance (μ : MeasurementMeaning) (runs : List (RunLabel × Experiment s design grid))
    (h : design.plan.eligible.Nonempty) : Decidable (μ.FitsEndpoints runs h) :=
  inferInstanceAs (Decidable (IfDeclared _ _))

/-- Every check of the meaning that does not depend on the selected endpoints:
the seeds fit the seed convention and the execution identifiers are distinct, every
run fits, and the shared setting fits. -/
def Accepts (μ : MeasurementMeaning) (runs : List (RunLabel × Experiment s design grid)) : Prop :=
  (μ.seeds.Fits (runs.map fun p => p.1.seed) ∧ RunsDistinct runs) ∧ (∀ p ∈ runs, μ.FitsRun p.2) ∧
    μ.FitsSetting s unit design grid

instance (μ : MeasurementMeaning) (runs : List (RunLabel × Experiment s design grid)) :
    Decidable (μ.Accepts runs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The value that a meaning denotes for runs sharing one evaluation set, design
and grid: none unless the meaning accepts the runs, some checkpoint is eligible
and every selected endpoint has the declared budget; then the minimum of the cell
scores over the selected cells, none when the domain selects no cell. -/
def quantity (μ : MeasurementMeaning) (runs : List (RunLabel × Experiment s design grid)) : Option ℚ :=
  if μ.Accepts runs then
    if h : design.plan.eligible.Nonempty then
      if μ.FitsEndpoints runs h then
        minimumValue (μ.domain.cells grid) (cellScore μ.metric μ.unit runs h)
      else none
    else none
  else none

/-- Exactly what a defined quantity means: the checks hold and the value is the
score of a minimizing cell of the domain. -/
theorem quantity_eq_some_iff (μ : MeasurementMeaning) (runs : List (RunLabel × Experiment s design grid))
    (q : ℚ) :
    μ.quantity runs = some q ↔
      μ.Accepts runs ∧ ∃ h : design.plan.eligible.Nonempty, μ.FitsEndpoints runs h ∧
        ∃ c, IsMinimizer (μ.domain.cells grid) (cellScore μ.metric μ.unit runs h) c ∧
          cellScore μ.metric μ.unit runs h c = q := by
  unfold quantity
  by_cases ha : μ.Accepts runs
  · rw [if_pos ha]
    by_cases he : design.plan.eligible.Nonempty
    · rw [dif_pos he]
      by_cases hf : μ.FitsEndpoints runs he
      · rw [if_pos hf, minimumValue_eq_some_iff]
        constructor
        · rintro ⟨c, hc, hq⟩
          exact ⟨ha, he, hf, c, hc, hq⟩
        · rintro ⟨-, h0, -, c, hc, hq⟩
          exact ⟨c, hc, hq⟩
      · rw [if_neg hf]
        constructor
        · intro h
          cases h
        · rintro ⟨-, h', hf', -⟩
          exact absurd hf' hf
    · rw [dif_neg he]
      constructor
      · intro h
        cases h
      · rintro ⟨-, h', -⟩
        exact absurd h' he
  · rw [if_neg ha]
    constructor
    · intro h
      cases h
    · rintro ⟨h', -⟩
      exact absurd h' ha

/-- A defined quantity comes from runs the meaning accepts. -/
theorem accepts_of_quantity {μ : MeasurementMeaning} {runs : List (RunLabel × Experiment s design grid)}
    {q : ℚ} (h : μ.quantity runs = some q) : μ.Accepts runs :=
  ((quantity_eq_some_iff μ runs q).mp h).1

/-- A defined quantity is at most the score of every selected cell. -/
theorem quantity_le_cellScore {μ : MeasurementMeaning} {runs : List (RunLabel × Experiment s design grid)}
    {q : ℚ} (hq : μ.quantity runs = some q) (h : design.plan.eligible.Nonempty)
    {c : Fin r × Fin d} (hc : c ∈ μ.domain.cells grid) :
    q ≤ cellScore μ.metric μ.unit runs h c := by
  obtain ⟨-, h0, -, c', hm, rfl⟩ := (quantity_eq_some_iff μ runs q).mp hq
  exact hm.2 c hc

/-- A defined quantity is the score of some selected cell. -/
theorem quantity_attained {μ : MeasurementMeaning} {runs : List (RunLabel × Experiment s design grid)}
    {q : ℚ} (hq : μ.quantity runs = some q) :
    ∃ h : design.plan.eligible.Nonempty, ∃ c ∈ μ.domain.cells grid,
      cellScore μ.metric μ.unit runs h c = q := by
  obtain ⟨-, h, -, c, hm, hcq⟩ := (quantity_eq_some_iff μ runs q).mp hq
  exact ⟨h, c, hm.1, hcq⟩

/-- For a domain that fixes both coordinate values, a defined quantity is the
score of every selected cell. -/
theorem quantity_node {μ : MeasurementMeaning} {a x : ℚ}
    (hD : μ.domain = .both (.rateEq a) (.decayEq x)) {runs : List (RunLabel × Experiment s design grid)}
    {q : ℚ} (hq : μ.quantity runs = some q) (h : design.plan.eligible.Nonempty)
    {c : Fin r × Fin d} (hc : c ∈ μ.domain.cells grid) : cellScore μ.metric μ.unit runs h c = q := by
  obtain ⟨h0, c', hc', hq'⟩ := quantity_attained hq
  rw [hD] at hc hc'
  rw [CellDomain.node_subsingleton a x grid hc hc']
  exact hq'

/-! ### Rejection of incompatible runs -/

theorem quantity_eq_none_of_not_accepts {μ : MeasurementMeaning}
    {runs : List (RunLabel × Experiment s design grid)} (h : ¬ μ.Accepts runs) : μ.quantity runs = none := by
  simp [quantity, h]

/-- Runs whose seeds do not fit the seed convention have no quantity; in
particular one run never denotes a mean over two or more declared seeds. -/
theorem quantity_eq_none_of_seeds {μ : MeasurementMeaning}
    {runs : List (RunLabel × Experiment s design grid)} (h : ¬ μ.seeds.Fits (runs.map fun p => p.1.seed)) :
    μ.quantity runs = none :=
  quantity_eq_none_of_not_accepts fun ha => h ha.1.1

/-- Runs that repeat an execution identifier have no quantity, whatever their
seed labels or prediction tables. -/
theorem quantity_eq_none_of_repeated {μ : MeasurementMeaning}
    {runs : List (RunLabel × Experiment s design grid)} (h : ¬ RunsDistinct runs) : μ.quantity runs = none :=
  quantity_eq_none_of_not_accepts fun ha => h ha.1.2

theorem repeated_run_not_mean (μ : MeasurementMeaning) (id a b : ℕ)
    (e f : Experiment s design grid) :
    μ.quantity [(⟨id, a⟩, e), (⟨id, b⟩, f)] = none :=
  quantity_eq_none_of_repeated (not_runsDistinct_repeated id a b e f)

theorem single_run_not_mean {μ : MeasurementMeaning} {seeds : List ℕ}
    (hμ : μ.seeds = .mean seeds) (hlen : seeds.length ≠ 1) (label : RunLabel) (e : Experiment s design grid) :
    μ.quantity [(label, e)] = none := by
  apply quantity_eq_none_of_seeds
  rw [hμ]
  rintro ⟨-, -, hs⟩
  apply hlen
  rw [← hs]
  rfl

/-- A run with another method, or with a coefficient convention that the meaning
does not admit, gives no quantity. -/
theorem quantity_eq_none_of_run {μ : MeasurementMeaning}
    {runs : List (RunLabel × Experiment s design grid)} {p : RunLabel × Experiment s design grid} (hp : p ∈ runs)
    (h : ¬ μ.FitsRun p.2) : μ.quantity runs = none :=
  quantity_eq_none_of_not_accepts fun ha => h (ha.2.1 p hp)

/-- Runs over a grid, design, set of conditions or evaluation set that does not
fit the meaning give no quantity. -/
theorem quantity_eq_none_of_setting {μ : MeasurementMeaning}
    {runs : List (RunLabel × Experiment s design grid)} (h : ¬ μ.FitsSetting s unit design grid) :
    μ.quantity runs = none :=
  quantity_eq_none_of_not_accepts fun ha => h ha.2.2

/-- A selected endpoint with another budget than the declared one gives no
quantity. -/
theorem quantity_eq_none_of_endpoints {μ : MeasurementMeaning}
    {runs : List (RunLabel × Experiment s design grid)} (h : ∀ he, ¬ μ.FitsEndpoints runs he) :
    μ.quantity runs = none := by
  cases hq : μ.quantity runs with
  | none => rfl
  | some q =>
      obtain ⟨-, he, hf, -⟩ := (quantity_eq_some_iff μ runs q).mp hq
      exact absurd hf (h he)

/-- A domain that selects no cell of the grid gives no quantity. -/
theorem quantity_eq_none_of_empty {μ : MeasurementMeaning}
    {runs : List (RunLabel × Experiment s design grid)} (h : μ.domain.cells grid = ∅) :
    μ.quantity runs = none := by
  cases hq : μ.quantity runs with
  | none => rfl
  | some q =>
      obtain ⟨h0, c, hc, -⟩ := quantity_attained hq
      rw [h] at hc
      simp at hc

end MeasurementMeaning

/-! ## The reported route -/

/-- A paper-reported observation. -/
structure ReportedObservation where
  location : PaperLocation
  meaning : MeasurementMeaning
  reading : Reading

/-- Reported-observation premise: the quantity that the observation's meaning
denotes for the designated runs is defined and admitted by the reading. -/
def ReportedHolds (obs : ReportedObservation) (runs : List (RunLabel × Experiment s design grid)) : Prop :=
  ∃ q, obs.meaning.quantity runs = some q ∧ obs.reading.Admits q

/-- Runs sharing one evaluation set, design and grid, with these types bundled:
the designated object of a reported observation. -/
structure DesignatedRuns where
  {examples : ℕ}
  {classes : ℕ}
  {checkpoints : ℕ}
  {rates : ℕ}
  {decays : ℕ}
  {unit : BudgetUnit}
  {evaluation : EvaluationSet examples classes}
  {design : Design unit checkpoints}
  {grid : ParameterGrid rates decays}
  runs : List (RunLabel × Experiment evaluation design grid)

/-- Runs that the meaning does not accept never satisfy the premise, whatever
the reading. -/
theorem not_reportedHolds_of_quantity {obs : ReportedObservation}
    {runs : List (RunLabel × Experiment s design grid)} (h : obs.meaning.quantity runs = none) :
    ¬ ReportedHolds obs runs := by
  rintro ⟨q, hq, -⟩
  rw [h] at hq
  cases hq

/-- Runs that satisfy the premise of one meaning and are rejected by another
are designated for the first and not for the second. -/
theorem reportedHolds_accepts {obs : ReportedObservation}
    {runs : List (RunLabel × Experiment s design grid)} (h : ReportedHolds obs runs) :
    obs.meaning.Accepts runs := by
  obtain ⟨q, hq, -⟩ := h
  exact MeasurementMeaning.accepts_of_quantity hq

/-- Two readings determine the strict order of every pair of admitted values
exactly when their intervals are separated. -/
theorem readings_order_iff (ra rb : Reading) (ha : ra.lower ≤ ra.upper) (hb : rb.lower ≤ rb.upper) :
    (∀ qa qb, ra.Admits qa → rb.Admits qb → qa < qb) ↔ ra.upper < rb.lower := by
  constructor
  · intro h
    exact h ra.upper rb.lower ⟨ha, le_rfl⟩ ⟨le_rfl, hb⟩
  · intro h qa qb hqa hqb
    exact lt_of_le_of_lt hqa.2 (lt_of_lt_of_le h hqb.1)

/-- When neither interval lies strictly below the other, the readings determine
neither order: admitted values exist in both orders or equal. -/
theorem readings_order_undetermined (ra rb : Reading) (ha : ra.lower ≤ ra.upper)
    (hb : rb.lower ≤ rb.upper) (hab : ¬ ra.upper < rb.lower) (hba : ¬ rb.upper < ra.lower) :
    (∃ qa qb, ra.Admits qa ∧ rb.Admits qb ∧ qb ≤ qa) ∧
      (∃ qa qb, ra.Admits qa ∧ rb.Admits qb ∧ qa ≤ qb) := by
  refine ⟨⟨ra.upper, rb.lower, ⟨ha, le_rfl⟩, ⟨le_rfl, hb⟩, not_lt.mp hab⟩,
    ⟨ra.lower, rb.upper, ⟨le_rfl, ha⟩, ⟨hb, le_rfl⟩, not_lt.mp hba⟩⟩

/-- Overlapping readings determine neither strict order. -/
theorem readings_order_not_determined (ra rb : Reading) (ha : ra.lower ≤ ra.upper)
    (hb : rb.lower ≤ rb.upper) (hab : ¬ ra.upper < rb.lower) (hba : ¬ rb.upper < ra.lower) :
    ¬ (∀ qa qb, ra.Admits qa → rb.Admits qb → qa < qb) ∧
      ¬ (∀ qa qb, ra.Admits qa → rb.Admits qb → qb < qa) := by
  constructor
  · intro h
    exact hab ((readings_order_iff ra rb ha hb).mp h)
  · intro h
    exact hba (h ra.lower rb.upper ⟨le_rfl, ha⟩ ⟨hb, le_rfl⟩)

/-- When each interval reaches strictly beyond the other's lower end, admitted
values exist in both strict orders. -/
theorem readings_both_strict_orders (ra rb : Reading) (ha : ra.lower ≤ ra.upper)
    (hb : rb.lower ≤ rb.upper) (h1 : ra.lower < rb.upper) (h2 : rb.lower < ra.upper) :
    (∃ qa qb, ra.Admits qa ∧ rb.Admits qb ∧ qa < qb) ∧
      (∃ qa qb, ra.Admits qa ∧ rb.Admits qb ∧ qb < qa) :=
  ⟨⟨ra.lower, rb.upper, ⟨le_rfl, ha⟩, ⟨hb, le_rfl⟩, h1⟩,
    ⟨ra.upper, rb.lower, ⟨ha, le_rfl⟩, ⟨le_rfl, hb⟩, h2⟩⟩

/-- Two readings determine the reversed strict order exactly when the second
interval lies strictly below the first. -/
theorem readings_order_iff' (ra rb : Reading) (ha : ra.lower ≤ ra.upper) (hb : rb.lower ≤ rb.upper) :
    (∀ qa qb, ra.Admits qa → rb.Admits qb → qb < qa) ↔ rb.upper < ra.lower := by
  constructor
  · intro h
    exact h ra.lower rb.upper ⟨le_rfl, ha⟩ ⟨hb, le_rfl⟩
  · intro h qa qb hqa hqb
    exact lt_of_le_of_lt hqb.2 (lt_of_lt_of_le h hqa.1)

/-- What two readings determine about the order of the values they admit. -/
inductive OrderStatus where
  /-- every admitted first value is below every admitted second value -/
  | below
  /-- every admitted first value is above every admitted second value -/
  | above
  /-- neither strict order is determined -/
  | undetermined
  deriving DecidableEq, Repr

/-- Classification of two readings by their intervals. -/
def orderStatus (ra rb : Reading) : OrderStatus :=
  if ra.upper < rb.lower then .below else if rb.upper < ra.lower then .above else .undetermined

theorem orderStatus_below_iff (ra rb : Reading) (ha : ra.lower ≤ ra.upper)
    (hb : rb.lower ≤ rb.upper) :
    orderStatus ra rb = .below ↔ ∀ qa qb, ra.Admits qa → rb.Admits qb → qa < qb := by
  rw [readings_order_iff ra rb ha hb]
  unfold orderStatus
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => absurd h h1⟩
  · exact ⟨fun h => (by cases h), fun h => absurd h h1⟩

theorem orderStatus_above_iff (ra rb : Reading) (ha : ra.lower ≤ ra.upper)
    (hb : rb.lower ≤ rb.upper) :
    orderStatus ra rb = .above ↔ ∀ qa qb, ra.Admits qa → rb.Admits qb → qb < qa := by
  rw [readings_order_iff' ra rb ha hb]
  unfold orderStatus
  split_ifs with h1 h2
  · constructor
    · intro h
      cases h
    · intro h2'
      exact absurd (lt_of_le_of_lt (le_trans ha (le_of_lt h1)) (lt_of_le_of_lt hb h2'))
        (lt_irrefl _)
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => absurd h h2⟩

theorem orderStatus_undetermined_iff (ra rb : Reading) (ha : ra.lower ≤ ra.upper)
    (hb : rb.lower ≤ rb.upper) :
    orderStatus ra rb = .undetermined ↔
      ¬ (∀ qa qb, ra.Admits qa → rb.Admits qb → qa < qb) ∧
        ¬ (∀ qa qb, ra.Admits qa → rb.Admits qb → qb < qa) := by
  rw [readings_order_iff ra rb ha hb, readings_order_iff' ra rb ha hb]
  unfold orderStatus
  split_ifs with h1 h2
  · exact ⟨fun h => (by cases h), fun h => absurd h1 h.1⟩
  · exact ⟨fun h => (by cases h), fun h => absurd h2 h.2⟩
  · exact ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩

/-- `orderStatus` is exactly what the readings determine, for every pair of
readings (every reading is well formed). -/
theorem orderStatus_undetermined_iff' (ra rb : Reading) :
    orderStatus ra rb = .undetermined ↔
      ¬ (∀ qa qb, ra.Admits qa → rb.Admits qb → qa < qb) ∧
        ¬ (∀ qa qb, ra.Admits qa → rb.Admits qb → qb < qa) :=
  orderStatus_undetermined_iff ra rb ra.lower_le_upper rb.lower_le_upper

/-- Two meanings denote quantities whose order is meaningful: the same metric,
unit, budget unit, horizon declaration, endpoint rule declaration, endpoint
budget declaration and evaluation identity. Method, convention, grid, domain,
conditions and seed convention may differ. -/
def MeasurementMeaning.Comparable (μ ν : MeasurementMeaning) : Prop :=
  μ.metric = ν.metric ∧ μ.unit = ν.unit ∧ μ.plan.unit = ν.plan.unit ∧
    μ.plan.horizon = ν.plan.horizon ∧ μ.plan.rule = ν.plan.rule ∧
    μ.plan.endpointBudget = ν.plan.endpointBudget ∧ μ.evaluation = ν.evaluation

instance (μ ν : MeasurementMeaning) : Decidable (μ.Comparable ν) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {k' r' d' n' classes' : ℕ} {unit' : BudgetUnit} {s' : EvaluationSet n' classes'}
  {design' : Design unit' k'} {grid' : ParameterGrid r' d'}

/-- Separated readings of two observations, with the premise for both designated
runs, give the strict order of their quantities. The comparability hypothesis is
not used by the proof; it restricts the statement to quantities whose order is
meaningful. -/
theorem reported_lt_of_separated {oa ob : ReportedObservation}
    {ra : List (RunLabel × Experiment s design grid)} {rb : List (RunLabel × Experiment s' design' grid')}
    (_hc : oa.meaning.Comparable ob.meaning) (ha : ReportedHolds oa ra) (hb : ReportedHolds ob rb)
    (hsep : oa.reading.upper < ob.reading.lower) :
    ∃ qa qb, oa.meaning.quantity ra = some qa ∧ ob.meaning.quantity rb = some qb ∧ qa < qb := by
  obtain ⟨qa, hqa, hra⟩ := ha
  obtain ⟨qb, hqb, hrb⟩ := hb
  exact ⟨qa, qb, hqa, hqb, lt_of_le_of_lt hra.2 (lt_of_lt_of_le hsep hrb.1)⟩

/-- A `below` classification of the readings of two observations, with the
premise for both designated runs, orders their quantities. -/
theorem reported_lt_of_status {oa ob : ReportedObservation}
    {ra : List (RunLabel × Experiment s design grid)} {rb : List (RunLabel × Experiment s' design' grid')}
    (ha : ReportedHolds oa ra) (hb : ReportedHolds ob rb)
    (hs : orderStatus oa.reading ob.reading = .below) :
    ∃ qa qb, oa.meaning.quantity ra = some qa ∧ ob.meaning.quantity rb = some qb ∧ qa < qb := by
  obtain ⟨qa, hqa, hra⟩ := ha
  obtain ⟨qb, hqb, hrb⟩ := hb
  exact ⟨qa, qb, hqa, hqb, (orderStatus_below_iff _ _ oa.reading.lower_le_upper
    ob.reading.lower_le_upper).mp hs qa qb hra hrb⟩

/-! ## The replication route and the comparison relation -/

/-- A replicated value with its meaning. -/
structure ReplicatedQuantity where
  meaning : MeasurementMeaning
  value : ℚ
  deriving DecidableEq, Repr

/-- The replicated value of a meaning for runs whose experiments are built from
replicated observations. -/
def replicatedOf (μ : MeasurementMeaning) (runs : List (RunLabel × Experiment s design grid)) :
    Option ReplicatedQuantity :=
  (μ.quantity runs).map fun v => ⟨μ, v⟩

/-- The replicated value is defined exactly when the meaning's quantity is, so
the replication route rejects every incompatible run, grid, design, set of
conditions, evaluation set and seed convention that `quantity` rejects. -/
theorem replicatedOf_eq_none_iff (μ : MeasurementMeaning) (runs : List (RunLabel × Experiment s design grid)) :
    replicatedOf μ runs = none ↔ μ.quantity runs = none := by
  simp [replicatedOf]

/-- A tolerance for comparing a replicated value with a reading, recorded with
its justification. -/
structure Tolerance where
  bound : ℚ
  nonneg : 0 ≤ bound
  justification : String

/-- A replicated coordinate declaration refines a reported one: the replication
declares the exact values, and they are the reported values, as many as the
reported count, or any values when the reported declaration is unstated. -/
def CoordinateDeclaration.Refines : CoordinateDeclaration → CoordinateDeclaration → Prop
  | .values ws, .values vs => ws.length = vs.length ∧ (∀ w ∈ ws, w ∈ vs) ∧ ∀ v ∈ vs, v ∈ ws
  | .values ws, .count c => ws.length = c
  | .values _, .unstated => True
  | .count _, _ => False
  | .unstated, _ => False

instance (rep obs : CoordinateDeclaration) : Decidable (rep.Refines obs) :=
  match rep, obs with
  | .values _, .values _ => inferInstanceAs (Decidable (_ ∧ _))
  | .values _, .count _ => inferInstanceAs (Decidable (_ = _))
  | .values _, .unstated => isTrue trivial
  | .count _, obs => isFalse fun h => by cases obs <;> exact h
  | .unstated, obs => isFalse fun h => by cases obs <;> exact h

/-- A replicated seed convention is compatible with a reported one: the same
convention, or, for an unstated reported convention, one run or a mean over a
nonempty list of seeds. A replicated value never has an unstated convention. -/
def SeedConvention.Admits : SeedConvention → SeedConvention → Prop
  | .single, .single => True
  | .mean seeds, .mean seeds' => seeds' = seeds
  | .unstated, .single => True
  | .unstated, .mean seeds' => seeds' ≠ []
  | _, _ => False

instance (obs rep : SeedConvention) : Decidable (obs.Admits rep) :=
  match obs, rep with
  | .single, .single => isTrue trivial
  | .single, .mean _ => isFalse id
  | .single, .unstated => isFalse id
  | .mean _, .single => isFalse id
  | .mean _, .mean _ => inferInstanceAs (Decidable (_ = _))
  | .mean _, .unstated => isFalse id
  | .unstated, .single => isTrue trivial
  | .unstated, .mean _ => inferInstanceAs (Decidable (_ ≠ _))
  | .unstated, .unstated => isFalse id

/-- A replicated meaning admits exactly one convention, and it is one of the
reported admitted conventions when those are declared. -/
def ConventionsRefine : Option (List CoefficientConvention) → Option (List CoefficientConvention) → Prop
  | some [c], obs => IfDeclared obs (c ∈ ·)
  | _, _ => False

instance (rep obs : Option (List CoefficientConvention)) : Decidable (ConventionsRefine rep obs) :=
  match rep with
  | some [_] => inferInstanceAs (Decidable (IfDeclared _ _))
  | none => isFalse id
  | some [] => isFalse id
  | some (_ :: _ :: _) => isFalse id

/-- A declared reported part is declared identically by the replication, and the
replication declares it. -/
def RefinesDeclared {α : Type*} (rep obs : Option α) : Prop :=
  rep.isSome = true ∧ IfDeclared obs (fun v => rep = some v)

instance {α : Type*} [DecidableEq α] (rep obs : Option α) : Decidable (RefinesDeclared rep obs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The replicated plan declares everything and agrees with every declared
reported part. -/
def PlanDeclaration.Refines (rep obs : PlanDeclaration) : Prop :=
  rep.unit = obs.unit ∧ RefinesDeclared rep.horizon obs.horizon ∧ RefinesDeclared rep.rule obs.rule ∧
    RefinesDeclared rep.budgets obs.budgets ∧ RefinesDeclared rep.eligible obs.eligible ∧
    RefinesDeclared rep.endpointBudget obs.endpointBudget

instance (rep obs : PlanDeclaration) : Decidable (rep.Refines obs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The replicated conditions declare every field and agree with every declared
reported field. -/
def ConditionsDeclaration.Refines (rep obs : ConditionsDeclaration) : Prop :=
  RefinesDeclared rep.depth obs.depth ∧ RefinesDeclared rep.residualBranches obs.residualBranches ∧
    RefinesDeclared rep.firstBlockWidth obs.firstBlockWidth ∧
    RefinesDeclared rep.trainingExamples obs.trainingExamples ∧
    RefinesDeclared rep.batchSize obs.batchSize ∧
    RefinesDeclared rep.evaluationCrops obs.evaluationCrops ∧
    RefinesDeclared rep.forwardShake obs.forwardShake ∧
    RefinesDeclared rep.backwardShake obs.backwardShake ∧
    RefinesDeclared rep.shakeImage obs.shakeImage ∧ RefinesDeclared rep.schedule obs.schedule

instance (rep obs : ConditionsDeclaration) : Decidable (rep.Refines obs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The replicated evaluation identity names the same dataset and split, lists
its examples, and lists the reported examples when those are declared. -/
def EvaluationIdentity.Refines (rep obs : EvaluationIdentity) : Prop :=
  rep.dataset = obs.dataset ∧ rep.split = obs.split ∧ RefinesDeclared rep.examples obs.examples

instance (rep obs : EvaluationIdentity) : Decidable (rep.Refines obs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A replicated meaning refines a reported one: the same metric, unit, method
and domain; one convention, admitted by the reported meaning when it declares
admitted conventions; every declared part of the grid, plan, conditions and
evaluation identity, declared identically by the replication, which declares
all of them; compatible seed conventions. -/
def MeasurementMeaning.Refines (rep obs : MeasurementMeaning) : Prop :=
  rep.metric = obs.metric ∧ rep.unit = obs.unit ∧ rep.method = obs.method ∧
    ConventionsRefine rep.conventions obs.conventions ∧ rep.learningRates.Refines obs.learningRates ∧
    rep.decays.Refines obs.decays ∧ rep.domain = obs.domain ∧ rep.plan.Refines obs.plan ∧
    rep.conditions.Refines obs.conditions ∧ rep.evaluation.Refines obs.evaluation ∧
    obs.seeds.Admits rep.seeds

instance (rep obs : MeasurementMeaning) : Decidable (rep.Refines obs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Comparison relation between a reading and a replicated value: the
replicated meaning refines the reported one and the value lies within the
recorded tolerance of the reading's interval. -/
def Agrees (obs : ReportedObservation) (rep : ReplicatedQuantity) (tolerance : Tolerance) : Prop :=
  rep.meaning.Refines obs.meaning ∧ obs.reading.lower - tolerance.bound ≤ rep.value ∧
    rep.value ≤ obs.reading.upper + tolerance.bound

instance (obs : ReportedObservation) (rep : ReplicatedQuantity) (tolerance : Tolerance) :
    Decidable (Agrees obs rep tolerance) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A replicated value whose meaning does not refine the reported meaning never
agrees, whatever the tolerance. -/
theorem not_agrees_of_not_refines {obs : ReportedObservation} {rep : ReplicatedQuantity}
    (h : ¬ rep.meaning.Refines obs.meaning) (tolerance : Tolerance) : ¬ Agrees obs rep tolerance :=
  fun ha => h ha.1

/-- Another metric, unit, method or domain, a replicated value without listed
examples, or an incompatible seed convention is never in agreement, whatever the
tolerance. -/
theorem not_agrees_of_conventions {obs : ReportedObservation} {rep : ReplicatedQuantity}
    (h : rep.meaning.metric ≠ obs.meaning.metric ∨ rep.meaning.unit ≠ obs.meaning.unit ∨
      rep.meaning.method ≠ obs.meaning.method ∨ rep.meaning.domain ≠ obs.meaning.domain ∨
      rep.meaning.evaluation.examples = none ∨ ¬ obs.meaning.seeds.Admits rep.meaning.seeds)
    (tolerance : Tolerance) : ¬ Agrees obs rep tolerance := by
  rintro ⟨⟨hm, hu, hme, -, -, -, hd, -, -, ⟨-, -, he, -⟩, hs⟩, -, -⟩
  rcases h with h | h | h | h | h | h
  · exact h hm
  · exact h hu
  · exact h hme
  · exact h hd
  · simp [h] at he
  · exact h hs

/-- A replicated value never agrees with a reported value that declares a
horizon, endpoint rule, checkpoint budgets or endpoint budget which the
replicated meaning does not declare identically, whatever the tolerance. -/
theorem not_agrees_of_plan {obs : ReportedObservation} {rep : ReplicatedQuantity}
    (h : (∃ v, obs.meaning.plan.horizon = some v ∧ rep.meaning.plan.horizon ≠ some v) ∨
      (∃ v, obs.meaning.plan.rule = some v ∧ rep.meaning.plan.rule ≠ some v) ∨
      (∃ v, obs.meaning.plan.budgets = some v ∧ rep.meaning.plan.budgets ≠ some v) ∨
      (∃ v, obs.meaning.plan.endpointBudget = some v ∧ rep.meaning.plan.endpointBudget ≠ some v))
    (tolerance : Tolerance) : ¬ Agrees obs rep tolerance := by
  rintro ⟨⟨-, -, -, -, -, -, -, ⟨-, ⟨-, hh⟩, ⟨-, hr⟩, ⟨-, hb⟩, -, ⟨-, he⟩⟩, -⟩, -, -⟩
  rcases h with ⟨v, ho, hn⟩ | ⟨v, ho, hn⟩ | ⟨v, ho, hn⟩ | ⟨v, ho, hn⟩
  · exact hn (hh v ho)
  · exact hn (hr v ho)
  · exact hn (hb v ho)
  · exact hn (he v ho)

/-- With the reported-observation premise, agreement bounds the difference
between the historical and the replicated quantity by the interval width plus
the tolerance. -/
theorem agrees_bound {obs : ReportedObservation} {q : ℚ} (hq : obs.reading.Admits q)
    {rep : ReplicatedQuantity} {tolerance : Tolerance} (ha : Agrees obs rep tolerance) :
    |q - rep.value| ≤ (obs.reading.upper - obs.reading.lower) + tolerance.bound := by
  obtain ⟨_, hl, hu⟩ := ha
  rw [abs_le]
  constructor <;> linarith [hq.1, hq.2]

/-- Agreement does not identify the historical quantity: when the reading's
interval has positive width, for every replicated value the reading admits a
different value. -/
theorem agreement_leaves_history_open {obs : ReportedObservation}
    (hw : obs.reading.lower < obs.reading.upper) (v : ℚ) : ∃ q, obs.reading.Admits q ∧ q ≠ v := by
  by_cases h : v = obs.reading.lower
  · refine ⟨obs.reading.upper, ⟨hw.le, le_rfl⟩, ?_⟩
    rw [h]
    exact ne_of_gt hw
  · exact ⟨obs.reading.lower, ⟨le_rfl, hw.le⟩, fun e => h e.symm⟩

/-- A replicated value computed from runs is compared with the reading through
its own meaning: it agrees exactly when that meaning refines the reported
meaning and the value lies within the tolerance. -/
theorem agrees_replicatedOf {obs : ReportedObservation} {μ : MeasurementMeaning}
    {runs : List (RunLabel × Experiment s design grid)} {rep : ReplicatedQuantity}
    (h : replicatedOf μ runs = some rep) (tolerance : Tolerance) :
    rep.meaning = μ ∧ μ.quantity runs = some rep.value ∧
      (Agrees obs rep tolerance ↔ μ.Refines obs.meaning ∧
        obs.reading.lower - tolerance.bound ≤ rep.value ∧
          rep.value ≤ obs.reading.upper + tolerance.bound) := by
  simp only [replicatedOf, Option.map_eq_some_iff] at h
  obtain ⟨v, hv, rfl⟩ := h
  exact ⟨rfl, hv, Iff.rfl⟩

end AdamW.Execution
