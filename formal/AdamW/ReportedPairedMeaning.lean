import AdamW.ReportedPaired
import AdamW.ReportedPairedDisplayed

/-!
Measurement functions, declared settings and computed selection for paired readings.
The two existing reported interfaces are retained. A common function supplies loss
meaning; equal descriptive strings do not. Supplied constituents are aggregated by
computation. Direct reported aggregates can instead be arguments of an explicitly
specified measurement function, without inventing constituent records.

Displayed interpolation and measured checkpoints remain different objects. The
extra centre-to-record interpretation below is a conditional input, not a recovery
of historical records or a derivation of the paper's unstated plotting procedure.
-/

namespace AdamW.ReportedPairedMeaning

open AdamW.Execution

/-- The record type includes whatever inputs the two functions consume: for
example a training trajectory and a final evaluation, or a reported aggregate.
Metric and unit declarations do not prove that the functions implement them. -/
structure Measurement (Record Value : Type*) where
  loss : Record → Value
  error : Record → Value
  errorMetric : ClassificationMetric
  errorUnit : ReportedUnit

/-- Method and configuration remain attached to the selected quantity. -/
abbrev Setting (Configuration : Type*) := ExperimentDesign.Method × Configuration

/-- Existing same-observation records, with their complete valid batch list. -/
abbrev ValidCheckpoint (n classes : ℕ) :=
  {r : MatchedLoss.CheckpointObservation n classes // MatchedLoss.validBatches r.batches}

/-- The loss is the existing example-weighted trajectory aggregate. The error
is computed from the paired predictions on the specified evaluation set. -/
def checkpointMeasurement {n classes : ℕ} (evaluation : EvaluationSet n classes)
    (metric : ClassificationMetric) (unit : ReportedUnit) :
    Measurement (ValidCheckpoint n classes) ℚ where
  loss := fun r => MatchedLoss.weightedTotal r.val.batches /
    (MatchedLoss.totalExamples r.val.batches : ℚ)
  error := fun r => unit.scale * (checkedCounts evaluation r.val.predictions).rate metric
  errorMetric := metric
  errorUnit := unit

theorem checkpoint_loss_is_mean {n classes : ℕ} (evaluation : EvaluationSet n classes)
    (metric : ClassificationMetric) (unit : ReportedUnit) (r : ValidCheckpoint n classes) :
    MatchedLoss.meanLoss r.val.batches =
      some ((checkpointMeasurement evaluation metric unit).loss r) :=
  (MatchedLoss.meanLoss_eq_some_iff _ _).mpr ⟨r.property, rfl⟩

/-- An ordered nonempty list with explicit positive integer weights. Repeated
values retain their multiplicity. The weights' scientific interpretation remains
part of the declared protocol; weights one give an ordinary mean across records. -/
structure WeightedSample (Record : Type*) where
  entries : List (ℕ × Record)
  nonempty : entries ≠ []
  positive : ∀ e ∈ entries, 0 < e.1

def WeightedSample.batches {Record : Type*} (sample : WeightedSample Record)
    (value : Record → ℚ) : List MatchedLoss.BatchLoss :=
  sample.entries.map fun e => ⟨e.1, value e.2⟩

theorem WeightedSample.valid {Record : Type*} (sample : WeightedSample Record)
    (value : Record → ℚ) : MatchedLoss.validBatches (sample.batches value) := by
  constructor
  · simpa [WeightedSample.batches] using sample.nonempty
  · intro b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    exact sample.positive e he

def WeightedSample.mean {Record : Type*} (sample : WeightedSample Record)
    (value : Record → ℚ) : ℚ :=
  MatchedLoss.weightedTotal (sample.batches value) /
    (MatchedLoss.totalExamples (sample.batches value) : ℚ)

theorem WeightedSample.mean_computed {Record : Type*} (sample : WeightedSample Record)
    (value : Record → ℚ) :
    MatchedLoss.meanLoss (sample.batches value) = some (sample.mean value) :=
  (MatchedLoss.meanLoss_eq_some_iff _ _).mpr ⟨sample.valid value, rfl⟩

theorem WeightedSample.mean_bounds {Record : Type*} (sample : WeightedSample Record)
    (value : Record → ℚ) (lower upper : ℚ)
    (bounds : ∀ e ∈ sample.entries, lower ≤ value e.2 ∧ value e.2 ≤ upper) :
    lower ≤ sample.mean value ∧ sample.mean value ≤ upper := by
  apply MatchedLoss.meanLoss_bounds lower upper (sample.mean_computed value)
  intro b hb
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
  exact bounds e he

theorem WeightedSample.mean_congr {Record : Type*} (sample : WeightedSample Record)
    (f g : Record → ℚ) (same : ∀ e ∈ sample.entries, f e.2 = g e.2) :
    sample.mean f = sample.mean g := by
  have batches : sample.batches f = sample.batches g := by
    unfold WeightedSample.batches
    apply List.map_congr_left
    intro e he
    simp only [same e he]
  simp only [WeightedSample.mean, batches]

/-- Both coordinates use the same full list and the same weights. This does
not assert that a plotted mark used this particular aggregation rule. -/
def aggregateMeasurement {Record : Type*} (m : Measurement Record ℚ) :
    Measurement (WeightedSample Record) ℚ where
  loss := fun sample => sample.mean m.loss
  error := fun sample => sample.mean m.error
  errorMetric := m.errorMetric
  errorUnit := m.errorUnit

theorem aggregate_computed {Record : Type*} (m : Measurement Record ℚ)
    (sample : WeightedSample Record) :
    MatchedLoss.meanLoss (sample.batches m.loss) =
        some ((aggregateMeasurement m).loss sample) ∧
      MatchedLoss.meanLoss (sample.batches m.error) =
        some ((aggregateMeasurement m).error sample) :=
  ⟨sample.mean_computed m.loss, sample.mean_computed m.error⟩

/-- The same example-loss function, evaluated at each recorded parameter
state. Weights and examples are retained by the sample. -/
def trajectoryLoss {State Example : Type*} (loss : State → Example → ℚ)
    (sample : WeightedSample (State × Example)) : ℚ :=
  sample.mean (fun observation => loss observation.1 observation.2)

/-- Reevaluation at one final state, on exactly the same weighted examples.
This is a different function from the trajectory measurement even when the
criterion and sample agree. Dataset coverage is a separate interpretation. -/
def finalModelRisk {State Example : Type*} (loss : State → Example → ℚ)
    (finalState : State) (sample : WeightedSample (State × Example)) : ℚ :=
  sample.mean (fun observation => loss finalState observation.2)

theorem trajectory_eq_final_risk_of_pointwise_agreement {State Example : Type*}
    (loss : State → Example → ℚ) (finalState : State)
    (sample : WeightedSample (State × Example))
    (same : ∀ e ∈ sample.entries, loss e.2.1 e.2.2 = loss finalState e.2.2) :
    trajectoryLoss loss sample = finalModelRisk loss finalState sample :=
  sample.mean_congr _ _ same

/-- Approximate reinterpretation consumes both individual discrepancies. It
does not preserve an additive tolerance unchanged without further information. -/
theorem loss_tolerance_transfer (b c finalB finalC tolerance discrepancyB discrepancyC : ℚ)
    (matched : |c - b| ≤ tolerance)
    (baseline : |finalB - b| ≤ discrepancyB)
    (candidate : |finalC - c| ≤ discrepancyC) :
    |finalC - finalB| ≤ discrepancyC + tolerance + discrepancyB := by
  obtain ⟨hml, hmu⟩ := abs_le.mp matched
  obtain ⟨hbl, hbu⟩ := abs_le.mp baseline
  obtain ⟨hcl, hcu⟩ := abs_le.mp candidate
  apply abs_le.mpr
  constructor <;> linarith

/-- When aggregating records of one setting, membership is checked on every
constituent. A setting label attached only to an aggregate cannot supply this. -/
structure SettingSample {Record Configuration : Type*}
    (settingOf : Record → Setting Configuration) where
  setting : Setting Configuration
  sample : WeightedSample Record
  atSetting : ∀ e ∈ sample.entries, settingOf e.2 = setting

def settingSampleMeasurement {Record Configuration : Type*}
    (m : Measurement Record ℚ) (settingOf : Record → Setting Configuration) :
    Measurement (SettingSample settingOf) ℚ where
  loss := fun input => input.sample.mean m.loss
  error := fun input => input.sample.mean m.error
  errorMetric := m.errorMetric
  errorUnit := m.errorUnit

theorem setting_sample_computed {Record Configuration : Type*}
    (m : Measurement Record ℚ) {settingOf : Record → Setting Configuration}
    (input : SettingSample settingOf) :
    (∀ e ∈ input.sample.entries, settingOf e.2 = input.setting) ∧
    MatchedLoss.meanLoss (input.sample.batches m.loss) =
      some ((settingSampleMeasurement m settingOf).loss input) ∧
    MatchedLoss.meanLoss (input.sample.batches m.error) =
      some ((settingSampleMeasurement m settingOf).error input) :=
  ⟨input.atSetting, input.sample.mean_computed m.loss, input.sample.mean_computed m.error⟩

/-- A declared selected series has one specified setting and retains every
reading index. There is deliberately no assertion of optimality. `Record` may
denote individual checkpoints or explicitly defined aggregates; it must not be
silently changed between the two interpretations. -/
structure DeclaredSelection {Record Configuration : Type*}
    (m : Measurement Record ℚ) (settingOf : Record → Setting Configuration)
    (series : ReportedPaired.Series) where
  setting : Setting Configuration
  item : ReportedPaired.Index series → Record
  atSetting : ∀ i, settingOf (item i) = setting
  metric : series.metadata.errorMetric = m.errorMetric
  unit : series.metadata.errorUnit = m.errorUnit
  admitted : ∀ i,
    (series.reading i).loss.Admits (m.loss (item i)) ∧
    (series.reading i).error.Admits (m.error (item i))

def DeclaredSelection.exact {Record Configuration : Type*}
    {m : Measurement Record ℚ} {settingOf : Record → Setting Configuration}
    {series : ReportedPaired.Series} (meaning : DeclaredSelection m settingOf series) :
    ReportedPaired.ExactValues series where
  loss := fun i => m.loss (meaning.item i)
  error := fun i => m.error (meaning.item i)
  admitted := meaning.admitted

def query {Record Configuration : Type*} {m : Measurement Record ℚ}
    {settingOf : Record → Setting Configuration} {baseline candidate : ReportedPaired.Series}
    (b : DeclaredSelection m settingOf baseline) (c : DeclaredSelection m settingOf candidate) :
    ReportedPaired.ComparisonQuery :=
  ⟨baseline, candidate, b.metric.trans c.metric.symm, b.unit.trans c.unit.symm⟩

/-- Additive tolerance in the specified loss quantity, for every supplied
tolerance. No logarithmic or pixel distance is substituted. -/
theorem actual_iff {Record Configuration : Type*} {m : Measurement Record ℚ}
    {settingOf : Record → Setting Configuration} {baseline candidate : ReportedPaired.Series}
    (b : DeclaredSelection m settingOf baseline) (c : DeclaredSelection m settingOf candidate)
    (tolerance : ℚ) (p : ReportedPaired.PairIndex baseline candidate) :
    p ∈ (query b c).actual b.exact c.exact tolerance ↔
      |m.loss (c.item p.2) - m.loss (b.item p.1)| ≤ tolerance :=
  ReportedPaired.mem_actualMatched_iff _ _ _ _ _ _

theorem all_tolerance_inclusions {Record Configuration : Type*} {m : Measurement Record ℚ}
    {settingOf : Record → Setting Configuration} {baseline candidate : ReportedPaired.Series}
    (b : DeclaredSelection m settingOf baseline) (c : DeclaredSelection m settingOf candidate) :
    ∀ tolerance, (query b c).robust tolerance ⊆
        (query b c).actual b.exact c.exact tolerance ∧
      (query b c).actual b.exact c.exact tolerance ⊆ (query b c).possible tolerance :=
  fun tolerance => (query b c).inclusions b.exact c.exact tolerance

/-- Reading uncertainty gives a signed error interval, separately from the
loss-matching condition. Neither bound assumes a desired method ordering. -/
theorem robust_measurement_comparison {Record Configuration : Type*}
    {m : Measurement Record ℚ} {settingOf : Record → Setting Configuration}
    {baseline candidate : ReportedPaired.Series}
    (b : DeclaredSelection m settingOf baseline) (c : DeclaredSelection m settingOf candidate)
    (tolerance : ℚ) (p : ReportedPaired.PairIndex baseline candidate)
    (matched : p ∈ (query b c).robust tolerance) :
    |m.loss (c.item p.2) - m.loss (b.item p.1)| ≤ tolerance ∧
      ReportedPaired.pairErrorLower baseline candidate p ≤
        m.error (c.item p.2) - m.error (b.item p.1) ∧
      m.error (c.item p.2) - m.error (b.item p.1) ≤
        ReportedPaired.pairErrorUpper baseline candidate p := by
  have matching := (all_tolerance_inclusions b c tolerance).1 matched
  have bounds := ReportedPaired.pair_bounds baseline candidate b.exact c.exact p
  exact ⟨(actual_iff b c tolerance p).mp matching, bounds.2.2⟩

/-- Selection is recomputed over the supplied eligible candidates. `score` is
an explicit measurement function on candidate inputs, independent of the
reported error if the protocol uses a different selection metric. -/
def selectedSettings {Configuration Input : Type*}
    (eligible : Finset (Setting Configuration)) (input : Setting Configuration → Input)
    (score : Input → ℚ) : Finset (Setting Configuration) :=
  ExperimentComparisons.minimizers eligible (fun setting => score (input setting))

theorem selectedSettings_iff {Configuration Input : Type*}
    (eligible : Finset (Setting Configuration)) (input : Setting Configuration → Input)
    (score : Input → ℚ) (setting : Setting Configuration) :
    setting ∈ selectedSettings eligible input score ↔
      setting ∈ eligible ∧ ∀ other ∈ eligible, score (input setting) ≤ score (input other) :=
  ExperimentComparisons.mem_minimizers_iff _ _ _

theorem selectedSettings_nonempty {Configuration Input : Type*}
    (eligible : Finset (Setting Configuration)) (input : Setting Configuration → Input)
    (score : Input → ℚ) :
    (selectedSettings eligible input score).Nonempty ↔ eligible.Nonempty :=
  ExperimentComparisons.minimizers_nonempty_iff _ _

/-- With actual weighted constituents, the selection score is their computed
mean, not an assumption that a supplied aggregate or selection is correct. -/
theorem selected_aggregate_iff {Configuration Record : Type*}
    (eligible : Finset (Setting Configuration))
    (samples : Setting Configuration → WeightedSample Record) (score : Record → ℚ)
    (setting : Setting Configuration) :
    setting ∈ selectedSettings eligible samples (fun sample => sample.mean score) ↔
      setting ∈ eligible ∧ ∀ other ∈ eligible,
        (samples setting).mean score ≤ (samples other).mean score :=
  selectedSettings_iff _ _ _ _

/-- Declared selection becomes a computed minimum only when membership in the
computed set is supplied. The membership is decidable for concrete candidates;
it is not inferred from `DeclaredSelection` or the word "best". -/
theorem selected_setting_comparison {Record Configuration InputB InputC : Type*}
    {m : Measurement Record ℚ} {settingOf : Record → Setting Configuration}
    {baseline candidate : ReportedPaired.Series}
    (b : DeclaredSelection m settingOf baseline) (c : DeclaredSelection m settingOf candidate)
    (eligibleB eligibleC : Finset (Setting Configuration))
    (inputB : Setting Configuration → InputB) (inputC : Setting Configuration → InputC)
    (scoreB : InputB → ℚ) (scoreC : InputC → ℚ)
    (selectedB : b.setting ∈ selectedSettings eligibleB inputB scoreB)
    (selectedC : c.setting ∈ selectedSettings eligibleC inputC scoreC)
    (tolerance : ℚ) (p : ReportedPaired.PairIndex baseline candidate)
    (matched : p ∈ (query b c).robust tolerance) :
    (∀ other ∈ eligibleB, scoreB (inputB b.setting) ≤ scoreB (inputB other)) ∧
    (∀ other ∈ eligibleC, scoreC (inputC c.setting) ≤ scoreC (inputC other)) ∧
    |m.loss (c.item p.2) - m.loss (b.item p.1)| ≤ tolerance ∧
    m.error (c.item p.2) - m.error (b.item p.1) ≤
      ReportedPaired.pairErrorUpper baseline candidate p := by
  have hb := (selectedSettings_iff _ _ _ _).mp selectedB
  have hc := (selectedSettings_iff _ _ _ _).mp selectedC
  have comparison := robust_measurement_comparison b c tolerance p matched
  exact ⟨hb.2, hc.2, comparison.1, comparison.2.2⟩

/-- Rational measured values can be compared to real displayed coordinates
without identifying rounded measurements with exact-real network losses. -/
noncomputable def Measurement.toReal {Record : Type*} (m : Measurement Record ℚ) :
    Measurement Record ℝ where
  loss := fun r => (m.loss r : ℝ)
  error := fun r => (m.error r : ℝ)
  errorMetric := m.errorMetric
  errorUnit := m.errorUnit

/-- Additional interpretation of displayed centres as particular records of
one selected setting. The measurement functions may concern checkpoints or
aggregates, but that choice is explicit in `Record` and in the functions.
Nothing in the displayed evidence constructs this value. -/
structure DisplayedMeaning {Record Configuration : Type*}
    (m : Measurement Record ℝ) (settingOf : Record → Setting Configuration)
    {source : PaperLocation} {region : ReportedPairedDisplayed.Region} {reading : Reading}
    (series : ReportedPairedDisplayed.Series source region reading) (calibration : ℝ → ℝ) where
  setting : Setting Configuration
  item : ℕ → Record
  atSetting : ∀ i, i ≤ series.last → settingOf (item i) = setting
  percent : m.errorUnit = .percent
  increasing : StrictMono calibration
  lossMeaning : ∀ i, i ≤ series.last →
    m.loss (item i) = calibration (series.centre i).horizontal
  errorMeaning : ∀ i, i ≤ series.last → m.error (item i) = (series.centre i).errorPercent

/-- Finite-centre comparison uses actual calibrated distance, not distance in
the printed coordinate. The same functions measure both methods. -/
theorem measured_centres_comparison {Record Configuration : Type*}
    {m : Measurement Record ℝ} {settingOf : Record → Setting Configuration}
    {sourceB sourceC : PaperLocation} {region : ReportedPairedDisplayed.Region}
    {readingB readingC : Reading}
    {baseline : ReportedPairedDisplayed.Series sourceB region readingB}
    {candidate : ReportedPairedDisplayed.Series sourceC region readingC}
    {calibration : ℝ → ℝ}
    (b : DisplayedMeaning m settingOf baseline calibration)
    (c : DisplayedMeaning m settingOf candidate calibration)
    (i j : ℕ) (hi : i ≤ baseline.last) (hj : j ≤ candidate.last) (tolerance : ℝ)
    (close : |calibration (candidate.centre j).horizontal -
      calibration (baseline.centre i).horizontal| ≤ tolerance) :
    settingOf (b.item i) = b.setting ∧ settingOf (c.item j) = c.setting ∧
    |m.loss (c.item j) - m.loss (b.item i)| ≤ tolerance ∧
    m.error (c.item j) - m.error (b.item i) ≤
      (readingC.upper : ℝ) - (readingB.lower : ℝ) := by
  refine ⟨b.atSetting i hi, c.atSetting j hj, ?_, ?_⟩
  · simpa only [b.lossMeaning i hi, c.lossMeaning j hj] using close
  · rw [b.errorMeaning i hi, c.errorMeaning j hj]
    exact sub_le_sub (candidate.readings j hj).2 (baseline.readings i hi).1

/-- A common interpolated query needs the separate existence of a measured
centre at that query on each side before it becomes a measured equal-loss pair.
The hypotheses identify observations, not their desired error comparison. -/
theorem common_measured_centres {Record Configuration : Type*}
    {m : Measurement Record ℝ} {settingOf : Record → Setting Configuration}
    {sourceB sourceC : PaperLocation} {region : ReportedPairedDisplayed.Region}
    {readingB readingC : Reading}
    {baseline : ReportedPairedDisplayed.Series sourceB region readingB}
    {candidate : ReportedPairedDisplayed.Series sourceC region readingC}
    {calibration : ℝ → ℝ}
    (b : DisplayedMeaning m settingOf baseline calibration)
    (c : DisplayedMeaning m settingOf candidate calibration)
    (u : ℝ) (i j : ℕ) (hi : i ≤ baseline.last) (hj : j ≤ candidate.last)
    (hb : (baseline.centre i).horizontal = u) (hc : (candidate.centre j).horizontal = u) :
    m.loss (c.item j) = m.loss (b.item i) ∧
    m.error (c.item j) - m.error (b.item i) ≤
      (readingC.upper : ℝ) - (readingB.lower : ℝ) := by
  have result := measured_centres_comparison b c i j hi hj 0 (by simp [hb, hc])
  refine ⟨?_, result.2.2.2⟩
  rw [c.lossMeaning j hj, b.lossMeaning i hi, hb, hc]

/-- Source-specific stronger interpretation, conditional on the selected
records existing at the same coordinate. CIFAR's metric identification is an
explicit extra premise; the panel itself only prints test error in percent. -/
theorem cifar_selected_record_comparison {Record Configuration : Type*}
    {m : Measurement Record ℝ} {settingOf : Record → Setting Configuration}
    (tick0 tick1 : ℝ) (ordered : tick0 < tick1)
    {baseline : ReportedPairedDisplayed.Series ReportedPairedDisplayed.cifarAdamSource
      (ReportedPairedDisplayed.cifarRegion tick0 tick1 ordered)
      ReportedPairedDisplayed.cifarAdamReading}
    {candidate : ReportedPairedDisplayed.Series ReportedPairedDisplayed.cifarAdamWSource
      (ReportedPairedDisplayed.cifarRegion tick0 tick1 ordered)
      ReportedPairedDisplayed.cifarAdamWReading}
    {calibration : ℝ → ℝ}
    (b : DisplayedMeaning m settingOf baseline calibration)
    (c : DisplayedMeaning m settingOf candidate calibration)
    (adam : b.setting.1 = .adam) (adamw : c.setting.1 = .adamw)
    (metric : m.errorMetric = .top1) (u : ℝ)
    (inside : (ReportedPairedDisplayed.cifarRegion tick0 tick1 ordered).Contains u)
    (i j : ℕ) (hi : i ≤ baseline.last) (hj : j ≤ candidate.last)
    (hb : (baseline.centre i).horizontal = u) (hc : (candidate.centre j).horizontal = u) :
    (settingOf (b.item i)).1 = .adam ∧ (settingOf (c.item j)).1 = .adamw ∧
    m.errorMetric = .top1 ∧ m.loss (c.item j) = m.loss (b.item i) ∧
    m.error (c.item j) - m.error (b.item i) ≤ -(1 / 10 : ℝ) := by
  have result := common_measured_centres b c u i j hi hj hb hc
  refine ⟨?_, ?_, metric, result.1, result.2.trans ?_⟩
  · rw [b.atSetting i hi, adam]
  · rw [c.atSetting j hj, adamw]
  · norm_num [ReportedPairedDisplayed.cifarAdamReading,
      ReportedPairedDisplayed.cifarAdamWReading, Reading.upper, Reading.lower]

theorem imageNet_selected_record_comparison {Record Configuration : Type*}
    {m : Measurement Record ℝ} {settingOf : Record → Setting Configuration}
    {baseline : ReportedPairedDisplayed.Series ReportedPairedDisplayed.imageNetAdamSource
      ReportedPairedDisplayed.imageNetRegion ReportedPairedDisplayed.imageNetAdamReading}
    {candidate : ReportedPairedDisplayed.Series ReportedPairedDisplayed.imageNetAdamWSource
      ReportedPairedDisplayed.imageNetRegion ReportedPairedDisplayed.imageNetAdamWReading}
    {calibration : ℝ → ℝ}
    (b : DisplayedMeaning m settingOf baseline calibration)
    (c : DisplayedMeaning m settingOf candidate calibration)
    (adam : b.setting.1 = .adam) (adamw : c.setting.1 = .adamw)
    (metric : m.errorMetric = .top5) (u : ℝ)
    (inside : ReportedPairedDisplayed.imageNetRegion.Contains u)
    (i j : ℕ) (hi : i ≤ baseline.last) (hj : j ≤ candidate.last)
    (hb : (baseline.centre i).horizontal = u) (hc : (candidate.centre j).horizontal = u) :
    (settingOf (b.item i)).1 = .adam ∧ (settingOf (c.item j)).1 = .adamw ∧
    m.errorMetric = .top5 ∧ m.loss (c.item j) = m.loss (b.item i) ∧
    m.error (c.item j) - m.error (b.item i) ≤ -(1 / 2 : ℝ) := by
  have result := common_measured_centres b c u i j hi hj hb hc
  refine ⟨?_, ?_, metric, result.1, result.2.trans ?_⟩
  · rw [b.atSetting i hi, adam]
  · rw [c.atSetting j hj, adamw]
  · norm_num [ReportedPairedDisplayed.imageNetAdamReading,
      ReportedPairedDisplayed.imageNetAdamWReading, Reading.upper, Reading.lower]

/-- Positive calibration and ordered, overlapping segments are consistent with
no equal-loss pair among any of their measured endpoints. All numbers here are
mathematical counterexample data, not figure transcriptions. -/
theorem interpolation_does_not_entail_equal_checkpoint_losses :
    ∃ (b c : Fin 2 → ReportedPairedDisplayed.Centre) (f : ℝ → ℝ) (u : ℝ),
      StrictMono f ∧
      (b 0).horizontal < u ∧ u < (b 1).horizontal ∧
      (c 0).horizontal < u ∧ u < (c 1).horizontal ∧
      ReportedPairedDisplayed.interpolate (c 0) (c 1) u <
        ReportedPairedDisplayed.interpolate (b 0) (b 1) u ∧
      ¬ ∃ i j, f (c j).horizontal = f (b i).horizontal := by
  refine ⟨(fun i => if i = 0 then ⟨0, 3⟩ else ⟨2, 3⟩),
    (fun i => if i = 0 then ⟨1, 2⟩ else ⟨3, 2⟩),
    (fun x => x + 1), 3 / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    dsimp
    linarith
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num [ReportedPairedDisplayed.interpolate]
  · rintro ⟨i, j, same⟩
    fin_cases i <;> fin_cases j <;> norm_num at same

/-- Two possible constituent datasets have identical reported mean errors
(baseline 3, candidate 2), but opposite orderings of their recomputed minima.
Even specifying arithmetic means does not settle a selected-checkpoint result.
Assigning every constituent loss the value one also makes every selected pair
an equal-loss pair; the failure is aggregation/selection, not loss mismatch. -/
theorem aggregate_means_do_not_determine_selected_errors :
    ∃ b c b' c' : Fin 2 → ℚ,
      (b 0 + b 1) / 2 = 3 ∧ (c 0 + c 1) / 2 = 2 ∧
      (b' 0 + b' 1) / 2 = 3 ∧ (c' 0 + c' 1) / 2 = 2 ∧
      ExperimentComparisons.minimumValue Finset.univ b = some 0 ∧
      ExperimentComparisons.minimumValue Finset.univ c = some 1 ∧
      ExperimentComparisons.minimumValue Finset.univ b' = some 3 ∧
      ExperimentComparisons.minimumValue Finset.univ c' = some 2 := by
  refine ⟨(fun i => if i = 0 then 0 else 6),
    (fun i => if i = 0 then 1 else 3), (fun _ => 3), (fun _ => 2), ?_⟩
  decide +kernel

theorem aggregate_mean_order_does_not_entail_minimum_order :
    ¬ (∀ b c : Fin 2 → ℚ, (c 0 + c 1) / 2 < (b 0 + b 1) / 2 →
      ∀ baselineMinimum candidateMinimum : ℚ,
        ExperimentComparisons.minimumValue Finset.univ b = some baselineMinimum →
        ExperimentComparisons.minimumValue Finset.univ c = some candidateMinimum →
        candidateMinimum ≤ baselineMinimum) := by
  intro entails
  have impossible := entails (fun i => if i = 0 then 0 else 6)
    (fun i => if i = 0 then 1 else 3) (by norm_num) 0 1
    (by decide +kernel) (by decide +kernel)
  norm_num at impossible

end AdamW.ReportedPairedMeaning
