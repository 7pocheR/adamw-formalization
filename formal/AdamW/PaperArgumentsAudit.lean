import AdamW.PaperArguments
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Axiom audit of the paper-argument closure

`#paper_arguments_audit` is a diagnostic command, not a theorem or assumption.

1. It requires the project modules (root `AdamW`) loaded with
   `AdamW.PaperArguments` to be exactly `expectedModules`. It rejects a duplicate
   expected module, a missing expected module and an unexpected loaded module.
2. It enumerates every imported constant, including private and generated ones,
   whose defining module recorded by the environment (`getModuleIdxFor?`) is
   expected. A constant stored in several modules is reported once, under that
   recorded module. A constant without a recorded module is an error.
3. For each expected module it reports the constant count and, for each
   constant, the axiom dependencies computed by `Lean.collectAxioms`, the
   function used by `#print axioms`. A final message gives the module manifest
   with per-module counts.
4. It fails if a constant depends on `sorryAx` or on any axiom other than
   `propext`, `Classical.choice` and `Quot.sound`.

Boundaries: the audit concerns axiom dependencies only. It does not examine
explicit theorem hypotheses, the adequacy of definitions or the empirical
meaning of literal constants. `example` commands leave no persistent
declaration and are not audited here. Compiler diagnostics of the imported
modules are a separate validation requirement. The ordinary `#print axioms`
commands at the end cross-check principal endpoints of the six argument
families against the diagnostic output.
They use the same axiom collector, checking name and output agreement rather
than providing an independent computation of axiom dependencies.
-/

namespace AdamW.PaperArgumentsAudit

open Lean Elab Command

/-- The project modules in the import closure of `AdamW.PaperArguments`,
including that module. -/
def expectedModules : Array Name := #[
  `AdamW.AdamInequivalence,
  `AdamW.AdamSourcePaper,
  `AdamW.Algebra,
  `AdamW.Bayesian,
  `AdamW.BayesianAdamComparison,
  `AdamW.BayesianAdamComparisonChecks,
  `AdamW.BayesianAdamSteadyState,
  `AdamW.BayesianAdamSteadyStateChecks,
  `AdamW.BayesianL2,
  `AdamW.BayesianL2Checks,
  `AdamW.BayesianQuadratic,
  `AdamW.BayesianReducedCovariance,
  `AdamW.BayesianReducedCovarianceChecks,
  `AdamW.BayesianStability,
  `AdamW.BinaryCheckpointScan,
  `AdamW.BinaryCheckpointScanChecks,
  `AdamW.BinaryFloat,
  `AdamW.BinaryFloatOrder,
  `AdamW.BinaryFloatWiden,
  `AdamW.BinaryFloatWidenChecks,
  `AdamW.CheckpointScan,
  `AdamW.CheckpointScanChecks,
  `AdamW.EmpiricalBatches,
  `AdamW.EmpiricalBatchesChecks,
  `AdamW.EmpiricalClassification,
  `AdamW.EmpiricalClassificationChecks,
  `AdamW.EmpiricalConfigurationOrder,
  `AdamW.EmpiricalConfigurationOrderChecks,
  `AdamW.EmpiricalConfigurationRanks,
  `AdamW.EmpiricalConfigurationRanksChecks,
  `AdamW.EmpiricalEndpointComparison,
  `AdamW.EmpiricalEndpointComparisonChecks,
  `AdamW.EmpiricalFirstCrossing,
  `AdamW.EmpiricalFirstCrossingChecks,
  `AdamW.EmpiricalLoss,
  `AdamW.EmpiricalLossChecks,
  `AdamW.EmpiricalLossExperiment,
  `AdamW.EmpiricalLossExperimentChecks,
  `AdamW.EmpiricalMetric,
  `AdamW.EmpiricalMetricChecks,
  `AdamW.EmpiricalPairedComparison,
  `AdamW.EmpiricalPairedComparisonChecks,
  `AdamW.EmpiricalPairedSelection,
  `AdamW.EmpiricalPairedSelectionChecks,
  `AdamW.EmpiricalRoundedCoordinates,
  `AdamW.EmpiricalRoundedCoordinatesChecks,
  `AdamW.EmpiricalRoundedSlices,
  `AdamW.EmpiricalRoundedSlicesChecks,
  `AdamW.EmpiricalScoredBatches,
  `AdamW.EmpiricalScoredBatchesChecks,
  `AdamW.EmpiricalScores,
  `AdamW.EmpiricalScoresChecks,
  `AdamW.EmpiricalSelection,
  `AdamW.EmpiricalSelectionChecks,
  `AdamW.EmpiricalTensor,
  `AdamW.EmpiricalTensor.Layout,
  `AdamW.EmpiricalTensor.Words,
  `AdamW.EmpiricalTensorChecks,
  `AdamW.Evidence,
  `AdamW.ExecutionPaperInputs,
  `AdamW.ExecutionPaperUndetermined,
  `AdamW.ExecutionReported,
  `AdamW.ExecutionReportedChecks,
  `AdamW.ExperimentComparisons,
  `AdamW.ExperimentDesign,
  `AdamW.ExperimentEndpoints,
  `AdamW.ExperimentSelection,
  `AdamW.Figure2Scope,
  `AdamW.InvocationSelection,
  `AdamW.InvocationSelectionChecks,
  `AdamW.LossArithmetic,
  `AdamW.LossArithmeticChecks,
  `AdamW.LossComparisonArithmetic,
  `AdamW.LossComparisonArithmeticChecks,
  `AdamW.LossPermutation,
  `AdamW.Lua.SGDTransition,
  `AdamW.MatchedLoss,
  `AdamW.MatchedLossSelection,
  `AdamW.MatchedLossSelectionChecks,
  `AdamW.MetricArithmetic,
  `AdamW.MetricArithmeticChecks,
  `AdamW.NormalizationDatasetScale,
  `AdamW.NormalizationDatasetScaleChecks,
  `AdamW.Optimizer,
  `AdamW.PaperArguments,
  `AdamW.PaperSchedule,
  `AdamW.PaperScheduleChecks,
  `AdamW.PaperScheduleIteration,
  `AdamW.PaperScheduleRecurrence,
  `AdamW.PaperScheduleRecurrenceChecks,
  `AdamW.PaperSurfaces.F1AdamCosine,
  `AdamW.PaperSurfaces.F1AdamFixed,
  `AdamW.PaperSurfaces.F1AdamStep,
  `AdamW.PaperSurfaces.F1AdamwCosine,
  `AdamW.PaperSurfaces.F1AdamwFixed,
  `AdamW.PaperSurfaces.F1AdamwStep,
  `AdamW.PaperSurfaces.F2Adam,
  `AdamW.PaperSurfaces.F2Adamw,
  `AdamW.PaperSurfaces.F2Sgd,
  `AdamW.PaperSurfaces.F2Sgdw,
  `AdamW.PaperSurfaces.S2Adam1800,
  `AdamW.PaperSurfaces.S3C100Raw,
  `AdamW.PaperSurfaces.S3Cifar,
  `AdamW.PaperSurfaces.S3ImageNet,
  `AdamW.RecordPremise,
  `AdamW.RecordPremiseChecks,
  `AdamW.ReportedAnytimeMarkers,
  `AdamW.ReportedAnytimeMarkersChecks,
  `AdamW.ReportedCifarAnytime,
  `AdamW.ReportedCifarAnytimeChecks,
  `AdamW.ReportedCifarGeometry,
  `AdamW.ReportedCifarGeometryChecks,
  `AdamW.ReportedFigure4Comparisons,
  `AdamW.ReportedFigure4ComparisonsChecks,
  `AdamW.ReportedImageNetAnytime,
  `AdamW.ReportedImageNetAnytimeChecks,
  `AdamW.ReportedImageNetAnytimeData,
  `AdamW.ReportedImageNetRawDecayLimits,
  `AdamW.ReportedImageNetRawDecayLimitsChecks,
  `AdamW.ReportedNormalizationCifar,
  `AdamW.ReportedNormalizationCifarChecks,
  `AdamW.ReportedNormalizationTransfer,
  `AdamW.ReportedNormalizationTransferChecks,
  `AdamW.ReportedPaired,
  `AdamW.ReportedPairedChecks,
  `AdamW.ReportedPairedComparisonLimits,
  `AdamW.ReportedPairedComparisonLimitsChecks,
  `AdamW.ReportedPairedDisplayed,
  `AdamW.ReportedPairedDisplayedChecks,
  `AdamW.ReportedPairedMeaning,
  `AdamW.ReportedPairedMeaningChecks,
  `AdamW.ReportedPairedProjectionChecks,
  `AdamW.ReportedPerformanceComparisons,
  `AdamW.ReportedPerformanceComparisonsChecks,
  `AdamW.ReportedRecordTransport,
  `AdamW.ReportedRecordTransportChecks,
  `AdamW.ReportedScheduleComparisons,
  `AdamW.ReportedScheduleComparisonsChecks,
  `AdamW.ReportedSelectedPairedData,
  `AdamW.ReportedSelectedPairedProfile,
  `AdamW.ReportedSelectedPairedProfileChecks,
  `AdamW.ReportedSupplement2,
  `AdamW.ReportedSupplement2Checks,
  `AdamW.ReportedSurface,
  `AdamW.ReportedSurfaceChecks,
  `AdamW.ReportedSurfaceFigure2,
  `AdamW.ReportedSurfaceFigure2Thresholds,
  `AdamW.ReportedSurfaceFigure2ThresholdsChecks,
  `AdamW.ReportedTrainingLossEndpoints,
  `AdamW.ReportedTrainingDisplay,
  `AdamW.ReportedTrainingDisplayData,
  `AdamW.ReportedTrainingDisplayChecks,
  `AdamW.ReportedTrainingLossEndpointsChecks,
  `AdamW.RunStatistics,
  `AdamW.SGDArgminTransport,
  `AdamW.SGDArgminTransportChecks,
  `AdamW.SGDMomentumLimit,
  `AdamW.SGDMomentumLimitChecks,
  `AdamW.SGDScheduledTransport,
  `AdamW.SGDScheduledTransportChecks,
  `AdamW.Sampling,
  `AdamW.ScheduleProperties,
  `AdamW.ScheduleRun,
  `AdamW.Scoring,
  `AdamW.ShrinkageHistory,
  `AdamW.ShrinkageHistoryChecks,
  `AdamW.ShrinkageMonotonicity,
  `AdamW.ShrinkageMonotonicityChecks,
  `AdamW.Statistics,
  `AdamW.TerminalReports,
  `AdamW.TerminalReportsChecks,
  `AdamW.TerminalReportsFirstK,
  `AdamW.TerminalReportsOriginal,
  `AdamW.TerminalReportsOriginalChecks,
  `AdamW.TerminalReportsSchedule,
  `AdamW.Top1FinalMeasurement,
  `AdamW.Top1FinalMeasurementChecks
]

/-- The axioms admitted by the audit. -/
def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- One output line: a constant, a tab, and its sorted axiom dependencies. -/
def auditLine (constName : Name) (axioms : Array Name) : String :=
  let axiomText := String.intercalate ", " (axioms.toList.map toString)
  s!"{constName}\t{axiomText}"

elab "#paper_arguments_audit" : command => do
  let env ← getEnv
  let mut expected : Std.HashSet Name := {}
  for m in expectedModules do
    if expected.contains m then
      throwError "duplicate expected module {m}"
    expected := expected.insert m
  let loaded := env.allImportedModuleNames.filter (·.getRoot == `AdamW)
  let missing := expectedModules.filter (fun m => !loaded.contains m)
  let unexpected := loaded.filter (fun m => !expected.contains m)
  unless missing.isEmpty && unexpected.isEmpty do
    throwError "project module closure mismatch\nmissing: {missing.toList}\nunexpected: {unexpected.toList}"
  let mut byModule : Std.HashMap Name (Array Name) := {}
  for (constName, _) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? constName
      | throwError "imported constant {constName} has no recorded defining module"
    let some m := env.allImportedModuleNames[idx.toNat]?
      | throwError "constant {constName} has module index {idx.toNat} outside the module table"
    if expected.contains m then
      byModule := byModule.insert m ((byModule.getD m #[]).push constName)
  let mut manifest : Array String := #[]
  let mut total := 0
  let mut rejected : Array String := #[]
  for m in expectedModules do
    let names := (byModule.getD m #[]).qsort Name.lt
    let mut lines : Array String := #[s!"module {m}: {names.size} constants"]
    for constName in names do
      let axioms := (← collectAxioms constName).qsort Name.lt
      let line := auditLine constName axioms
      lines := lines.push line
      if axioms.any (fun a => !standardAxioms.contains a) then
        rejected := rejected.push s!"{m}\t{line}"
    let moduleReport := String.intercalate "\n" lines.toList
    logInfo m!"{moduleReport}"
    manifest := manifest.push s!"{m}\t{names.size}"
    total := total + names.size
  let manifestText := String.intercalate "\n" manifest.toList
  logInfo m!"manifest: {expectedModules.size} modules, {total} constants\n{manifestText}"
  unless rejected.isEmpty do
    let rejectedText := String.intercalate "\n" rejected.toList
    throwError "{rejected.size} constants depend on sorryAx or a nonstandard axiom\n{rejectedText}"

end AdamW.PaperArgumentsAudit

#paper_arguments_audit

#print axioms AdamW.SGDMomentumLimit.universal_l2_coefficient_iff
#print axioms AdamW.ScheduleProperties.normalized_total_shrinkage_counterexample
#print axioms AdamW.BayesianAdamSteadyState.posterior_mean_weight_eq_scoreFree_iff
#print axioms AdamW.EmpiricalPairedComparison.compareInputs_sound
#print axioms AdamW.ReportedPaired.projected_error_difference_eq_pairReport
#print axioms AdamW.ReportedNormalizationTransfer.reported_normalization_transfer
#print axioms AdamW.ReportedImageNetRawDecayLimits.reported_imagenet_raw_decay_limits
#print axioms AdamW.ReportedPairedComparisonLimits.reported_all_tolerances
#print axioms AdamW.ReportedPairedComparisonLimits.cifar_selected_tolerance_profile
#print axioms AdamW.ReportedPairedComparisonLimits.imageNet_selected_tolerance_profile
#print axioms AdamW.ReportedTrainingLossEndpoints.figure3_terminal_report
#print axioms AdamW.ReportedTrainingLossEndpoints.supplement4_loss_difference
#print axioms AdamW.ReportedTrainingLossEndpoints.cifar_ordinary_all_targets_iff
#print axioms AdamW.ReportedTrainingLossEndpoints.cifar_restart_all_targets_iff
#print axioms AdamW.ReportedTrainingLossEndpoints.imageNet_ordinary_all_targets_iff
#print axioms AdamW.ReportedSelectedPairedProfile.all_tolerances
#print axioms AdamW.ReportedSelectedPairedProfile.measured_profile
#print axioms AdamW.ReportedSelectedPairedProfile.cifar_uniform_interval
#print axioms AdamW.ReportedSelectedPairedProfile.cifar_uniform_interval_nonempty
#print axioms AdamW.ReportedSelectedPairedProfile.cifar_measured_uniform_interval
#print axioms AdamW.ReportedSelectedPairedProfile.cifar_large_tolerance_not_all
#print axioms AdamW.ReportedSelectedPairedProfile.imageNet_large_tolerance_not_all
#print axioms AdamW.ReportedSelectedPairedProfileChecks.imageNet_full_array_nonentailment
#print axioms AdamW.ReportedSelectedPairedProfileChecks.cifar_full_array_interval_witness
#print axioms AdamW.ReportedTrainingDisplay.traceQuery_some_iff
#print axioms AdamW.ReportedTrainingDisplay.first_interval
#print axioms AdamW.ReportedTrainingDisplay.difference_value_sound
#print axioms AdamW.ReportedTrainingDisplay.Data.comparison_sound
#print axioms AdamW.ReportedTrainingDisplay.Data.actual_nonAttainment
#print axioms AdamW.ReportedTrainingDisplay.Checks.cifar_AdamWR_minus_SGDWR_all_printed
#print axioms AdamW.ReportedTrainingDisplay.Checks.cifar_AdamW_minus_SGDW_all_printed
#print axioms AdamW.ReportedTrainingDisplay.Checks.cifar_Adam_minus_SGDW_all_printed
#print axioms AdamW.ReportedTrainingDisplay.Checks.imagenet_AdamWR_minus_SGDWR_all_printed
#print axioms AdamW.ReportedTrainingDisplay.Checks.imagenet_AdamW_minus_SGDW_all_printed
#print axioms AdamW.ReportedTrainingDisplay.Checks.imagenet_Adam_minus_SGDW_all_printed
#print axioms AdamW.ReportedImageNetAnytime.marker_integer_identification
#print axioms AdamW.ReportedImageNetAnytime.baseline_prefix_exclusion
#print axioms AdamW.ReportedImageNetAnytime.first_attainment_budget_comparison
#print axioms AdamW.ReportedImageNetAnytime.all_deadlines_before62
#print axioms AdamW.ReportedImageNetAnytime.selected_deadline_bounds
#print axioms AdamW.ReportedImageNetAnytime.reported_imagenet_anytime
#print axioms AdamW.ReportedImageNetAnytime.Checks.admitted_nonempty
#print axioms AdamW.ReportedImageNetAnytime.Checks.first_to_first_upper_bound_not_entailed
