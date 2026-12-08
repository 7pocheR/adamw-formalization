import AdamW.PaperArguments
import AdamW.ReportedPerformanceComparisons
import AdamW.ReportedPerformanceComparisonsChecks
import ModernClassifierCifarExperiment
import ModernClassifierCifarExperimentChecks
import ModernClassifierPairedComparison
import ModernClassifierPairedComparisonChecks
import ModernClassifierScheduledExperiment
import ModernClassifierScheduledExperimentChecks
import ModernClassifierPreprocessedExperiment
import ModernClassifierPreprocessedExperimentChecks
import ModernClassifierExecutionEvidence
import ModernClassifierExecutionEvidenceChecks
import ModernAdamTensorChecks
import ModernMomentumTensorChecks
import ModernTop1Checks
import ModernShakeOperationChecks
import ModernShakeGraphChecks
import ModernShakeSelectedChecks
import ModernShakeBranchesChecks
import ModernShakeResidualChecks
import ModernShakeConvolutionChecks
import ModernShakeShortcutChecks
import ModernShakeConcreteBlockChecks
import ModernShakeClassifierChecks
import ModernBinaryTop1Checks
import ModernGraphBatchScoresChecks
import ModernMeasurementCollectionChecks
import ModernEvaluationBatchCoverageChecks
import ModernEvaluationCollationChecks
import ModernClassifierEvaluationChecks
import ModernClassifierStateTransportChecks
import ModernClassifierMeasurementChecks
import ModernClassifierObjectiveChecks
import ModernClassifierOptimizerChecks
import ModernClassifierOptimizerCoherenceChecks
import ModernClassifierOptimizerSetupChecks
import ModernClassifierObserversChecks
import ModernClassifierObservedOptimizerChecks
import ModernClassifierOptimizerTransportChecks
import ModernClassifierTrainingBatchChecks
import ModernClassifierInitializationChecks
import ModernClassifierRandomnessChecks
import ModernClassifierTrainingSequenceChecks
import ModernClassifierSeededSequenceChecks
import ModernClassifierTrainedMeasurementChecks
import ModernClassifierTrajectoryLossChecks
import ModernClassifierLabelledDataChecks
import ModernClassifierExperimentChecks
import ModernClassifierPreprocessingChecks
import ModernClassifierContinuationChecks
import ModernClassifierCifarInputChecks
import ModernClassifierShuffleChecks
import ModernClassifierFixture
import ModernClassifierMeasurementExecutable
import AdamW.PaperArgumentsAudit
import AdamW.ExecutionLoadedGridChecks
import AdamW.ExecutionImportDeclaredHistoryChecks
import AdamW.ExecutionImportDeclaredDiagnosticsChecks
import AdamW.ExecutionImportDeclaredMeasurementChecks
import AdamW.ExecutionImportDeclaredAgreementChecks
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap
import Std.Data.HashSet

namespace FullCoreAudit
open Lean Elab Command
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
  `AdamW.EmpiricalV2CaptureDecode,
  `AdamW.EmpiricalV2Chronology,
  `AdamW.EmpiricalV2ConditionsDecode,
  `AdamW.EmpiricalV2ContextDecode,
  `AdamW.EmpiricalV2CoordinateDecode,
  `AdamW.EmpiricalV2CoordinateDecodeChecks,
  `AdamW.EmpiricalV2CoordinateGrid,
  `AdamW.EmpiricalV2CoordinateGridChecks,
  `AdamW.EmpiricalV2DeclaredRun,
  `AdamW.EmpiricalV2DesignDecode,
  `AdamW.EmpiricalV2DesignDecodeChecks,
  `AdamW.EmpiricalV2ExpectedDataDecode,
  `AdamW.EmpiricalV2ExpectedDataDecodeChecks,
  `AdamW.EmpiricalV2ExpectedDecode,
  `AdamW.EmpiricalV2ExpectedDecodeChecks,
  `AdamW.EmpiricalV2ExpectedExperiment,
  `AdamW.EmpiricalV2ExpectedExperimentChecks,
  `AdamW.EmpiricalV2ExpectedOptions,
  `AdamW.EmpiricalV2ExpectedOptionsChecks,
  `AdamW.EmpiricalV2ExperimentDecode,
  `AdamW.EmpiricalV2ExperimentDecodeChecks,
  `AdamW.EmpiricalV2Geometry,
  `AdamW.EmpiricalV2ObservationDecode,
  `AdamW.EmpiricalV2ObservedDecode,
  `AdamW.EmpiricalV2PassChronology,
  `AdamW.EmpiricalV2PassDecode,
  `AdamW.EmpiricalV2Projection,
  `AdamW.EmpiricalV2QueryDecode,
  `AdamW.EmpiricalV2QueryDecodeChecks,
  `AdamW.EmpiricalV2RationalDecode,
  `AdamW.EmpiricalV2Records,
  `AdamW.EmpiricalV2RunChronology,
  `AdamW.EmpiricalV2RunDecode,
  `AdamW.EmpiricalV2TensorDecode,
  `AdamW.EmpiricalV2ValueDecode,
  `AdamW.EmpiricalWire,
  `AdamW.EmpiricalWireParser,
  `AdamW.EmpiricalWireRoundTripDocument,
  `AdamW.EmpiricalWireRoundTripString,
  `AdamW.EmpiricalWireRoundTripValue,
  `AdamW.Evidence,
  `AdamW.ExecutionChecks,
  `AdamW.ExecutionCoordinates,
  `AdamW.ExecutionCoordinatesChecks,
  `AdamW.ExecutionImport,
  `AdamW.ExecutionImportChecks,
  `AdamW.ExecutionImportDeclaredAgreement,
  `AdamW.ExecutionImportDeclaredAgreementChecks,
  `AdamW.ExecutionImportDeclaredDiagnostics,
  `AdamW.ExecutionImportDeclaredDiagnosticsChecks,
  `AdamW.ExecutionImportDeclaredEndpoint,
  `AdamW.ExecutionImportDeclaredGrid,
  `AdamW.ExecutionImportDeclaredGridOneCellChecks,
  `AdamW.ExecutionImportDeclaredGridTwoCellChecks,
  `AdamW.ExecutionImportDeclaredHistory,
  `AdamW.ExecutionImportDeclaredHistoryChecks,
  `AdamW.ExecutionImportDeclaredMeasurement,
  `AdamW.ExecutionImportDeclaredMeasurementChecks,
  `AdamW.ExecutionImportDeclaredMeasurementCrossedChecks,
  `AdamW.ExecutionImportDeclaredMeasurementOneCellChecks,
  `AdamW.ExecutionImportDeclaredMeasurementSameCellChecks,
  `AdamW.ExecutionImportDeclaredRanks,
  `AdamW.ExecutionImportDeclaredRanksChecks,
  `AdamW.ExecutionImportExpected,
  `AdamW.ExecutionImportExpectedChecks,
  `AdamW.ExecutionImportHistory,
  `AdamW.ExecutionImportHistoryChecks,
  `AdamW.ExecutionImportObserved,
  `AdamW.ExecutionImportObservedChecks,
  `AdamW.ExecutionImportRanks,
  `AdamW.ExecutionLoadedGrid,
  `AdamW.ExecutionLoadedGridChecks,
  `AdamW.ExecutionObservedOptions,
  `AdamW.ExecutionPaperInputs,
  `AdamW.ExecutionPaperUndetermined,
  `AdamW.ExecutionProgram,
  `AdamW.ExecutionReported,
  `AdamW.ExecutionReportedChecks,
  `AdamW.ExecutionResults,
  `AdamW.ExecutionRun,
  `AdamW.ExperimentComparisons,
  `AdamW.ExperimentDesign,
  `AdamW.ExperimentEndpoints,
  `AdamW.ExperimentSelection,
  `AdamW.Figure2Scope,
  `AdamW.ImagePreprocessing,
  `AdamW.InvocationSelection,
  `AdamW.InvocationSelectionChecks,
  `AdamW.LossArithmetic,
  `AdamW.LossArithmeticChecks,
  `AdamW.LossComparisonArithmetic,
  `AdamW.LossComparisonArithmeticChecks,
  `AdamW.LossPermutation,
  `AdamW.Lua.Adam,
  `AdamW.Lua.AdamInvocation,
  `AdamW.Lua.AdamSource,
  `AdamW.Lua.AdamSyntax,
  `AdamW.Lua.CallbackSemantics,
  `AdamW.Lua.DefaultBindings,
  `AdamW.Lua.Defaults,
  `AdamW.Lua.FunctionChunk,
  `AdamW.Lua.Invocation,
  `AdamW.Lua.SGDEntry,
  `AdamW.Lua.SGDExpressions,
  `AdamW.Lua.SGDSource,
  `AdamW.Lua.SGDSyntax,
  `AdamW.Lua.SGDTransition,
  `AdamW.Lua.Semantics,
  `AdamW.Lua.SourceLiteralExpansion,
  `AdamW.Lua.Syntax,
  `AdamW.MatchedLoss,
  `AdamW.MatchedLossSelection,
  `AdamW.MatchedLossSelectionChecks,
  `AdamW.MetricArithmetic,
  `AdamW.MetricArithmeticChecks,
  `AdamW.NormalizationDatasetScale,
  `AdamW.NormalizationDatasetScaleChecks,
  `AdamW.Optimizer,
  `AdamW.PaperArguments,
  `AdamW.PaperArgumentsAudit,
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
  `AdamW.ReportedTrainingDisplay,
  `AdamW.ReportedTrainingDisplayChecks,
  `AdamW.ReportedTrainingDisplayData,
  `AdamW.ReportedTrainingLossEndpoints,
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
  `AdamW.Source,
  `AdamW.Statistics,
  `AdamW.TerminalReports,
  `AdamW.TerminalReportsChecks,
  `AdamW.TerminalReportsFirstK,
  `AdamW.TerminalReportsOriginal,
  `AdamW.TerminalReportsOriginalChecks,
  `AdamW.TerminalReportsSchedule,
  `AdamW.Top1FinalMeasurement,
  `AdamW.Top1FinalMeasurementChecks,
  `ModernAdamTensor,
  `ModernAdamTensorChecks,
  `ModernBinaryTop1,
  `ModernBinaryTop1Checks,
  `ModernClassifierCifarExperiment,
  `ModernClassifierCifarExperimentChecks,
  `ModernClassifierCifarInput,
  `ModernClassifierCifarInputChecks,
  `ModernClassifierContinuation,
  `ModernClassifierContinuationChecks,
  `ModernClassifierEvaluation,
  `ModernClassifierEvaluationChecks,
  `ModernClassifierExecutionEvidence,
  `ModernClassifierExecutionEvidenceChecks,
  `ModernClassifierExperiment,
  `ModernClassifierExperimentChecks,
  `ModernClassifierFixture,
  `ModernClassifierInitialization,
  `ModernClassifierInitializationChecks,
  `ModernClassifierLabelledData,
  `ModernClassifierLabelledDataChecks,
  `ModernClassifierMeasurement,
  `ModernClassifierMeasurementChecks,
  `ModernClassifierMeasurementExecutable,
  `ModernClassifierObjective,
  `ModernClassifierObjectiveChecks,
  `ModernClassifierObservedOptimizer,
  `ModernClassifierObservedOptimizerChecks,
  `ModernClassifierObservers,
  `ModernClassifierObserversChecks,
  `ModernClassifierOptimizer,
  `ModernClassifierOptimizerChecks,
  `ModernClassifierOptimizerCoherence,
  `ModernClassifierOptimizerCoherenceChecks,
  `ModernClassifierOptimizerSetup,
  `ModernClassifierOptimizerSetupChecks,
  `ModernClassifierOptimizerTransport,
  `ModernClassifierOptimizerTransportChecks,
  `ModernClassifierPairedComparison,
  `ModernClassifierPairedComparisonChecks,
  `ModernClassifierPreprocessedExperiment,
  `ModernClassifierPreprocessedExperimentChecks,
  `ModernClassifierPreprocessing,
  `ModernClassifierPreprocessingChecks,
  `ModernClassifierRandomness,
  `ModernClassifierRandomnessChecks,
  `ModernClassifierScheduledExperiment,
  `ModernClassifierScheduledExperimentChecks,
  `ModernClassifierSeededSequence,
  `ModernClassifierSeededSequenceChecks,
  `ModernClassifierShuffle,
  `ModernClassifierShuffleChecks,
  `ModernClassifierShufflePermutation,
  `ModernClassifierStateTransport,
  `ModernClassifierStateTransportChecks,
  `ModernClassifierTrainedMeasurement,
  `ModernClassifierTrainedMeasurementChecks,
  `ModernClassifierTrainingBatch,
  `ModernClassifierTrainingBatchChecks,
  `ModernClassifierTrainingSequence,
  `ModernClassifierTrainingSequenceChecks,
  `ModernClassifierTrajectoryLoss,
  `ModernClassifierTrajectoryLossChecks,
  `ModernEvaluationBatchCoverage,
  `ModernEvaluationBatchCoverageChecks,
  `ModernEvaluationCollation,
  `ModernEvaluationCollationChecks,
  `ModernGraphBatchScores,
  `ModernGraphBatchScoresChecks,
  `ModernGraphScores,
  `ModernMeasurementCollection,
  `ModernMeasurementCollectionChecks,
  `ModernMomentumTensor,
  `ModernMomentumTensorChecks,
  `ModernShakeBranches,
  `ModernShakeBranchesChecks,
  `ModernShakeClassifier,
  `ModernShakeClassifierChecks,
  `ModernShakeConcreteBlock,
  `ModernShakeConcreteBlockChecks,
  `ModernShakeConvolution,
  `ModernShakeConvolutionChecks,
  `ModernShakeGraph,
  `ModernShakeGraphChecks,
  `ModernShakeOperation,
  `ModernShakeOperationChecks,
  `ModernShakeResidual,
  `ModernShakeResidualChecks,
  `ModernShakeSelected,
  `ModernShakeSelectedChecks,
  `ModernShakeShortcut,
  `ModernShakeShortcutChecks,
  `ModernTop1,
  `ModernTop1Checks
]
def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- One output line: a constant, a tab, and its sorted axiom dependencies. -/
def auditLine (constName : Name) (axioms : Array Name) : String :=
  let axiomText := String.intercalate ", " (axioms.toList.map toString)
  s!"{constName}\t{axiomText}"

elab "#full_core_audit" : command => do
  let env ← getEnv
  let mut expected : Std.HashSet Name := {}
  for m in expectedModules do
    if expected.contains m then
      throwError "duplicate expected module {m}"
    expected := expected.insert m
  let loaded := env.allImportedModuleNames.filter (fun m => m.getRoot == `AdamW || m.getRoot.toString.startsWith "Modern")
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

end FullCoreAudit
#full_core_audit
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
