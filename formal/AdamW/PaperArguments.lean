-- Optimizer distinctions and transports (Propositions 1-3, Algorithms 1-2).
import AdamW.Algebra
import AdamW.Optimizer
import AdamW.AdamInequivalence
import AdamW.AdamSourcePaper
import AdamW.SGDArgminTransport
import AdamW.SGDArgminTransportChecks
import AdamW.SGDMomentumLimit
import AdamW.SGDMomentumLimitChecks
import AdamW.SGDScheduledTransport
import AdamW.SGDScheduledTransportChecks
import AdamW.ShrinkageMonotonicity
import AdamW.ShrinkageMonotonicityChecks
import AdamW.ShrinkageHistory
import AdamW.ShrinkageHistoryChecks
-- Schedule multipliers, restarts and normalized decay (Sections 2, 4.1; Appendices B-D).
import AdamW.ScheduleProperties
import AdamW.ScheduleRun
import AdamW.PaperSchedule
import AdamW.PaperScheduleChecks
import AdamW.PaperScheduleRecurrence
import AdamW.PaperScheduleRecurrenceChecks
import AdamW.PaperScheduleIteration
import AdamW.NormalizationDatasetScale
import AdamW.NormalizationDatasetScaleChecks
-- Bayesian justification (Section 3).
import AdamW.Bayesian
import AdamW.BayesianStability
import AdamW.BayesianQuadratic
import AdamW.BayesianL2
import AdamW.BayesianL2Checks
import AdamW.BayesianAdamComparison
import AdamW.BayesianAdamComparisonChecks
import AdamW.BayesianAdamSteadyState
import AdamW.BayesianAdamSteadyStateChecks
import AdamW.BayesianReducedCovariance
import AdamW.BayesianReducedCovarianceChecks
-- Evidence quantities, aggregation, selection and descriptive statistics.
import AdamW.Evidence
import AdamW.Statistics
import AdamW.Sampling
import AdamW.RunStatistics
import AdamW.RecordPremise
import AdamW.RecordPremiseChecks
import AdamW.ExperimentComparisons
import AdamW.ExperimentDesign
import AdamW.ExperimentEndpoints
import AdamW.ExperimentSelection
import AdamW.MatchedLoss
import AdamW.MatchedLossSelection
import AdamW.MatchedLossSelectionChecks
import AdamW.LossPermutation
import AdamW.Scoring
import AdamW.EmpiricalTensorChecks
import AdamW.EmpiricalClassificationChecks
import AdamW.EmpiricalScoresChecks
import AdamW.EmpiricalBatchesChecks
import AdamW.EmpiricalScoredBatchesChecks
import AdamW.BinaryFloatWidenChecks
import AdamW.MetricArithmeticChecks
import AdamW.EmpiricalMetric
import AdamW.EmpiricalMetricChecks
import AdamW.CheckpointScanChecks
import AdamW.BinaryCheckpointScanChecks
import AdamW.InvocationSelectionChecks
import AdamW.EmpiricalSelection
import AdamW.EmpiricalSelectionChecks
import AdamW.LossArithmeticChecks
import AdamW.EmpiricalLoss
import AdamW.EmpiricalLossChecks
import AdamW.EmpiricalLossExperiment
import AdamW.EmpiricalLossExperimentChecks
import AdamW.LossComparisonArithmeticChecks
import AdamW.EmpiricalPairedSelection
import AdamW.EmpiricalPairedSelectionChecks
import AdamW.EmpiricalPairedComparison
import AdamW.EmpiricalPairedComparisonChecks
import AdamW.EmpiricalFirstCrossing
import AdamW.EmpiricalFirstCrossingChecks
import AdamW.EmpiricalEndpointComparison
import AdamW.EmpiricalEndpointComparisonChecks
import AdamW.EmpiricalConfigurationRanks
import AdamW.EmpiricalConfigurationRanksChecks
import AdamW.EmpiricalConfigurationOrder
import AdamW.EmpiricalConfigurationOrderChecks
import AdamW.EmpiricalRoundedSlices
import AdamW.EmpiricalRoundedSlicesChecks
import AdamW.EmpiricalRoundedCoordinates
import AdamW.EmpiricalRoundedCoordinatesChecks
-- Reported-evidence inputs, full reported surfaces and paired evidence.
import AdamW.ExecutionReported
import AdamW.ExecutionReportedChecks
import AdamW.ExecutionPaperInputs
import AdamW.ExecutionPaperUndetermined
import AdamW.TerminalReports
import AdamW.TerminalReportsChecks
import AdamW.TerminalReportsOriginal
import AdamW.TerminalReportsOriginalChecks
import AdamW.TerminalReportsSchedule
import AdamW.TerminalReportsFirstK
import AdamW.ReportedSurface
import AdamW.ReportedSurfaceChecks
import AdamW.PaperSurfaces.F1AdamFixed
import AdamW.PaperSurfaces.F1AdamStep
import AdamW.PaperSurfaces.F1AdamCosine
import AdamW.PaperSurfaces.F1AdamwFixed
import AdamW.PaperSurfaces.F1AdamwStep
import AdamW.PaperSurfaces.F1AdamwCosine
import AdamW.PaperSurfaces.F2Adam
import AdamW.PaperSurfaces.F2Adamw
import AdamW.PaperSurfaces.F2Sgd
import AdamW.PaperSurfaces.F2Sgdw
import AdamW.PaperSurfaces.S2Adam1800
import AdamW.PaperSurfaces.S3C100Raw
import AdamW.PaperSurfaces.S3Cifar
import AdamW.PaperSurfaces.S3ImageNet
import AdamW.ReportedPaired
import AdamW.ReportedPairedChecks
import AdamW.ReportedPairedProjectionChecks
import AdamW.ReportedPairedDisplayed
import AdamW.ReportedPairedDisplayedChecks
import AdamW.ReportedPairedMeaning
import AdamW.ReportedPairedMeaningChecks
import AdamW.ReportedPairedComparisonLimits
import AdamW.ReportedPairedComparisonLimitsChecks
import AdamW.ReportedSelectedPairedData
import AdamW.ReportedSelectedPairedProfile
import AdamW.ReportedSelectedPairedProfileChecks
import AdamW.ReportedRecordTransport
import AdamW.ReportedRecordTransportChecks
-- Current reported comparisons and their discriminating checks.
import AdamW.ReportedScheduleComparisons
import AdamW.ReportedScheduleComparisonsChecks
import AdamW.Figure2Scope
import AdamW.ReportedSurfaceFigure2
import AdamW.ReportedSurfaceFigure2Thresholds
import AdamW.ReportedSurfaceFigure2ThresholdsChecks
import AdamW.ReportedSupplement2
import AdamW.ReportedSupplement2Checks
import AdamW.ReportedNormalizationCifar
import AdamW.ReportedNormalizationCifarChecks
import AdamW.ReportedPerformanceComparisons
import AdamW.ReportedPerformanceComparisonsChecks
import AdamW.ReportedFigure4Comparisons
import AdamW.ReportedFigure4ComparisonsChecks
import AdamW.ReportedAnytimeMarkers
import AdamW.ReportedAnytimeMarkersChecks
import AdamW.ReportedImageNetAnytimeData
import AdamW.ReportedImageNetAnytime
import AdamW.ReportedImageNetAnytimeChecks
import AdamW.ReportedCifarAnytime
import AdamW.ReportedCifarAnytimeChecks
import AdamW.ReportedCifarGeometry
import AdamW.ReportedCifarGeometryChecks
import AdamW.ReportedNormalizationTransfer
import AdamW.ReportedNormalizationTransferChecks
import AdamW.ReportedImageNetRawDecayLimits
import AdamW.ReportedImageNetRawDecayLimitsChecks
import AdamW.ReportedTrainingLossEndpoints
import AdamW.ReportedTrainingLossEndpointsChecks
import AdamW.ReportedTrainingDisplay
import AdamW.ReportedTrainingDisplayData
import AdamW.ReportedTrainingDisplayChecks
import AdamW.Top1FinalMeasurement
import AdamW.Top1FinalMeasurementChecks

/-!
# Paper-argument entry module

This module gathers the retained theoretical and reported-evidence deductions of
*Decoupled Weight Decay Regularization* (arXiv:1711.05101v3) so that they can be
checked together: optimizer distinctions and transports, schedule, restart and
normalized-decay results, the Bayesian justification, evidence quantities with
their aggregation and selection interfaces, reported full surfaces and paired
evidence, the current reported comparisons, and their discriminating checks.

Boundaries:

* Importing a module here does not make its statements adequate or establish
  any scientific interpretation; it only places them in one checked closure.
* The closure contains one module of the historical source interpretation,
  `AdamW.Lua.SGDTransition`. It defines the exact-real Algorithm 1 run
  (`paperSGDRun`, `paperMomentumStep`) used by `AdamW.SGDMomentumLimit` and,
  through it, the scheduled SGD transports. No Lua/Torch execution theorem is
  imported with it.
* The decoded-document bridge `AdamW.ReportedDecodedRecordTransport`, the
  serialized-evidence importer, the execution relations whose designated
  program is the historical Lua source, the released-program numerical models
  and the historical runtime components are not imported here; they remain
  separate targets.
* The modern application with its pinned TorchLean dependency closure is outside
  this module. Nothing here establishes that application, its observations, or
  their agreement with the reported values.
* Paper-reported values enter as explicit premises about their original
  experiments. No statement here authenticates an execution.
-/
