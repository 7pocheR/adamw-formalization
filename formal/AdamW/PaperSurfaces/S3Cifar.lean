import AdamW.PaperSurfaces.S3C100Raw

/-!
# SuppFigure 3, rows 1 and 2: AdamW on CIFAR-10 after 25, 100 and 400 epochs

The six CIFAR-10 panels of the figure with TeX label `sfig_2` (TeX lines 1014 to
1031): first row raw weight decay (`sfig2_ADAMW_25nonorm.pdf`,
`sfig2_ADAMW_100nonorm.pdf`, `sfig2_ADAMW_400nonorm.pdf`), second row normalized
weight decay (`sfig2_ADAMW_25.pdf`, `sfig2_ADAMW_100.pdf`, `sfig2_ADAMW_400.pdf`),
columns 25, 100 and 400 epochs. Panels S3-C25-RAW, S3-C100-RAW, S3-C400-RAW,
S3-C25-NORM, S3-C100-NORM and S3-C400-NORM of the pinned reported-input table,
30 nodes each, 180 in all, with the widened bounds (node entries 4 and 5). A
missing upper bound is the percentage bound 100, not a colour-bar maximum. The
100-epoch raw panel is the existing module `S3C100Raw`, reused unchanged:
`rawReadings 1` is `S3C100Raw.readings` and `rawObservation 1` is
`S3C100Raw.observation`. These are conditional observations, not authenticated
or replicated results.

Identification of the plotted object. The prose at TeX lines 984 to 988
attributes the normalization result to "SuppFigure 4", a hard-coded number; the
`\ref{sfig_2}` beside it is commented out (line 987). It also attributes the
normalized weight decay to "Eq. (\ref{eq:t2})", which is the cosine multiplier
(line 940); the normalized decay is defined in Section `sec:normw`, TeX line
875, as `λ = λ_norm * sqrt(b / (B T))`. The panels that plot raw and normalized
decay across CIFAR-10 budgets are the first two rows of `sfig_2`, whose caption is
line 1029. The reported-input table numbers that figure SuppFigure 3, and its
SuppFigure 4 is the ImageNet32x32 figure `fig64ImageNet` (caption, line 1039).
The paper text is recorded as printed, not rewritten.

Coordinates are the actual axis values. All six panels share the vertical axis
(initial learning rate, printed 1/2, ..., 1/64 times 0.01). The raw panels plot
weight decay printed 1/16, ..., 1 times 0.001, and the normalized panels plot
normalized weight decay printed 1/80, ..., 1/5 with multiplier 1. Index `a`
follows the vertical axis in the table's order and index `d` the horizontal axis.

Sources of the meaning fields (`panelMeaning`):

* metric Top-1 in percent, final value: caption line 1029 ("the final test
  Top-1 error on CIFAR-10").
* method AdamW: line 1029 ("first two rows for AdamW without and with normalized
  weight decay").
* convention: raw decay in the first row and normalized decay in the second, by
  line 1029, by the file names (lines 1016 to 1021) and by the axis labels
  recorded in the table.
* budget 25, 100 or 400 epochs, final value: line 1029 ("after different
  numbers of epochs (see columns)"), the panel titles and the file names.
* network 26 2x64d (depth 26, two residual branches, first block width 64): line
  1029.
* batch size 128: line 469 ("We always used a batch size of 128").
* schedule cosine: the panel entries of the reported-input table record no
  schedule (`schedule: null`). The cosine pattern is inherited from the explicit
  global statement of TeX line 506 ("we thus used cosine annealing for the
  remainder of the experiments"). That these supplementary experiments belong to
  that remainder is a disclosed external association assumption.
* evaluation: the CIFAR-10 test split, by name only.
* seeds unstated: whether a plotted value is one run or a mean is not printed.
* training-set size, evaluation crops and shake flags are not printed for this
  figure and are left undeclared. In particular the `B` of the normalization
  formula is not used, so raw and normalized coordinates are not converted into
  each other.
-/

namespace AdamW.Execution.Paper.Surfaces.S3Cifar

def sourceTableSha256 : String := "28b7590a3cc6dee87f2d08786cfbca257b8e49c14c95c716dff32b20a8c0ddd9"

/-- The epoch budgets of the three columns: 25, 100 and 400 epochs. -/
def budget : Fin 3 → ℚ := ![25, 100, 400]

/-- Initial learning rates shared by all six panels: the printed values 1/2, ...,
1/64 times the axis multiplier 0.01. This is the `S3C100Raw` axis. -/
def learningRate : Fin 6 → ℚ := S3C100Raw.learningRate

/-- Raw weight decay of the three first-row panels: the printed values 1/16, ...,
1 times the axis multiplier 0.001. This is the `S3C100Raw` axis. -/
def rawDecay : Fin 5 → ℚ := S3C100Raw.decay

/-- Normalized weight decay of the three second-row panels: the printed values
1/80, 1/40, 1/20, 1/10, 1/5, axis multiplier 1. -/
def normDecay : Fin 5 → ℚ := ![(1 / 80), (1 / 40), (1 / 20), (1 / 10), (1 / 5)]

def rawPanelId : Fin 3 → String := !["S3-C25-RAW", "S3-C100-RAW", "S3-C400-RAW"]

def normPanelId : Fin 3 → String := !["S3-C25-NORM", "S3-C100-NORM", "S3-C400-NORM"]

/-- Printed circle flags from node entry 6 of the pinned reported-input table.
The indices follow the same learning-rate rows and decay columns as `rawReadings`.
These flags record markers; they do not assert a ranking of the node values. -/
def rawCircled : Fin 3 → Fin 6 → Fin 5 → Bool :=
  ![![![false, false, false, true, true],
      ![false, false, false, true, true],
      ![false, false, true, true, true],
      ![false, false, false, true, true],
      ![false, false, false, true, false],
      ![false, false, false, false, false]],
    ![![false, false, true, true, false],
      ![false, false, true, false, false],
      ![false, false, true, true, false],
      ![false, false, true, true, false],
      ![false, false, true, true, false],
      ![false, false, true, false, false]],
    ![![false, true, true, false, false],
      ![false, false, true, false, false],
      ![false, true, true, false, false],
      ![true, true, true, false, false],
      ![false, true, false, false, false],
      ![false, true, false, false, false]]]

/-- Printed circle flags for the normalized panels, in the row and column order
of `normReadings`. No interpretation of marker order is assumed. -/
def normCircled : Fin 3 → Fin 6 → Fin 5 → Bool :=
  ![![![false, false, true, true, false],
      ![false, false, true, true, false],
      ![false, true, true, true, false],
      ![false, false, true, true, false],
      ![false, false, true, false, false],
      ![false, false, false, false, false]],
    ![![false, false, true, false, false],
      ![false, false, true, true, false],
      ![false, true, true, true, false],
      ![false, false, true, true, false],
      ![false, false, true, false, false],
      ![false, false, true, false, false]],
    ![![false, true, false, false, false],
      ![false, false, true, true, false],
      ![false, false, false, true, false],
      ![false, true, true, true, false],
      ![false, false, true, true, true],
      ![false, false, false, false, false]]]

def rawFile : Fin 3 → String :=
  !["sfig2_ADAMW_25nonorm.pdf", S3C100Raw.figureFile, "sfig2_ADAMW_400nonorm.pdf"]

def rawSha256 : Fin 3 → String :=
  !["ad09b2485c340347b3184cabb488c5edf7af2afd8a59a86b8925175e87a899e8", S3C100Raw.figureSha256,
    "78999646076b1667577c81d8e6d595547032c351f6dce42213bdec1abd3f55e3"]

def normFile : Fin 3 → String := !["sfig2_ADAMW_25.pdf", "sfig2_ADAMW_100.pdf", "sfig2_ADAMW_400.pdf"]

def normSha256 : Fin 3 → String :=
  !["0156681009a9c7d4fdd4daa9df2a5ff2c8e046cd9a710e9a06a28256d39914d4",
    "2e769038f09da2c1bafb458dd89647538f296904d51ec628813d866af2ba6d54",
    "8a991df85ffed1bb12036b69a9240f6470d1aaf85ca167d82e074611405ef0d6"]

/-- The meaning of a value of a panel with the given convention, declared decay
values and budget, over the given cells. The fields and their sources are listed
in the module comment. -/
def panelMeaning (convention : AdamW.ExperimentDesign.CoefficientConvention) (decays : List ℚ)
    (t : Fin 3) (domain : CellDomain) : MeasurementMeaning where
  metric := .top1
  unit := .percent
  method := .adamw
  conventions := some [convention]
  learningRates := .values (List.ofFn learningRate)
  decays := .values decays
  domain := domain
  plan := ⟨.epochs, some (budget t), some .finalEligible, none, none, some (budget t)⟩
  conditions := ⟨some 26, some 2, some 64, none, some 128, none, none, none, none, some .cosine⟩
  evaluation := cifar10Test
  seeds := .unstated

/-- First row: raw decay. -/
def rawMeaning (t : Fin 3) (domain : CellDomain) : MeasurementMeaning :=
  panelMeaning .rawDecay (List.ofFn rawDecay) t domain

/-- Second row: normalized decay. -/
def normMeaning (t : Fin 3) (domain : CellDomain) : MeasurementMeaning :=
  panelMeaning .normalizedDecay (List.ofFn normDecay) t domain

/-- A widened contour reading of a node (`contourReading`). -/
def widened (lower upper : ℚ) (ordered : lower ≤ upper) : Reading :=
  .figure lower upper ordered contourReading

/-- S3-C25-RAW (colour bar 3 to 9, band width 3/32). -/
def raw25Readings : Fin 6 → Fin 5 → Reading :=
  ![![widened (249 / 32) (129 / 16) (by norm_num), widened (249 / 32) (129 / 16) (by norm_num),
      widened (237 / 32) (123 / 16) (by norm_num), widened (57 / 8) (237 / 32) (by norm_num),
      widened (57 / 8) (237 / 32) (by norm_num)],
    ![widened (261 / 32) (135 / 16) (by norm_num), widened (249 / 32) (129 / 16) (by norm_num),
      widened (15 / 2) (249 / 32) (by norm_num), widened (225 / 32) (117 / 16) (by norm_num),
      widened (219 / 32) (57 / 8) (by norm_num)],
    ![widened (63 / 8) (261 / 32) (by norm_num), widened (15 / 2) (249 / 32) (by norm_num),
      widened (57 / 8) (237 / 32) (by norm_num), widened (27 / 4) (225 / 32) (by norm_num),
      widened (213 / 32) (111 / 16) (by norm_num)],
    ![widened (129 / 16) (267 / 32) (by norm_num), widened (63 / 8) (261 / 32) (by norm_num),
      widened (237 / 32) (123 / 16) (by norm_num), widened (27 / 4) (225 / 32) (by norm_num),
      widened (219 / 32) (57 / 8) (by norm_num)],
    ![widened (141 / 16) 100 (by norm_num), widened (267 / 32) (69 / 8) (by norm_num),
      widened (123 / 16) (129 / 16) (by norm_num), widened (111 / 16) (231 / 32) (by norm_num),
      widened (243 / 32) (63 / 8) (by norm_num)],
    ![widened (141 / 16) 100 (by norm_num), widened (141 / 16) 100 (by norm_num),
      widened (141 / 16) 100 (by norm_num), widened (129 / 16) (267 / 32) (by norm_num),
      widened (141 / 16) 100 (by norm_num)]]

/-- S3-C400-RAW (colour bar 3 to 5, band width 1/32). -/
def raw400Readings : Fin 6 → Fin 5 → Reading :=
  ![![widened (29 / 8) (119 / 32) (by norm_num), widened (55 / 16) (113 / 32) (by norm_num),
      widened (111 / 32) (115 / 32) (by norm_num), widened (33 / 8) (135 / 32) (by norm_num),
      widened (79 / 16) 100 (by norm_num)],
    ![widened (57 / 16) (117 / 32) (by norm_num), widened (7 / 2) (115 / 32) (by norm_num),
      widened (107 / 32) (55 / 16) (by norm_num), widened (31 / 8) 4 (by norm_num),
      widened (147 / 32) (75 / 16) (by norm_num)],
    ![widened (119 / 32) (61 / 16) (by norm_num), widened (109 / 32) (7 / 2) (by norm_num),
      widened (105 / 32) (27 / 8) (by norm_num), widened (113 / 32) (29 / 8) (by norm_num),
      widened (35 / 8) (143 / 32) (by norm_num)],
    ![widened (55 / 16) (113 / 32) (by norm_num), widened (105 / 32) (27 / 8) (by norm_num),
      widened (55 / 16) (113 / 32) (by norm_num), widened (29 / 8) (119 / 32) (by norm_num),
      widened (149 / 32) (19 / 4) (by norm_num)],
    ![widened (59 / 16) (121 / 32) (by norm_num), widened (109 / 32) (7 / 2) (by norm_num),
      widened (57 / 16) (117 / 32) (by norm_num), widened 4 (131 / 32) (by norm_num),
      widened (19 / 4) (39 / 8) (by norm_num)],
    ![widened (119 / 32) (61 / 16) (by norm_num), widened (55 / 16) (113 / 32) (by norm_num),
      widened (31 / 8) 4 (by norm_num), widened (157 / 32) 100 (by norm_num),
      widened (79 / 16) 100 (by norm_num)]]

/-- S3-C25-NORM (colour bar 3 to 9, band width 3/32). -/
def norm25Readings : Fin 6 → Fin 5 → Reading :=
  ![![widened (249 / 32) (129 / 16) (by norm_num), widened (237 / 32) (123 / 16) (by norm_num),
      widened (231 / 32) (15 / 2) (by norm_num), widened (57 / 8) (237 / 32) (by norm_num),
      widened (141 / 16) 100 (by norm_num)],
    ![widened (249 / 32) (129 / 16) (by norm_num), widened (237 / 32) (123 / 16) (by norm_num),
      widened (111 / 16) (231 / 32) (by norm_num), widened (111 / 16) (231 / 32) (by norm_num),
      widened (141 / 16) 100 (by norm_num)],
    ![widened (123 / 16) (255 / 32) (by norm_num), widened (111 / 16) (231 / 32) (by norm_num),
      widened (201 / 32) (105 / 16) (by norm_num), widened (27 / 4) (225 / 32) (by norm_num),
      widened (69 / 8) (285 / 32) (by norm_num)],
    ![widened (255 / 32) (33 / 4) (by norm_num), widened (123 / 16) (255 / 32) (by norm_num),
      widened (213 / 32) (225 / 32) (by norm_num), widened (219 / 32) (57 / 8) (by norm_num),
      widened (141 / 16) 100 (by norm_num)],
    ![widened (279 / 32) 100 (by norm_num), widened (255 / 32) (33 / 4) (by norm_num),
      widened (225 / 32) (117 / 16) (by norm_num), widened (117 / 16) (243 / 32) (by norm_num),
      widened (141 / 16) 100 (by norm_num)],
    ![widened (141 / 16) 100 (by norm_num), widened (141 / 16) 100 (by norm_num),
      widened (249 / 32) (129 / 16) (by norm_num), widened (141 / 16) 100 (by norm_num),
      widened (141 / 16) 100 (by norm_num)]]

/-- S3-C100-NORM (colour bar 3 to 5, band width 1/32). -/
def norm100Readings : Fin 6 → Fin 5 → Reading :=
  ![![widened (39 / 8) (159 / 32) (by norm_num), widened (75 / 16) (153 / 32) (by norm_num),
      widened (141 / 32) (9 / 2) (by norm_num), widened (145 / 32) (37 / 8) (by norm_num),
      widened (79 / 16) 100 (by norm_num)],
    ![widened (155 / 32) (79 / 16) (by norm_num), widened (73 / 16) (149 / 32) (by norm_num),
      widened (17 / 4) (139 / 32) (by norm_num), widened (137 / 32) (35 / 8) (by norm_num),
      widened (79 / 16) 100 (by norm_num)],
    ![widened (153 / 32) (157 / 32) (by norm_num), widened (139 / 32) (71 / 16) (by norm_num),
      widened (63 / 16) (129 / 32) (by norm_num), widened (33 / 8) (135 / 32) (by norm_num),
      widened (151 / 32) (77 / 16) (by norm_num)],
    ![widened (79 / 16) 100 (by norm_num), widened (9 / 2) (147 / 32) (by norm_num),
      widened 4 (33 / 8) (by norm_num), widened (127 / 32) (65 / 16) (by norm_num),
      widened (19 / 4) (155 / 32) (by norm_num)],
    ![widened (37 / 8) (151 / 32) (by norm_num), widened (37 / 8) (151 / 32) (by norm_num),
      widened (17 / 4) (139 / 32) (by norm_num), widened (9 / 2) (37 / 8) (by norm_num),
      widened (79 / 16) 100 (by norm_num)],
    ![widened (79 / 16) 100 (by norm_num), widened (75 / 16) (153 / 32) (by norm_num),
      widened (17 / 4) (139 / 32) (by norm_num), widened (79 / 16) 100 (by norm_num),
      widened (79 / 16) 100 (by norm_num)]]

/-- S3-C400-NORM (colour bar 3 to 5, band width 1/32). -/
def norm400Readings : Fin 6 → Fin 5 → Reading :=
  ![![widened (137 / 32) (35 / 8) (by norm_num), widened (27 / 8) (111 / 32) (by norm_num),
      widened (57 / 16) (117 / 32) (by norm_num), widened (115 / 32) (59 / 16) (by norm_num),
      widened (127 / 32) (65 / 16) (by norm_num)],
    ![widened (31 / 8) (127 / 32) (by norm_num), widened (121 / 32) (31 / 8) (by norm_num),
      widened (113 / 32) (29 / 8) (by norm_num), widened (111 / 32) (57 / 16) (by norm_num),
      widened (123 / 32) (63 / 16) (by norm_num)],
    ![widened (123 / 32) (63 / 16) (by norm_num), widened (29 / 8) (15 / 4) (by norm_num),
      widened (29 / 8) (15 / 4) (by norm_num), widened (109 / 32) (7 / 2) (by norm_num),
      widened (117 / 32) (15 / 4) (by norm_num)],
    ![widened (65 / 16) (133 / 32) (by norm_num), widened (57 / 16) (117 / 32) (by norm_num),
      widened (13 / 4) (107 / 32) (by norm_num), widened (105 / 32) (109 / 32) (by norm_num),
      widened (125 / 32) (129 / 32) (by norm_num)],
    ![widened (127 / 32) (65 / 16) (by norm_num), widened (29 / 8) (15 / 4) (by norm_num),
      widened (103 / 32) (53 / 16) (by norm_num), widened (107 / 32) (111 / 32) (by norm_num),
      widened (57 / 16) (117 / 32) (by norm_num)],
    ![widened (69 / 16) (141 / 32) (by norm_num), widened (119 / 32) (61 / 16) (by norm_num),
      widened (117 / 32) (15 / 4) (by norm_num), widened (31 / 8) (127 / 32) (by norm_num),
      widened (37 / 8) (151 / 32) (by norm_num)]]

/-- The three raw tables by budget; the 100-epoch table is `S3C100Raw.readings`. -/
def rawReadings : Fin 3 → Fin 6 → Fin 5 → Reading :=
  ![raw25Readings, S3C100Raw.readings, raw400Readings]

/-- The three normalized tables by budget. -/
def normReadings : Fin 3 → Fin 6 → Fin 5 → Reading :=
  ![norm25Readings, norm100Readings, norm400Readings]

/-- A raw-panel observation built from this module's data. It is used for 25 and
400 epochs; the 100-epoch raw panel is `S3C100Raw.observation`, unchanged. -/
def rawObservationAt (t : Fin 3) (a : Fin 6) (d : Fin 5) : ReportedObservation where
  location := ⟨paper, rawFile t, rawSha256 t,
    s!"{rawPanelId t}: learning-rate index {a.val}, decay index {d.val}"⟩
  meaning := rawMeaning t (node (learningRate a) (rawDecay d))
  reading := rawReadings t a d

/-- The raw node observations by budget. -/
def rawObservation : Fin 3 → Fin 6 → Fin 5 → ReportedObservation :=
  ![rawObservationAt 0, S3C100Raw.observation, rawObservationAt 2]

/-- The normalized node observations by budget. -/
def normObservation (t : Fin 3) (a : Fin 6) (d : Fin 5) : ReportedObservation where
  location := ⟨paper, normFile t, normSha256 t,
    s!"{normPanelId t}: learning-rate index {a.val}, decay index {d.val}"⟩
  meaning := normMeaning t (node (learningRate a) (normDecay d))
  reading := normReadings t a d

/-- Every raw observation carries the reading of its own panel and cell. -/
theorem rawObservation_reading (t : Fin 3) (a : Fin 6) (d : Fin 5) :
    (rawObservation t a d).reading = rawReadings t a d := by
  fin_cases t <;> rfl

/-- Every raw observation has the raw meaning of its own budget and node, the
reused 100-epoch observation included. -/
theorem rawObservation_meaning (t : Fin 3) (a : Fin 6) (d : Fin 5) :
    (rawObservation t a d).meaning = rawMeaning t (node (learningRate a) (rawDecay d)) := by
  fin_cases t <;> rfl

end AdamW.Execution.Paper.Surfaces.S3Cifar
