import AdamW.ExecutionPaperInputs

/-!
# SuppFigure 3, first row, middle column: AdamW with raw weight decay after 100 epochs

All thirty nodes of the panel `sfig2_ADAMW_100nonorm.pdf` (TeX line 1017, the
middle file of the first row of the figure at TeX lines 1014 to 1031), panel
S3-C100-RAW of the pinned reported-input table, with the widened bounds (node
entries 4 and 5); a missing upper bound is the percentage bound 100, not the
colour-bar maximum 5. These are conditional observations, not authenticated or
replicated results. The contour reading assumptions and the unstated seed
aggregation remain explicit premises. This is the raw-decay panel, not its
normalized second-row counterpart `sfig2_ADAMW_100.pdf`.

Coordinates are the actual axis values: the printed values times the axis
multipliers. Index `a` follows the vertical axis in the table's order (initial
learning rates 1/2, 1/4, 1/8, 1/16, 1/32, 1/64 times 0.01) and index `d` the
horizontal axis (weight decay 1/16, 1/8, 1/4, 1/2, 1 times 0.001).

Sources of the meaning fields (`panelMeaning`, which is `surface100` with the
raw-decay convention and the cosine pattern):

* metric Top-1 in percent, final value: caption, TeX line 1029 ("the final test
  Top-1 error on CIFAR-10").
* method AdamW with raw decay only: line 1029 ("first two rows for AdamW without
  and with normalized weight decay"), the first-row file name `..._100nonorm.pdf`
  (line 1017). Only the raw convention is admitted, not both decoupled ones.
* horizon 100 epochs, final value: line 1029 ("after different numbers of
  epochs (see columns)"), the panel title "AdamW on CIFAR-10 after 100 epochs",
  and line 982 ("18 times less epochs ... (see SuppFigure ..., top row,
  middle)").
* network 26 2x64d: line 1029.
* batch size 128: line 469.
* schedule cosine: not printed for this figure, and the panel entry of the
  reported-input table records no schedule (`schedule: null`). The cosine
  pattern is inherited from the explicit global statement of TeX line 506 ("we
  thus used cosine annealing for the remainder of the experiments"). That this
  supplementary experiment belongs to that remainder is an explicitly disclosed
  external association assumption.
* evaluation: the CIFAR-10 test split, by name only.
* seeds unstated: whether a plotted value is one run or a mean is not printed.
* training-set size, evaluation crops and shake flags are left undeclared.
-/

namespace AdamW.Execution.Paper.Surfaces.S3C100Raw

def sourceTableSha256 : String := "28b7590a3cc6dee87f2d08786cfbca257b8e49c14c95c716dff32b20a8c0ddd9"

def figureFile : String := "sfig2_ADAMW_100nonorm.pdf"

def figureSha256 : String := "752c4018f79f7072706677b0a9648ddeb56e631675b1c5c076b3ef041c32e726"

/-- Initial learning rates: the printed values 1/2, 1/4, 1/8, 1/16, 1/32, 1/64
times the axis multiplier 0.01. -/
def learningRate : Fin 6 → ℚ := ![(1 / 200), (1 / 400), (1 / 800), (1 / 1600), (1 / 3200), (1 / 6400)]

/-- Raw weight decay: the printed values 1/16, 1/8, 1/4, 1/2, 1 times the axis
multiplier 0.001. -/
def decay : Fin 5 → ℚ := ![(1 / 16000), (1 / 8000), (1 / 4000), (1 / 2000), (1 / 1000)]

/-- The raw decoupled convention only. -/
def rawConvention : Option (List AdamW.ExperimentDesign.CoefficientConvention) := some [.rawDecay]

/-- The meaning of a value of the panel over the given cells: `surface100` for
AdamW with raw decay, the panel's complete coordinate sets and the cosine
pattern by TeX line 506. -/
def panelMeaning (domain : CellDomain) : MeasurementMeaning :=
  surface100 .adamw rawConvention (List.ofFn learningRate) (List.ofFn decay) .cosine domain

def readings : Fin 6 → Fin 5 → Reading :=
  ![![.figure (79 / 16) 100 (by norm_num) contourReading, .figure (75 / 16) (77 / 16) (by norm_num) contourReading, .figure (67 / 16) (137 / 32) (by norm_num) contourReading, .figure (67 / 16) (137 / 32) (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading],
    ![.figure (79 / 16) 100 (by norm_num) contourReading, .figure (75 / 16) (153 / 32) (by norm_num) contourReading, .figure (33 / 8) (135 / 32) (by norm_num) contourReading, .figure (37 / 8) (151 / 32) (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading],
    ![.figure (79 / 16) 100 (by norm_num) contourReading, .figure (143 / 32) (73 / 16) (by norm_num) contourReading, .figure (63 / 16) (129 / 32) (by norm_num) contourReading, .figure (67 / 16) (137 / 32) (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading],
    ![.figure (79 / 16) 100 (by norm_num) contourReading, .figure (35 / 8) (143 / 32) (by norm_num) contourReading, .figure (61 / 16) (63 / 16) (by norm_num) contourReading, .figure (127 / 32) (65 / 16) (by norm_num) contourReading, .figure (153 / 32) (39 / 8) (by norm_num) contourReading],
    ![.figure (79 / 16) 100 (by norm_num) contourReading, .figure (69 / 16) (141 / 32) (by norm_num) contourReading, .figure (137 / 32) (35 / 8) (by norm_num) contourReading, .figure 4 (131 / 32) (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading],
    ![.figure (79 / 16) 100 (by norm_num) contourReading, .figure (153 / 32) (39 / 8) (by norm_num) contourReading, .figure (17 / 4) (139 / 32) (by norm_num) contourReading, .figure (151 / 32) (77 / 16) (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading]]

def observation (a : Fin 6) (d : Fin 5) : ReportedObservation where
  location := ⟨paper, figureFile, figureSha256,
    s!"S3-C100-RAW: learning-rate index {a.val}, decay index {d.val}"⟩
  meaning := panelMeaning (node (learningRate a) (decay d))
  reading := readings a d

end AdamW.Execution.Paper.Surfaces.S3C100Raw
