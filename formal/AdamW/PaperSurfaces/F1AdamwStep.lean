import AdamW.ExecutionPaperInputs

/-! Full widened cell readings from the pinned reported-input table.
These are conditional observations, not authenticated or replicated results.
Colour-scale censoring uses the percentage bounds 0 and 100. The contour
reading assumptions and unstated seed aggregation remain explicit premises.
-/

namespace AdamW.Execution.Paper.Surfaces.F1AdamwStep

def sourceTableSha256 : String := "28b7590a3cc6dee87f2d08786cfbca257b8e49c14c95c716dff32b20a8c0ddd9"

def learningRate : Fin 11 → ℚ := ![(1 / 10), (1 / 20), (1 / 40), (1 / 80), (1 / 160), (1 / 320), (1 / 640), (1 / 1280), (1 / 2560), (1 / 5120), (1 / 10240)]

def decay : Fin 8 → ℚ := ![0, (1 / 32000), (1 / 16000), (1 / 8000), (1 / 4000), (1 / 2000), (1 / 1000), (1 / 500)]

def readings : Fin 11 → Fin 8 → Reading :=
  ![![.figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (55 / 8) 100 (by norm_num) contourReading, .figure (53 / 8) (109 / 16) (by norm_num) contourReading, .figure (109 / 16) 100 (by norm_num) contourReading, .figure (51 / 8) (53 / 8) (by norm_num) contourReading, .figure 6 (25 / 4) (by norm_num) contourReading, .figure (51 / 8) (105 / 16) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (25 / 4) (103 / 16) (by norm_num) contourReading, .figure (95 / 16) (99 / 16) (by norm_num) contourReading, .figure (25 / 4) (103 / 16) (by norm_num) contourReading, .figure (45 / 8) (47 / 8) (by norm_num) contourReading, .figure (11 / 2) (91 / 16) (by norm_num) contourReading, .figure (45 / 8) (93 / 16) (by norm_num) contourReading, .figure (99 / 16) (103 / 16) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (25 / 4) (103 / 16) (by norm_num) contourReading, .figure 6 (99 / 16) (by norm_num) contourReading, .figure (47 / 8) (97 / 16) (by norm_num) contourReading, .figure (89 / 16) (23 / 4) (by norm_num) contourReading, .figure (43 / 8) (89 / 16) (by norm_num) contourReading, .figure (81 / 16) (21 / 4) (by norm_num) contourReading, .figure (97 / 16) (25 / 4) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (49 / 8) (101 / 16) (by norm_num) contourReading, .figure (95 / 16) (49 / 8) (by norm_num) contourReading, .figure (91 / 16) (47 / 8) (by norm_num) contourReading, .figure (43 / 8) (89 / 16) (by norm_num) contourReading, .figure (81 / 16) (21 / 4) (by norm_num) contourReading, .figure (41 / 8) (85 / 16) (by norm_num) contourReading, .figure (95 / 16) (49 / 8) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (47 / 8) (97 / 16) (by norm_num) contourReading, .figure 6 (99 / 16) (by norm_num) contourReading, .figure (93 / 16) 6 (by norm_num) contourReading, .figure (43 / 8) (89 / 16) (by norm_num) contourReading, .figure (75 / 16) (79 / 16) (by norm_num) contourReading, .figure (21 / 4) (87 / 16) (by norm_num) contourReading, .figure (89 / 16) (23 / 4) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (97 / 16) (25 / 4) (by norm_num) contourReading, .figure (45 / 8) (93 / 16) (by norm_num) contourReading, .figure (11 / 2) (91 / 16) (by norm_num) contourReading, .figure (41 / 8) (43 / 8) (by norm_num) contourReading, .figure (81 / 16) (21 / 4) (by norm_num) contourReading, .figure (19 / 4) (79 / 16) (by norm_num) contourReading, .figure (11 / 2) (23 / 4) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (51 / 8) (53 / 8) (by norm_num) contourReading, .figure (97 / 16) (101 / 16) (by norm_num) contourReading, .figure (47 / 8) (97 / 16) (by norm_num) contourReading, .figure (43 / 8) (45 / 8) (by norm_num) contourReading, .figure (21 / 4) (11 / 2) (by norm_num) contourReading, .figure (79 / 16) (41 / 8) (by norm_num) contourReading, .figure (91 / 16) (95 / 16) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (55 / 8) 100 (by norm_num) contourReading, .figure (107 / 16) (111 / 16) (by norm_num) contourReading, .figure (105 / 16) (27 / 4) (by norm_num) contourReading, .figure (93 / 16) (97 / 16) (by norm_num) contourReading, .figure 5 (83 / 16) (by norm_num) contourReading, .figure (45 / 8) (47 / 8) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (107 / 16) (55 / 8) (by norm_num) contourReading, .figure (11 / 2) (23 / 4) (by norm_num) contourReading, .figure (107 / 16) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading]]

def observation (a : Fin 11) (d : Fin 8) : ReportedObservation where
  location := ⟨paper, "mADAMstepdrop.pdf", "bdb2741912b8c58336daaa1ed5badd8ca47a637e97575e884dba9ca6b87becaf",
    s!"F1-ADAMW-STEP: learning-rate index {a.val}, decay index {d.val}"⟩
  meaning := surface100 .adamw decoupled (List.ofFn learningRate)
    (List.ofFn decay) (.stepDropAt [30, 60, 80]) (node (learningRate a) (decay d))
  reading := readings a d

end AdamW.Execution.Paper.Surfaces.F1AdamwStep
