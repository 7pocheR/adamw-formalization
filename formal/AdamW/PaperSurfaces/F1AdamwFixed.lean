import AdamW.ExecutionPaperInputs

/-! Full widened cell readings from the pinned reported-input table.
These are conditional observations, not authenticated or replicated results.
Colour-scale censoring uses the percentage bounds 0 and 100. The contour
reading assumptions and unstated seed aggregation remain explicit premises.
-/

namespace AdamW.Execution.Paper.Surfaces.F1AdamwFixed

def sourceTableSha256 : String := "28b7590a3cc6dee87f2d08786cfbca257b8e49c14c95c716dff32b20a8c0ddd9"

def learningRate : Fin 11 → ℚ := ![(1 / 10), (1 / 20), (1 / 40), (1 / 80), (1 / 160), (1 / 320), (1 / 640), (1 / 1280), (1 / 2560), (1 / 5120), (1 / 10240)]

def decay : Fin 8 → ℚ := ![0, (1 / 32000), (1 / 16000), (1 / 8000), (1 / 4000), (1 / 2000), (1 / 1000), (1 / 500)]

def readings : Fin 11 → Fin 8 → Reading :=
  ![![.figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (55 / 8) 100 (by norm_num) contourReading, .figure (109 / 16) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (27 / 4) (111 / 16) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (51 / 8) (105 / 16) (by norm_num) contourReading, .figure (107 / 16) (55 / 8) (by norm_num) contourReading, .figure (53 / 8) (109 / 16) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (47 / 8) (97 / 16) (by norm_num) contourReading, .figure (49 / 8) (51 / 8) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (23 / 4) (95 / 16) (by norm_num) contourReading, .figure (27 / 4) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (49 / 8) (101 / 16) (by norm_num) contourReading, .figure (107 / 16) (55 / 8) (by norm_num) contourReading, .figure (105 / 16) (27 / 4) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (101 / 16) (13 / 2) (by norm_num) contourReading, .figure (53 / 8) (109 / 16) (by norm_num) contourReading, .figure (27 / 4) (111 / 16) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading]]

def observation (a : Fin 11) (d : Fin 8) : ReportedObservation where
  location := ⟨paper, "mADAMwithoutcosine.pdf", "0aa454e923c6e0d947ad3380b216fc573de9dc9ed4ee593f7cf6551174d818ff",
    s!"F1-ADAMW-FIXED: learning-rate index {a.val}, decay index {d.val}"⟩
  meaning := surface100 .adamw decoupled (List.ofFn learningRate)
    (List.ofFn decay) .fixed (node (learningRate a) (decay d))
  reading := readings a d

end AdamW.Execution.Paper.Surfaces.F1AdamwFixed
