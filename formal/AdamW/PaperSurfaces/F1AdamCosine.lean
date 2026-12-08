import AdamW.ExecutionPaperInputs

/-! Full widened cell readings from the pinned reported-input table.
These are conditional observations, not authenticated or replicated results.
Colour-scale censoring uses the percentage bounds 0 and 100. The contour
reading assumptions and unstated seed aggregation remain explicit premises.
-/

namespace AdamW.Execution.Paper.Surfaces.F1AdamCosine

def sourceTableSha256 : String := "28b7590a3cc6dee87f2d08786cfbca257b8e49c14c95c716dff32b20a8c0ddd9"

def learningRate : Fin 11 → ℚ := ![(1 / 10), (1 / 20), (1 / 40), (1 / 80), (1 / 160), (1 / 320), (1 / 640), (1 / 1280), (1 / 2560), (1 / 5120), (1 / 10240)]

def decay : Fin 8 → ℚ := ![0, (1 / 32000), (1 / 16000), (1 / 8000), (1 / 4000), (1 / 2000), (1 / 1000), (1 / 500)]

def readings : Fin 11 → Fin 8 → Reading :=
  ![![.figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (109 / 16) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure 6 (25 / 4) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (95 / 16) (49 / 8) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (87 / 16) (91 / 16) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (93 / 16) (97 / 16) (by norm_num) contourReading, .figure 6 (25 / 4) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (41 / 8) (43 / 8) (by norm_num) contourReading, .figure (79 / 16) (41 / 8) (by norm_num) contourReading, .figure (41 / 8) (43 / 8) (by norm_num) contourReading, .figure (91 / 16) (95 / 16) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (81 / 16) (21 / 4) (by norm_num) contourReading, .figure 5 (83 / 16) (by norm_num) contourReading, .figure (79 / 16) (41 / 8) (by norm_num) contourReading, .figure (19 / 4) 5 (by norm_num) contourReading, .figure (83 / 16) (87 / 16) (by norm_num) contourReading, .figure (23 / 4) 6 (by norm_num) contourReading, .figure (53 / 8) (109 / 16) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (89 / 16) (23 / 4) (by norm_num) contourReading, .figure (11 / 2) (23 / 4) (by norm_num) contourReading, .figure (77 / 16) 5 (by norm_num) contourReading, .figure (77 / 16) (81 / 16) (by norm_num) contourReading, .figure (79 / 16) (41 / 8) (by norm_num) contourReading, .figure (41 / 8) (85 / 16) (by norm_num) contourReading, .figure (87 / 16) (45 / 8) (by norm_num) contourReading, .figure (23 / 4) (95 / 16) (by norm_num) contourReading],
    ![.figure (51 / 8) (105 / 16) (by norm_num) contourReading, .figure 6 (99 / 16) (by norm_num) contourReading, .figure (47 / 8) (97 / 16) (by norm_num) contourReading, .figure (23 / 4) (95 / 16) (by norm_num) contourReading, .figure (43 / 8) (45 / 8) (by norm_num) contourReading, .figure (43 / 8) (45 / 8) (by norm_num) contourReading, .figure 5 (83 / 16) (by norm_num) contourReading, .figure (41 / 8) (85 / 16) (by norm_num) contourReading],
    ![.figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (51 / 8) (105 / 16) (by norm_num) contourReading, .figure (47 / 8) (97 / 16) (by norm_num) contourReading, .figure (85 / 16) (11 / 2) (by norm_num) contourReading]]

def observation (a : Fin 11) (d : Fin 8) : ReportedObservation where
  location := ⟨paper, "fig1_ADAMwithcosine.pdf", "f08d296630ef6fc0e75dc8c98ca9672e92ffc335d0efc12734be9463a9a4e8fe",
    s!"F1-ADAM-COSINE: learning-rate index {a.val}, decay index {d.val}"⟩
  meaning := surface100 .adam coupled (List.ofFn learningRate)
    (List.ofFn decay) .cosine (node (learningRate a) (decay d))
  reading := readings a d

end AdamW.Execution.Paper.Surfaces.F1AdamCosine
