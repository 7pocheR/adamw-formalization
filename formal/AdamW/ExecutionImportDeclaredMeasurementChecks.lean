import AdamW.ExecutionImportDeclaredMeasurementCrossedChecks

/-!
# Checks of the declared measurement import

`readDeclaredMeasurement` evaluated on encoded Expected and Observed bytes. The existing
round-trip lemmas and checked reader equalities connect the bytes to typed documents. Source
checks and rank projections are proved separately; the measurement checks reuse those results
to evaluate the seed map and the existing `MeasurementMeaning.quantity` in the kernel.
All capture records are synthetic: the existing one-cell observation, and new
documents whose captures are the synthetic epoch-2 payload with explicit synthetic pass names.
No paper measurement or execution evidence is involved.

* One run (existing one-cell fixture): the meaning that states the declared coordinates, plan,
  conditions and evaluation examples gives the final top-1 rate 3/4. Another declared rate,
  another endpoint budget and a mean over two seeds give no quantity; so do a rejected
  observation and an undeclared seed identifier. The same run supplied twice is imported twice,
  under execution identifiers 1 and 2 with seed 0, and both the `unstated` and `single` seed
  conventions reject it.
* Two seeds, one cell: seed identifiers `seed` and `seed2` are declared in the Expected document,
  designated seeds 0 and 1, and observed with `manualSeed` words 0 and 1.0. Two runs with equal
  prediction tables and execution identifiers 10 and 11 are both retained, with mean 3/4. A
  reused identifier is imported and then rejected by the quantity; a repeated seed is rejected
  by the `unstated` convention. A `seed2` run whose segment names the seed-0 context is rejected.
* Two seeds, two cells: the predictions cross (seed 0: 3/4 at rate 0.1, 1/2 at rate 0.2; seed 1:
  1/2 and 3/4). The quantity averages each cell before minimizing: min(5/8, 5/8) = 5/8. Each
  run alone gives 1/2, and the mean of those per-run minima, 1/2, differs from 5/8.
-/
