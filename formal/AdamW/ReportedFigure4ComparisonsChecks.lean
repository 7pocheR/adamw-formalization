import AdamW.ReportedFigure4Comparisons

/-! Regression declarations for the Figure 4 endpoint comparisons.
No command in this file authenticates the source or any historical execution. -/

namespace AdamW.ReportedFigure4ComparisonsChecks

open AdamW.Execution AdamW.Execution.Paper AdamW.ExperimentDesign
open AdamW.ReportedFigure4Comparisons

/-- The four additions reuse exactly the existing endpoint meaning. -/
example : f4LeftSgdwEnd.meaning =
    curveEndMeaning .top1 .sgdw decoupled cifar10Test 1800 ∧
    f4RightSgdwEnd.meaning = curveEndMeaning .top5 .sgdw decoupled imagenet32Test 150 ∧
    f4RightAdamwrEnd.meaning = curveEndMeaning .top5 .adamwr decoupled imagenet32Test 150 ∧
    f4RightSgdwrEnd.meaning = curveEndMeaning .top5 .sgdwr decoupled imagenet32Test 150 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Check the corrected inputs, including all four unchanged original observations. -/
example :
    f4LeftAdamEnd.reading.lower = (35449 / 10000 : ℚ) ∧
    f4LeftAdamEnd.reading.upper = (35737 / 10000 : ℚ) ∧
    f4LeftAdamwEnd.reading.lower = (31109 / 10000 : ℚ) ∧
    f4LeftAdamwEnd.reading.upper = (31397 / 10000 : ℚ) ∧
    f4RightAdamEnd.reading.lower = (17653 / 1000 : ℚ) ∧
    f4RightAdamEnd.reading.upper = (4449 / 250 : ℚ) ∧
    f4RightAdamwEnd.reading.lower = (39617 / 2500 : ℚ) ∧
    f4RightAdamwEnd.reading.upper = (1993 / 125 : ℚ) ∧
    f4LeftSgdwEnd.reading.lower = (29091 / 10000 : ℚ) ∧
    f4LeftSgdwEnd.reading.upper = (29379 / 10000 : ℚ) ∧
    f4RightSgdwEnd.reading.lower = (30959 / 2000 : ℚ) ∧
    f4RightSgdwEnd.reading.upper = (77883 / 5000 : ℚ) ∧
    f4RightAdamwrEnd.reading.lower = (9646 / 625 : ℚ) ∧
    f4RightAdamwrEnd.reading.upper = (155613 / 10000 : ℚ) ∧
    f4RightSgdwrEnd.reading.lower = (76479 / 5000 : ℚ) ∧
    f4RightSgdwrEnd.reading.upper = (154083 / 10000 : ℚ) := by decide +kernel

/-- Candidate lower minus baseline upper, and candidate upper minus baseline lower. -/
example :
    f4LeftAdamwEnd.reading.lower - f4LeftSgdwEnd.reading.upper = (173 / 1000 : ℚ) ∧
    f4LeftAdamwEnd.reading.upper - f4LeftSgdwEnd.reading.lower = (1153 / 5000 : ℚ) ∧
    f4RightAdamwEnd.reading.lower - f4RightSgdwEnd.reading.upper = (1351 / 5000 : ℚ) ∧
    f4RightAdamwEnd.reading.upper - f4RightSgdwEnd.reading.lower = (929 / 2000 : ℚ) ∧
    f4RightAdamwrEnd.reading.lower - f4RightSgdwrEnd.reading.upper = (253 / 10000 : ℚ) ∧
    f4RightAdamwrEnd.reading.upper - f4RightSgdwrEnd.reading.lower = (531 / 2000 : ℚ) ∧
    f4RightAdamwrEnd.reading.lower - f4RightAdamwEnd.reading.upper = (-319 / 625 : ℚ) ∧
    f4RightAdamwrEnd.reading.upper - f4RightAdamwEnd.reading.lower = (-571 / 2000 : ℚ) ∧
    f4RightSgdwrEnd.reading.lower - f4RightSgdwEnd.reading.upper = (-351 / 1250 : ℚ) ∧
    f4RightSgdwrEnd.reading.upper - f4RightSgdwEnd.reading.lower = (-89 / 1250 : ℚ) ∧
    f4RightAdamwrEnd.reading.lower - f4RightSgdwEnd.reading.upper = (-143 / 1000 : ℚ) ∧
    f4RightAdamwrEnd.reading.upper - f4RightSgdwEnd.reading.lower = (409 / 5000 : ℚ) := by
  decide +kernel

example :
    orderStatus f4LeftAdamwEnd.reading f4LeftSgdwEnd.reading = .above ∧
    orderStatus f4RightAdamwEnd.reading f4RightSgdwEnd.reading = .above ∧
    orderStatus f4RightAdamwrEnd.reading f4RightSgdwrEnd.reading = .above ∧
    orderStatus f4RightAdamwrEnd.reading f4RightAdamwEnd.reading = .below ∧
    orderStatus f4RightSgdwrEnd.reading f4RightSgdwEnd.reading = .below ∧
    orderStatus f4RightAdamwrEnd.reading f4RightSgdwEnd.reading = .undetermined := by
  decide +kernel

/-- Units, metrics and budgets must not be exchanged between panels. -/
example : f4LeftSgdwEnd.meaning.unit = .percent ∧
    f4RightSgdwEnd.meaning.unit = .percent ∧
    f4RightAdamwrEnd.meaning.unit = .percent ∧
    f4RightSgdwrEnd.meaning.unit = .percent ∧
    f4LeftSgdwEnd.meaning.unit.scale = (100 : ℚ) ∧
    f4RightAdamwrEnd.meaning.unit ≠ .fraction ∧
    f4LeftSgdwEnd.meaning.metric ≠ f4RightSgdwEnd.meaning.metric ∧
    f4LeftSgdwEnd.meaning.plan.endpointBudget ≠
      f4RightSgdwEnd.meaning.plan.endpointBudget := by decide +kernel

/-- Source identities and method meanings are retained independently. -/
example : f4LeftSgdwEnd.location.file = restartsFile ∧
    f4LeftSgdwEnd.location.sha256 = restartsSha ∧
    f4RightSgdwEnd.location.file = restartsImageNetFile ∧
    f4RightSgdwEnd.location.sha256 = restartsImageNetSha ∧
    f4RightAdamwrEnd.location.file = restartsImageNetFile ∧
    f4RightAdamwrEnd.location.sha256 = restartsImageNetSha ∧
    f4RightSgdwrEnd.location.file = restartsImageNetFile ∧
    f4RightSgdwrEnd.location.sha256 = restartsImageNetSha ∧
    f4RightAdamwrEnd.meaning ≠ f4RightAdamwEnd.meaning ∧
    f4RightSgdwrEnd.meaning ≠ f4RightSgdwEnd.meaning := by decide +kernel

/-- Neither a raw/normalized choice nor a coupled convention is inferred. -/
example : f4RightAdamwrEnd.meaning.conventions = some [.rawDecay, .normalizedDecay] ∧
    ¬ IfDeclared f4RightAdamwrEnd.meaning.conventions
      (fun cs => CoefficientConvention.l2 ∈ cs) := by decide +kernel

/-- `unstated` is still restricted: it rejects two equal seed labels. -/
example (seed : ℕ) : ¬ f4RightAdamwrEnd.meaning.seeds.Fits [seed, seed] := by
  simp [f4RightAdamwrEnd, curveEndMeaning, SeedConvention.Fits]

/-- No exact coordinate, horizon, endpoint rule, example list or seed list is added. -/
example : f4RightAdamwrEnd.meaning.learningRates = .count 1 ∧
    f4RightAdamwrEnd.meaning.decays = .count 1 ∧
    f4RightAdamwrEnd.meaning.plan.horizon = none ∧
    f4RightAdamwrEnd.meaning.plan.rule = none ∧
    f4RightAdamwrEnd.meaning.evaluation.examples = none ∧
    f4RightAdamwrEnd.meaning.seeds = .unstated := by decide +kernel

#check cifar_adamw_minus_sgdw
#check imagenet_adamw_minus_sgdw
#check imagenet_adamwr_minus_sgdwr
#check imagenet_adamwr_minus_adamw
#check imagenet_sgdwr_minus_sgdw
#check imagenet_adamwr_minus_sgdw
#check imagenet_adamwr_sgdw_undetermined
#check AdamW.Execution.Paper.r15_figure4_left
#check AdamW.Execution.Paper.r15_figure4_right

#print axioms cifar_adamw_minus_sgdw
#print axioms imagenet_adamw_minus_sgdw
#print axioms imagenet_adamwr_minus_sgdwr
#print axioms imagenet_adamwr_minus_adamw
#print axioms imagenet_sgdwr_minus_sgdw
#print axioms imagenet_adamwr_minus_sgdw
#print axioms imagenet_adamwr_sgdw_undetermined

end AdamW.ReportedFigure4ComparisonsChecks
