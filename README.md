# AdamW: a formal companion

[**Read the interactive annotated paper**](https://7pocher.github.io/adamw-formalization/)
· [Annotated PDF](https://7pocher.github.io/adamw-formalization/adamw-formalization-annotated.pdf)
· [Formal sources](formal/)

This companion to Ilya Loshchilov and Frank Hutter’s
[*Decoupled Weight Decay Regularization*](https://arxiv.org/abs/1711.05101v3)
expresses the paper’s mathematical arguments, experimental quantities and
deductions in Lean. It makes explicit which conclusions follow mathematically,
which depend on reported measurements, and which require further assumptions
about an implementation or experimental execution.

The interactive reader connects 214 annotated passages to formal statements,
proofs and explanations. Each annotation distinguishes **formal translation**
of a passage from the **formal connections** established between statements.
The two assessments have separate filters. The reader includes the relevant
Lean sources, so readers can inspect a definition or theorem without installing
Lean.

## What is formalized

- **Optimizer definitions and equivalence.** The development states the Adam
  and AdamW recurrences, proves trajectory equivalence between suitably scaled
  L2 regularization and weight decay for standard SGD under specified conditions,
  and proves the corresponding universal equivalence fails for Adam.
- **Schedules, normalization and Bayesian arguments.** Results retain their
  parameter, model and approximation assumptions explicitly.
- **Deductions from reported experiments.** Definitions specify measurements,
  aggregation, checkpoint selection and comparison rules. Theorems derive
  quantitative consequences from the supplied surfaces and curves, while
  counterexamples identify stronger conclusions those observations do not imply.
- **A separately designated modern implementation.** Lean/TorchLean components
  relate optimizer updates and returned measurements to their formal meanings,
  with explicit assumptions about native operations and execution evidence.

Useful source entry points:

| Topic | Lean source |
|---|---|
| Optimizer definitions | [Optimizer](formal/AdamW/Optimizer.lean) |
| Adam and AdamW inequivalence | [AdamInequivalence](formal/AdamW/AdamInequivalence.lean) |
| Scheduled SGD correspondence | [SGDScheduledTransport](formal/AdamW/SGDScheduledTransport.lean) |
| Paper arguments and their dependencies | [PaperArguments](formal/AdamW/PaperArguments.lean) |
| Meaning of reported observations | [ExecutionReported](formal/AdamW/ExecutionReported.lean) |
| Conditional experimental comparisons | [ReportedPerformanceComparisons](formal/AdamW/ReportedPerformanceComparisons.lean) |
| Program execution and measurement relation | [ModernClassifierExecutionEvidence](formal/ModernClassifierExecutionEvidence.lean) |

## Scope of the guarantees

A checked proof establishes its formal conclusion under its stated hypotheses.
Reported observations remain premises about the historical experiments. This
companion does not authenticate those experiments or establish that every
natural-language passage has been translated faithfully. The reader identifies
partial translations, assumptions, missing evidence and unproved connections.

The separately implemented synthetic classifier example completed one pass on
one image at zero learning rate. That execution establishes a bounded runtime
example; the full historical training experiment and the distinct six-file
production experiment remain outside the demonstrated execution scope.

## Source version and verification

The scientific source snapshot was checked on **October 27, 2026**, with **all
366 compiler targets passing**: 365 project modules and their generated audit.
The exhaustive audit inspected 37,857 project constants, including private
constants, and found only the standard Lean axioms `propext`, `Classical.choice`
and `Quot.sound`. Two annotation modules were checked separately on October 28.
The reader contains the October 30 annotation edition.

For this publication, all 365 current project sources, both annotation modules
and all 868 dependency sources were compared with their checked manifests.
The original proof bodies are unchanged. The full proof compilation was not
repeated during publication. See the [verification summary](verification/checked-source-summary.json),
[source manifest](verification/source-manifest.json), and
[reader integrity record](verification/reader-integrity.json).

## Check or build locally

Python 3 can check source integrity, import coverage and reader assets without
installing Lean:

```sh
python3 scripts/check_snapshot.py
```

With [elan](https://github.com/leanprover/elan) installed, Lake selects the pinned
Lean toolchain. From the repository root:

```sh
lake exe cache get
lake build
```

The build includes the full selected project and dependency source closure.
It can require substantial memory and time. It checks Lean declarations and
proofs; it does not launch training experiments or build a native GPU backend.

Pins are retained in `lean-toolchain` and `lake-manifest.json`: Lean
`v4.34.0-rc1`, Mathlib `ffbfefaec67d01d561affd800125a281db8bb7f3`,
TorchLean `1c08e752b722e3fd331bb487253ec5880ca0703c`, and FloatLib
`1f5771b3e36a98f17fcac2c6d76aaa024b36aa37`. The selected TorchLean and FloatLib
sources are included, with their compatibility changes already applied.

## Attribution

Formal companion: [Junyu Ren](https://jy332433.github.io/).
Original paper: Ilya Loshchilov and Frank Hutter, ICLR 2019.
The annotated paper retains the original authors’ text and attribution; it is a
separate scholarly companion and does not imply their endorsement.

TorchLean and FloatLib retain their respective [MIT licenses](licenses/).
Those licenses apply to the corresponding third-party sources, not to the
original paper. Mathlib and Lean retain their own upstream licenses.
