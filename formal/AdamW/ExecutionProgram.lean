import AdamW.Source
import AdamW.ExperimentDesign
import AdamW.Lua.AdamSyntax
import AdamW.Lua.SGDSyntax
import AdamW.Lua.Defaults

/-!
# Designated program, input, environment and options

An empirical result of the paper's experiments is the outcome of running a
designated program on a designated input in a designated environment under a
configuration, with the remaining choices made by random draws and by the
machine. This module defines the program, the input, the environment and the
configuration of one training run. The choices, the run itself and the
execution relation are defined in the run module.

* `SourcePin` identifies pinned source bytes by path and SHA-256 digest.
  `releasedSource` is the released tree of `loshchil/AdamW-and-SGDW` at
  revision `0ae5185b3c655e45cc249adaca4457cd881874cc`. A digest identifies
  bytes; it establishes neither that they were executed nor what they compute.
* `Options` is the configuration of one run: every value of the released
  option parser (opts.lua) that a pinned file reads, and `backend`, typed;
  `Options.network` is its projection onto the network values that the model
  files and the evaluation read. `Options.Interpreted`
  is the domain of the interpreted trainer (the cosine branch, a training
  run from the first epoch without resumption), and `Options.MatchesConditions` compares the
  declared conditions of an experiment design with the options.
* `Input` is the dataset object: training examples with identifiers and
  labels, the existing `EvaluationSet` of the test examples, the identity of
  the image bytes and the declared preprocessing. Image contents enter a run
  only through the network semantics of the execution context, which reads
  the network view `Input.networkView` (no test labels).
* `Environment C` is the numerical operation configuration on a carrier `C`:
  the existing `Source.NumericOps C` for the optimizer arithmetic, a
  `ScalarLibrary C` for the library members called by the trainer control, and
  identity strings for the arithmetic, the libraries and the device.
  `realEnvironment` is the real idealization. A finite machine arithmetic is a
  different carrier with different operations; nothing here identifies the two.
* `Program` pairs the pinned source with the interpretation of its interpreted
  parts: for each optimizer branch the pinned optimizer source text with its
  parsed callback (`Lua.adamSource` and `Lua.adamFunction` for the Adam
  branches), the `Source` assignment syntax that interprets one optimizer call
  in any environment, the trainer control `controlCall`, and an identity
  string for this interpretation, which is part of the program key. The
  network computation of the model files is not part of the program; it is
  the network semantics of the execution context (run module). The decoupled
  Adam branches use the existing `Source.adamWProgram`, the coupled branch uses
  `adamL2Program`; the stochastic gradient branches use `sgdSyntax` and the
  pinned SGD callback. The agreement of the parsed callback's
  exact-real interpretation with the syntax in `realEnvironment` is proved in
  modules on the parsed Adam and SGD callbacks; agreement in mixed-format
  machine arithmetic is not established.

Real-idealization links: each coordinate of one optimizer call of
`releasedProgram` in `realEnvironment` is the corresponding coordinate of
`sourceAdamStep` (`optimizerCall_real_decoupled` and
`optimizerCall_real_coupled`), and the annealed control is
`sourceScheduleStep` with the rate `learningRate * cosineMultiplier` and the
normalized current decay `sourceNormalizedDecay` (`annealedState_real`,
`scheduledRate_real`, `controlCall_real_normalized`). The machine semantics of
the released Lua and Torch operations is not established here; the operations
of an environment are parameters.
-/

namespace AdamW.Execution

open ExperimentComparisons ExperimentDesign

/-! ## Source identity -/

/-- A file of a pinned source revision: its path in the revision and the
SHA-256 digest of its bytes, written as 64 lowercase hexadecimal digits. -/
structure PinnedFile where
  path : String
  sha256 : String
  deriving DecidableEq, Repr

/-- Identity of pinned source bytes: repository, revision and files. -/
structure SourcePin where
  repository : String
  revision : String
  files : List PinnedFile
  deriving DecidableEq, Repr

/-- The released tree of `loshchil/AdamW-and-SGDW` at revision
`0ae5185b3c655e45cc249adaca4457cd881874cc`: every file with its digest. -/
def releasedSource : SourcePin where
  repository := "https://github.com/loshchil/AdamW-and-SGDW"
  revision := "0ae5185b3c655e45cc249adaca4457cd881874cc"
  files :=
    [⟨"LICENSE", "1a31643f5313fd0cb2623d085ea3c4fcc0bf795ebe3294f75e9ce57a9d98e2b7"⟩,
     ⟨"README.md", "34c337760cafd67e4599cea77e1bf70f36d6e58520b3cf1a090d4c25edac1286"⟩,
     ⟨"UPDATETORCHFILES/adam.lua",
       "1ee580fd7fe19a9dbad9c0e3df6ea1b5480963b44b3387624b015b4dcfe7f21d"⟩,
     ⟨"UPDATETORCHFILES/readme.txt",
       "b889f959155cb0b5effe861717b8cba23f2b3bb794479c921ccaef05ef3922d0"⟩,
     ⟨"UPDATETORCHFILES/sgd.lua",
       "06cbfeff162a845aead5295b9840d434bc70ae0cda49b46fd208e021bcd73697"⟩,
     ⟨"checkpoints.lua", "c89f11f72266e3d33f950d63a8e7c91b8a87a84585d3b782d5278021d5780b38"⟩,
     ⟨"dataloader.lua", "3931ad074d6fca519df54dd742779e6a50b627dec5f46ec8fb7eb135565fa18c"⟩,
     ⟨"datasets/README.md", "03c06c506a2a77e83cc4aa1b82d229275f559804e0771f945571079fe9774ffd"⟩,
     ⟨"datasets/cifar10-gen.lua",
       "ae18ef1e7fc511f602e8cf792840846e30e1552c45ff32a04d1a193e539e769c"⟩,
     ⟨"datasets/cifar10.lua", "2c645a932891eb98a83f12cf7555bb841afb406a327aa275704a5ed25d8931ac"⟩,
     ⟨"datasets/cifar100-gen.lua",
       "69345a8d44e569ab88c4674ee6977be6a2e665fef022a271fc420d51626752ae"⟩,
     ⟨"datasets/cifar100.lua", "587d1460e2184df1ec569f3d0cd37aaa5e804eed0e69fc1f7c3868f4a40f04ba"⟩,
     ⟨"datasets/imagenet-gen.lua",
       "4b8038f0dfac2e4dad90e38db057aa25424e593406d3d2e0f89a0e1ed7c9bfdf"⟩,
     ⟨"datasets/imagenet.lua", "c1b7a18a1c9923c5ff361c0b5181825cf73db07f3a57df37ac448f0cd0e9604b"⟩,
     ⟨"datasets/imagenet32-gen.lua",
       "ebda2352cc168c661f977deef5cd2c374cdc476e098548ce645e620bfff7bbc4"⟩,
     ⟨"datasets/imagenet32.lua",
       "9ee7ec211fe3b108c22a1723aed359c6e1678877eb127a1bdb24050a5dd6aec7"⟩,
     ⟨"datasets/init.lua", "70868ba18425092f9a244086d4c441e476684b2314f1dd2903f87861e2ca1af8"⟩,
     ⟨"datasets/transforms.lua",
       "71f787f50e3d540ad81bf3c6488812254018174977eb45a9e621b54b7e70eb93"⟩,
     ⟨"main.lua", "efad0eed2b1fff5050ebe6ff030c90b0d930244a8848bbee51d685cb579f00e6"⟩,
     ⟨"models/init.lua", "bf1c24dfd664baf510f5bab3566927f10c44948695c749a4dd337019cb735c64"⟩,
     ⟨"models/mulconstantslices.lua",
       "3cab2de55004e990eaa621da7a11435d711a5448c2ec70275dca654d66e0b811"⟩,
     ⟨"models/shakeshake.lua", "908fe2b84ce0a4bc619fe2377478db4bda79eba1c7ffab1c35bf9d291bcb2a13"⟩,
     ⟨"models/shakeshakeblock.lua",
       "1f4aba54ab551ee20726eb6b6616b7e07e5c73743e29a170f98e2f96892772db"⟩,
     ⟨"opts.lua", "08e603bd0b67709a2e6af0410158e26d581fca56d0ce90c5ec3b2213dfdf0546"⟩,
     ⟨"train.lua", "e9929b02dab1600ddedffc9939a80f5b9fdf529175636e30ddd47a5ce2f72a16"⟩]

/-- The model definition files of the released tree. Their network, criterion
and random-coefficient computation is not interpreted here: it enters a run as
the network semantics of the execution context, under the external premise
that the physical run of these files computes that semantics. -/
def releasedModel : List String :=
  ["models/init.lua", "models/shakeshake.lua", "models/shakeshakeblock.lua",
    "models/mulconstantslices.lua"]

/-! ## Options of one run -/

/-- The optimizer branch selected by the option `algorithmType`: `SGD`,
`SGDdec`, `SGDW`, `ADAM`, `ADAMdec` or `ADAMW`. -/
inductive AlgorithmType where
  | sgd
  | sgdDecoupled
  | sgdw
  | adam
  | adamDecoupled
  | adamw
  deriving DecidableEq, Repr

namespace AlgorithmType

/-- The option string that selects the branch. -/
def optionName : AlgorithmType → String
  | sgd => "SGD"
  | sgdDecoupled => "SGDdec"
  | sgdw => "SGDW"
  | adam => "ADAM"
  | adamDecoupled => "ADAMdec"
  | adamw => "ADAMW"

/-- Coefficient convention of the `weightDecay` option under the branch: added
to the update vector (`l2`), applied as the current decay `multiplier * wd`
(`rawDecay`), or applied as `multiplier * wd / (trainSize * Te) ^ (1/2)`
(`normalizedDecay`). -/
def convention : AlgorithmType → CoefficientConvention
  | sgd => .l2
  | adam => .l2
  | sgdDecoupled => .rawDecay
  | adamDecoupled => .rawDecay
  | sgdw => .normalizedDecay
  | adamw => .normalizedDecay

end AlgorithmType

/-- The datasets of the option `dataset`. -/
inductive Dataset where
  | imagenet
  | cifar10
  | cifar100
  | imagenet32
  deriving DecidableEq, Repr

/-- The values of the option `backend`. -/
inductive Backend where
  | cudnn
  | cunn
  deriving DecidableEq, Repr

/-- The values of the option `cudnn`: the convolution algorithm selection mode. -/
inductive CudnnMode where
  | fastest
  | default
  | deterministic
  deriving DecidableEq, Repr

/-- The values of the option `precision`: the tensor type of the network. -/
inductive Precision where
  | single
  | double
  | half
  deriving DecidableEq, Repr

/-- The values of the option `lrShape`: the trainer branch that sets the
learning rate. -/
inductive LrShape where
  | multistep
  | cosine
  deriving DecidableEq, Repr

/-- The configuration of one run: every value of the released option parser
(opts.lua) that a pinned file reads, after the parser's defaults and
conversions, and `backend`, which the parser accepts and no pinned file reads.
The optimizer and schedule: `algorithmType`, `LR`, `weightDecay`, `momentum`,
`LRdec` (`annealing`, false exactly for the string `'false'`), `Te` and `Tmult`
(natural numbers here, although the parser accepts any number), `epochNumber`
(`startEpoch`), `nEpochs` (`finalEpoch`, after the dataset default),
`batchSize`, `manualSeed`, `lrShape` and `nCycles`. The network and data:
`dataset`, `netType`, `depth`, `widenFactor`, `shortcutType` (after the dataset
default), `forwardShake`, `backwardShake` and `shakeImage` (true exactly for
the string `'true'`), `tenCrop`, `nThreads`, `nClasses`. The machine: `cudnn`,
`precision`, `nGPU`, `backend`. The run mode: `testOnly`,
`resume`, `retrain`, `optnet`, `shareGradInput`, `resetClassifier`, and the
run index `irun` (`runIndex`), which only names output files. The paths
`data`, `gen` and `save` locate files and are not part of the configuration;
the input and the outputs are designated separately. The seed is one field
among others: it does not determine the choices of a run. -/
structure Options where
  algorithm : AlgorithmType
  learningRate : ℚ
  weightDecay : ℚ
  momentum : ℚ
  annealing : Bool
  initialPeriod : ℕ
  periodMultiplier : ℕ
  startEpoch : ℕ
  finalEpoch : ℕ
  batchSize : ℕ
  seed : ℕ
  lrShape : LrShape
  nCycles : ℕ
  dataset : Dataset
  netType : String
  depth : ℕ
  widenFactor : ℕ
  shortcutType : String
  forwardShake : Bool
  backwardShake : Bool
  shakeImage : Bool
  tenCrop : Bool
  nThreads : ℕ
  nClasses : ℕ
  cudnn : CudnnMode
  precision : Precision
  nGPU : ℕ
  backend : Backend
  testOnly : Bool
  resume : String
  retrain : String
  optnet : Bool
  shareGradInput : Bool
  resetClassifier : Bool
  runIndex : ℕ
  deriving DecidableEq, Repr

namespace Options

/-- The number of epochs that `main.lua` runs: `epoch = startEpoch, ..., nEpochs`. -/
def epochCount (o : Options) : ℕ := o.finalEpoch + 1 - o.startEpoch

/-- The options for which the trainer control of this module is the released
trainer's: the cosine branch (`lrShape = cosine`, `learningRateCosineSGDR`),
a training run (`testOnly` false) from the first epoch (`epochNumber = 1`, so
that the epoch label of a checkpoint is the number of trained epochs), no
resumption from a checkpoint, no retraining from a stored model and no
classifier reset. The `multistep` branch, the test-only path, later start
epochs and resumption are not interpreted; a run under other options has no
log. -/
def Interpreted (o : Options) : Prop :=
  o.lrShape = .cosine ∧ o.testOnly = false ∧ o.startEpoch = 1 ∧ o.resume = "none" ∧
    o.retrain = "none" ∧ o.resetClassifier = false

instance (o : Options) : Decidable o.Interpreted :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Method labels of the experiment definitions that a run with these options
may carry: the optimizer family and the decoupling are those of the branch;
the warm-restart labels also require the annealed schedule. Whether a restart
occurs within the run is not inspected: with `Te` at least the number of
epochs the annealed run has no restart and still admits the warm-restart
labels, and an annealed run with restarts admits the labels without them. -/
def admits (o : Options) : Method → Bool
  | .adam => decide (o.algorithm = .adam)
  | .adamw => decide (o.algorithm = .adamDecoupled ∨ o.algorithm = .adamw)
  | .adamwr => decide (o.algorithm = .adamDecoupled ∨ o.algorithm = .adamw) && o.annealing
  | .sgd => decide (o.algorithm = .sgd)
  | .sgdw => decide (o.algorithm = .sgdDecoupled ∨ o.algorithm = .sgdw)
  | .sgdwr => decide (o.algorithm = .sgdDecoupled ∨ o.algorithm = .sgdw) && o.annealing

/-- Declared method and coefficient convention agree with the options. -/
def Declares (o : Options) (method : Method) (convention : CoefficientConvention) : Prop :=
  o.admits method = true ∧ o.algorithm.convention = convention

instance (o : Options) (method : Method) (convention : CoefficientConvention) :
    Decidable (o.Declares method convention) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The schedule that the interpreted trainer branch applies: the cosine
schedule with warm restarts and the options `Te` and `Tmult` when `LRdec` is
not `'false'`, and otherwise the constant rate `LR`. -/
def scheduleDeclaration (o : Options) : ScheduleDeclaration :=
  if o.annealing then .cosine o.initialPeriod o.periodMultiplier else .fixed

/-- The declared conditions of an experiment design agree with the options
and the number of training examples: the shake-shake network
(models/shakeshake.lua) with the declared depth, two residual branches, first
residual stage width `16 * widenFactor`, the declared batch size, one
evaluation crop (ten with `tenCrop`), the declared shake options, and the
schedule of the interpreted trainer branch. -/
def MatchesConditions (o : Options) (trainingExamples : ℕ) (c : DeclaredConditions) : Prop :=
  o.netType = "shakeshake" ∧ c.depth = o.depth ∧ c.residualBranches = 2 ∧
    c.firstBlockWidth = 16 * o.widenFactor ∧ c.trainingExamples = trainingExamples ∧
    c.batchSize = o.batchSize ∧ c.evaluationCrops = (if o.tenCrop then 10 else 1) ∧
    c.forwardShake = o.forwardShake ∧ c.backwardShake = o.backwardShake ∧
    c.shakeImage = o.shakeImage ∧ c.schedule = o.scheduleDeclaration

instance (o : Options) (trainingExamples : ℕ) (c : DeclaredConditions) :
    Decidable (o.MatchesConditions trainingExamples c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

end Options

/-- The values of the configuration that the model files and the evaluation
read: `dataset`, `netType`, `depth`, `widenFactor`, `shortcutType`, the three
shake options and `batchSize` (models/shakeshake.lua, which passes the batch
size to the blocks for the shapes of the shake coefficients), `nClasses`,
`optnet`, `shareGradInput`, `resetClassifier`, `cudnn`, `precision` and `nGPU`
(models/init.lua), and `tenCrop` (the number of evaluation crops of the test
pass). No optimizer, schedule or run value is part of it: `algorithmType`,
`LR`, `weightDecay`, `momentum`, `LRdec`, `Te`, `Tmult`, `epochNumber`,
`nEpochs`, `manualSeed`, `lrShape`, `nCycles`, `nThreads`, `backend`,
`testOnly`, `resume`, `retrain` and `irun` are not. -/
structure NetworkOptions where
  dataset : Dataset
  netType : String
  depth : ℕ
  widenFactor : ℕ
  shortcutType : String
  forwardShake : Bool
  backwardShake : Bool
  shakeImage : Bool
  batchSize : ℕ
  nClasses : ℕ
  optnet : Bool
  shareGradInput : Bool
  resetClassifier : Bool
  cudnn : CudnnMode
  precision : Precision
  nGPU : ℕ
  tenCrop : Bool
  deriving DecidableEq, Repr

/-- The projection of the configuration onto its network values. -/
def Options.network (o : Options) : NetworkOptions where
  dataset := o.dataset
  netType := o.netType
  depth := o.depth
  widenFactor := o.widenFactor
  shortcutType := o.shortcutType
  forwardShake := o.forwardShake
  backwardShake := o.backwardShake
  shakeImage := o.shakeImage
  batchSize := o.batchSize
  nClasses := o.nClasses
  optnet := o.optnet
  shareGradInput := o.shareGradInput
  resetClassifier := o.resetClassifier
  cudnn := o.cudnn
  precision := o.precision
  nGPU := o.nGPU
  tenCrop := o.tenCrop

/-- The network projection contains no optimizer, schedule or run value:
changing any of them leaves it unchanged. -/
theorem Options.network_update (o : Options) (algorithm : AlgorithmType)
    (learningRate weightDecay momentum : ℚ) (annealing : Bool)
    (initialPeriod periodMultiplier startEpoch finalEpoch seed : ℕ) (lrShape : LrShape)
    (nCycles nThreads : ℕ) (backend : Backend) (testOnly : Bool) (resume retrain : String)
    (runIndex : ℕ) :
    ({ o with
        algorithm := algorithm
        learningRate := learningRate
        weightDecay := weightDecay
        momentum := momentum
        annealing := annealing
        initialPeriod := initialPeriod
        periodMultiplier := periodMultiplier
        startEpoch := startEpoch
        finalEpoch := finalEpoch
        seed := seed
        lrShape := lrShape
        nCycles := nCycles
        nThreads := nThreads
        backend := backend
        testOnly := testOnly
        resume := resume
        retrain := retrain
        runIndex := runIndex } : Options).network = o.network := rfl

/-- Number of training batches per epoch, `dataloader:size()`: the ceiling of
the number of training examples divided by the batch size. -/
def trainSize (examples batchSize : ℕ) : ℕ := (examples + batchSize - 1) / batchSize

/-! ## Input -/

/-- The training examples of a run: distinct identifiers and one label each. -/
structure TrainingSet (N classes : ℕ) where
  exampleId : Fin N → String
  uniqueIds : Function.Injective exampleId
  label : Fin N → Fin classes

/-- Declared preprocessing: identity of the normalization constants, crop
padding, horizontal flips and the number of evaluation crops. Its effect on
image contents belongs to the network semantics of the execution context. -/
structure Preprocessing where
  normalization : String
  cropPadding : ℕ
  horizontalFlip : Bool
  evaluationCrops : ℕ
  deriving DecidableEq, Repr

/-- The designated input: training set, test examples with labels (the existing
`EvaluationSet`), identity of the image bytes and declared preprocessing. -/
structure Input (N n classes : ℕ) where
  training : TrainingSet N classes
  evaluation : EvaluationSet n classes
  imageBytes : String
  preprocessing : Preprocessing

/-- Comparable content of an input: number of classes, identifiers and labels
of every training and test example in index order, image-byte identity and
preprocessing. -/
structure InputKey where
  classes : ℕ
  trainingIds : List String
  trainingLabels : List ℕ
  evaluationIds : List String
  evaluationLabels : List ℕ
  imageBytes : String
  preprocessing : Preprocessing
  deriving DecidableEq, Repr

/-- The key of an input lists its identifiers and labels. -/
def Input.key {N n classes : ℕ} (D : Input N n classes) : InputKey where
  classes := classes
  trainingIds := List.ofFn D.training.exampleId
  trainingLabels := List.ofFn fun i => (D.training.label i : ℕ)
  evaluationIds := List.ofFn D.evaluation.exampleId
  evaluationLabels := List.ofFn fun i => (D.evaluation.target i : ℕ)
  imageBytes := D.imageBytes
  preprocessing := D.preprocessing

/-- Inputs of the same dimensions with equal keys are equal: the key records
every identifier, label and declared field. -/
theorem Input.key_injective {N n classes : ℕ} {D D' : Input N n classes}
    (h : D.key = D'.key) : D = D' := by
  have h1 := congrArg InputKey.trainingIds h
  have h2 := congrArg InputKey.trainingLabels h
  have h3 := congrArg InputKey.evaluationIds h
  have h4 := congrArg InputKey.evaluationLabels h
  have h5 := congrArg InputKey.imageBytes h
  have h6 := congrArg InputKey.preprocessing h
  obtain ⟨⟨id, uid, lab⟩, ⟨ne, eid, euid, tgt⟩, img, pre⟩ := D
  obtain ⟨⟨id', uid', lab'⟩, ⟨ne', eid', euid', tgt'⟩, img', pre'⟩ := D'
  simp only [Input.key] at h1 h2 h3 h4 h5 h6
  have hid : id = id' := List.ofFn_injective h1
  have heid : eid = eid' := List.ofFn_injective h3
  have hlab : lab = lab' := by
    funext i
    exact Fin.ext (congrFun (List.ofFn_injective h2) i)
  have htgt : tgt = tgt' := by
    funext i
    exact Fin.ext (congrFun (List.ofFn_injective h4) i)
  subst hid heid hlab htgt h5 h6
  rfl

/-- The part of the input that the network computation reads: the training
examples with their labels, the identifiers of the test examples without
their labels, the identity of the image bytes and the declared preprocessing.
The test labels are read only by the scoring of the predictions, never by the
model. -/
structure NetworkInput (N n classes : ℕ) where
  training : TrainingSet N classes
  evaluationIds : Fin n → String
  imageBytes : String
  preprocessing : Preprocessing

/-- The network view of an input. -/
def Input.networkView {N n classes : ℕ} (D : Input N n classes) : NetworkInput N n classes :=
  ⟨D.training, D.evaluation.exampleId, D.imageBytes, D.preprocessing⟩

/-- The network view contains no test label: inputs that differ only in their
test labels have the same view. -/
theorem Input.networkView_target {N n classes : ℕ} (D : Input N n classes)
    (target : Fin n → Fin classes) :
    ({ D with evaluation := { D.evaluation with target := target } } : Input N n classes).networkView =
      D.networkView := rfl

/-! ## Environment -/

/-- Library members called by the trainer control, on the carrier: `math.pi`,
`torch.cos`, `math.pow`, and the numeric comparisons `<=` and `==`. -/
structure ScalarLibrary (C : Type*) where
  pi : C
  cos : C → C
  pow : C → C → C
  le : C → C → Bool
  eq : C → C → Bool

/-- Identity of an environment: a description of its arithmetic, the
component revisions of its libraries, and its device. Identity strings are
parameters; they do not establish behaviour. -/
structure EnvironmentIdentity where
  arithmetic : String
  libraries : List (String × String)
  device : String
  deriving DecidableEq, Repr

/-- Numerical operation configuration on the carrier `C`. -/
structure Environment (C : Type*) where
  identity : EnvironmentIdentity
  ops : Source.NumericOps C
  library : ScalarLibrary C

/-- The real reading of the library members: pi, the real cosine, the real
power function and the order and equality of real numbers. -/
noncomputable def realLibrary : ScalarLibrary ℝ where
  pi := Real.pi
  cos := Real.cos
  pow := fun x y => x ^ y
  le := fun x y => decide (x ≤ y)
  eq := fun x y => decide (x = y)

/-- The real idealization: exact real arithmetic for every operation. -/
noncomputable def realEnvironment : Environment ℝ where
  identity := ⟨"exact real arithmetic", [], "none"⟩
  ops := Source.realOps
  library := realLibrary

/-! ## Program -/

/-- Constants that the released optimizer and trainer fix: the defaults
`beta1 = 0.9`, `beta2 = 0.999` and `epsilon = 1e-8` of adam.lua and the
trainer's `learningRateDecay = 0`. -/
structure OptimizerConstants where
  beta1 : ℚ
  beta2 : ℚ
  epsilon : ℚ
  learningRateDecay : ℚ
  deriving DecidableEq, Repr

def releasedConstants : OptimizerConstants := ⟨9 / 10, 999 / 1000, 1 / 100000000, 0⟩

/-- The coupled Adam branch of adam.lua (`adam_type = 0`): when the weight decay
is nonzero, `dfdx:add(wd, x)` adds the decay times the parameter to the update
vector; then the moment, bias-correction and parameter assignments, which are
the first nine assignments of `Source.adamWProgram`
(`adamL2Program_eq_take`). There is no decoupled assignment. -/
def adamL2Program (applyDecay : Bool) (oldStep : ℕ) : List Source.Assignment :=
  (if applyDecay then
    [⟨.gradient, .scaledAdd (.variable .gradient) (.variable .decay) (.variable .param)⟩]
  else []) ++
  [⟨.currentRate, .div (.variable .rate)
      (.add (.constant 1) (.mul (.constant oldStep) (.variable .rateDecay)))⟩,
   ⟨.first, .scaledAdd (.mul (.variable .beta1) (.variable .first))
      (.sub (.constant 1) (.variable .beta1)) (.variable .gradient)⟩,
   ⟨.second, .productAdd (.mul (.variable .beta2) (.variable .second))
      (.sub (.constant 1) (.variable .beta2)) (.variable .gradient) (.variable .gradient)⟩,
   ⟨.denominator, .add (.sqrt (.variable .second)) (.variable .epsilon)⟩,
   ⟨.correction1, .sub (.constant 1) (.pow (.variable .beta1) (oldStep + 1))⟩,
   ⟨.correction2, .sub (.constant 1) (.pow (.variable .beta2) (oldStep + 1))⟩,
   ⟨.stepSize, .div (.mul (.variable .currentRate) (.sqrt (.variable .correction2)))
      (.variable .correction1)⟩,
   ⟨.oldParam, .variable .param⟩,
   ⟨.param, .quotientAdd (.variable .param) (.sub (.constant 0) (.variable .stepSize))
      (.variable .first) (.variable .denominator)⟩]

theorem adamL2Program_eq_take (applyDecay : Bool) (oldStep : ℕ) :
    adamL2Program applyDecay oldStep =
      (if applyDecay then
        [⟨.gradient, .scaledAdd (.variable .gradient) (.variable .decay) (.variable .param)⟩]
      else []) ++ (Source.adamWProgram oldStep).take 9 := rfl

/-! ## Syntax of one call of sgd.lua -/

/-- The values that select the syntax of one call of sgd.lua: `sgd_type == 1`
(`decoupled`), whether the coupled decay `dfdx:add(wd, x)` runs (`applyDecay`,
the test `wd ~= 0` of the coupled branch), and the coefficients `mom`, `damp`
and `nesterov`. -/
structure SGDSyntaxParams where
  decoupled : Bool
  applyDecay : Bool
  momentum : ℚ
  dampening : ℚ
  nesterov : Bool
  deriving DecidableEq, Repr

/-- sgd.lua lines 47 to 49 for `sgd_type == 0` and `wd ~= 0`: `dfdx:add(wd, x)`.
The individual-decay branch (`elseif wds`, lines 50 to 55) is not represented. -/
def sgdCoupledSyntax (p : SGDSyntaxParams) : List Source.Assignment :=
  if p.decoupled = false ∧ p.applyDecay = true then
    [⟨.gradient, .scaledAdd (.variable .gradient) (.variable .decay) (.variable .param)⟩]
  else []

/-- sgd.lua lines 61 to 65: on the first call (old counter zero) the buffer is a
copy of the update vector; afterwards `state.dfdx:mul(mom):add(1-damp, dfdx)`. -/
def sgdBufferAssignment (p : SGDSyntaxParams) (oldStep : ℕ) : Source.Assignment :=
  if oldStep = 0 then ⟨.first, .variable .gradient⟩
  else ⟨.first, .scaledAdd (.mul (.constant p.momentum) (.variable .first))
    (.sub (.constant 1) (.constant p.dampening)) (.variable .gradient)⟩

/-- sgd.lua lines 60 to 71 for `mom ~= 0`: the buffer assignment, then
`dfdx:add(mom, state.dfdx)` under Nesterov momentum. -/
def sgdMomentumSyntax (p : SGDSyntaxParams) (oldStep : ℕ) : List Source.Assignment :=
  if p.momentum = 0 then []
  else sgdBufferAssignment p oldStep ::
    (if p.nesterov = true then
      [⟨.gradient, .scaledAdd (.variable .gradient) (.constant p.momentum) (.variable .first)⟩]
    else [])

/-- The vector read by `x:add(-clr, dfdx)`: the buffer after `dfdx = state.dfdx`
(line 69), otherwise the update vector. -/
def sgdDirection (p : SGDSyntaxParams) : Source.Expr :=
  if p.momentum ≠ 0 ∧ p.nesterov = false then .variable .first else .variable .gradient

/-- sgd.lua lines 74, 76 and 85: `clr = lr / (1 + nevals*lrd)`, `xold = copy(x)`,
`x:add(-clr, dfdx)`. -/
def sgdRateSyntax (p : SGDSyntaxParams) (oldStep : ℕ) : List Source.Assignment :=
  [⟨.currentRate, .div (.variable .rate)
      (.add (.constant 1) (.mul (.constant (oldStep : ℚ)) (.variable .rateDecay)))⟩,
   ⟨.oldParam, .variable .param⟩,
   ⟨.param, .scaledAdd (.variable .param) (.sub (.constant 0) (.variable .currentRate))
      (sgdDirection p)⟩]

/-- sgd.lua lines 88 to 91 for `sgd_type == 1`: `x:add(-wdcur, xold)`. -/
def sgdDecoupledSyntax (p : SGDSyntaxParams) : List Source.Assignment :=
  if p.decoupled = true then
    [⟨.param, .scaledAdd (.variable .param) (.sub (.constant 0) (.variable .decayCurrent))
      (.variable .oldParam)⟩]
  else []

/-- The syntax of one call of sgd.lua for the old counter `oldStep`. The counter
increment (line 94) is the increment of `optimizerCall`. -/
def sgdSyntax (p : SGDSyntaxParams) (oldStep : ℕ) : List Source.Assignment :=
  sgdCoupledSyntax p ++ sgdMomentumSyntax p oldStep ++ sgdRateSyntax p oldStep ++
    sgdDecoupledSyntax p

/-- The syntax parameters of the released trainer: `sgd_type` is 0 for `SGD` and
1 for `SGDdec` and `SGDW` (train.lua lines 94 to 96); the coupled decay runs when
the `weightDecay` option is nonzero; `mom` is the `momentum` option; the fresh
optimizer table fixes `dampening = 0.0` and `nesterov = false` (train.lua lines
24 and 25). -/
def releasedSGDParams (o : Options) : SGDSyntaxParams where
  decoupled := decide (o.algorithm = .sgdDecoupled ∨ o.algorithm = .sgdw)
  applyDecay := decide (o.weightDecay ≠ 0)
  momentum := o.momentum
  dampening := 0
  nesterov := false

theorem releasedSGDParams_applyDecay (o : Options) :
    (releasedSGDParams o).applyDecay = decide (o.weightDecay ≠ 0) := rfl

/-- Optimizer syntax of the released program for every optimizer branch.
The stochastic gradient syntax has exact-real source correspondence in
`ExecutionSGD`; mixed-format machine correspondence remains separate. -/
def releasedOptimizer (o : Options) : Option (ℕ → List Source.Assignment) :=
  match o.algorithm with
  | .adam => some (adamL2Program (decide (o.weightDecay ≠ 0)))
  | .adamDecoupled => some Source.adamWProgram
  | .adamw => some Source.adamWProgram
  | .sgd => some (sgdSyntax (releasedSGDParams o))
  | .sgdDecoupled => some (sgdSyntax (releasedSGDParams o))
  | .sgdw => some (sgdSyntax (releasedSGDParams o))

/-- Comparable identity of a program: pinned source, model files, fixed
constants, and an identity string for the interpretation of its interpreted
parts. Identity strings are designations; they do not establish which
interpretation an executed program used. -/
structure ProgramKey where
  source : SourcePin
  model : List String
  constants : OptimizerConstants
  interpretation : String
  deriving DecidableEq, Repr

/-- Pinned optimizer text and parsed callback. The Adam text is accepted by
the function reader; the SGD text, including its leading semicolon, is accepted
by the LuaJIT 5.2 chunk reader. Source-byte identity remains an artifact check. -/
def releasedCallback (o : Options) : Option (String × Lua.Function) :=
  match o.algorithm with
  | .adam => some (Lua.adamSource, Lua.adamFunction)
  | .adamDecoupled => some (Lua.adamSource, Lua.adamFunction)
  | .adamw => some (Lua.adamSource, Lua.adamFunction)
  | .sgd => some (Lua.sgdSource, Lua.SGDSyntax.sgdFunction)
  | .sgdDecoupled => some (Lua.sgdSource, Lua.SGDSyntax.sgdFunction)
  | .sgdw => some (Lua.sgdSource, Lua.SGDSyntax.sgdFunction)

/-- A designated program: pinned source, model files, fixed constants, the
pinned optimizer source text with its parsed callback, the optimizer syntax
that interprets one optimizer call in any environment (`none` where no
interpretation is supplied), and an identity string for that
interpretation. The trainer control is `controlCall`. The network
computation of the model files is not part of the program: it is the network
semantics of the execution context. -/
structure Program where
  source : SourcePin
  model : List String
  constants : OptimizerConstants
  callback : Options → Option (String × Lua.Function)
  optimizer : Options → Option (ℕ → List Source.Assignment)
  interpretation : String

def Program.key (P : Program) : ProgramKey := ⟨P.source, P.model, P.constants, P.interpretation⟩

/-- The released program with its interpretation. -/
def releasedProgram : Program where
  source := releasedSource
  model := releasedModel
  constants := releasedConstants
  callback := releasedCallback
  optimizer := releasedOptimizer
  interpretation := "adam.lua: Source.adamWProgram for ADAMdec and ADAMW, adamL2Program for ADAM; " ++
    "sgd.lua: sgdSyntax (releasedSGDParams o) for SGD, SGDdec and SGDW; " ++
    "train.lua: controlCall (lrShape cosine, learningRateCosineSGDR)"

/-- The instrumented replication program: the program with capture files
added to its pinned source and the capture named in its interpretation
identity. Its interpreted parts (callback, optimizer syntax, constants) are
those of the program. That the capture leaves the losses, gradients,
non-parameter states and predictions of a physical run unchanged is an
external premise of every replication that uses it. -/
def Program.withCapture (P : Program) (capture : List PinnedFile) (description : String) : Program where
  source := { P.source with files := P.source.files ++ capture }
  model := P.model
  constants := P.constants
  callback := P.callback
  optimizer := P.optimizer
  interpretation := P.interpretation ++ "; capture: " ++ description

theorem Program.withCapture_interpreted (P : Program) (capture : List PinnedFile)
    (description : String) :
    (P.withCapture capture description).optimizer = P.optimizer ∧
      (P.withCapture capture description).callback = P.callback ∧
      (P.withCapture capture description).constants = P.constants ∧
      (P.withCapture capture description).model = P.model :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A nonempty capture changes the program key: its files are part of the
executed tree. -/
theorem Program.withCapture_key_ne (P : Program) {capture : List PinnedFile} (description : String)
    (hc : capture ≠ []) : (P.withCapture capture description).key ≠ P.key := by
  intro h
  have hl := congrArg (fun k : ProgramKey => k.source.files.length) h
  simp only [Program.withCapture, Program.key, List.length_append] at hl
  exact hc (List.eq_nil_of_length_eq_zero (by omega))

/-- The fixed constants are the parsed default literals of adam.lua:
`0.9`, `0.999` and `1e-8`. The trainer's `learningRateDecay = 0.0` is
transcribed. -/
theorem releasedConstants_parsed :
    Lua.decimal "0.9" = some releasedConstants.beta1 ∧
      Lua.decimal "0.999" = some releasedConstants.beta2 ∧
      Lua.decimal "1e-8" = some releasedConstants.epsilon :=
  ⟨Lua.decimal_beta1, Lua.decimal_beta2, Lua.decimal_epsilon⟩

/-! ## Trainer control -/

/-- Trainer control state: the option fields `T_cur`, `Te` and `EpochNext`
that the annealed schedule updates at every optimizer call. -/
structure ControlState (C : Type*) where
  phase : C
  period : C
  next : C

variable {C : Type*}

/-- The control state set by `Trainer:__init`: `T_cur = 0`, `Te` from the
options, `EpochNext = 1 + Te`. -/
def initialControl (E : Environment C) (o : Options) : ControlState C :=
  ⟨E.ops.constant 0, E.ops.constant o.initialPeriod,
    E.ops.add (E.ops.constant 1) (E.ops.constant o.initialPeriod)⟩

/-- The state update of `learningRateCosineSGDR` (train.lua lines 270 to 279)
when `LRdec` is not `'false'`: advance the phase by `1 / (Te * nBatches)`, clamp
it at one, and restart when the clamped phase is one and the epoch equals
`EpochNext`. -/
def annealedState (E : Environment C) (epoch size : ℕ) (multiplier : ℕ) (k : ControlState C) :
    ControlState C :=
  let ops := E.ops
  let advanced := ops.add k.phase (ops.div (ops.constant 1) (ops.mul k.period (ops.constant size)))
  let clamped := if E.library.le (ops.constant 1) advanced then ops.constant 1 else advanced
  if E.library.le (ops.constant 1) clamped && E.library.eq (ops.constant epoch) k.next then
    ⟨ops.constant 0, ops.mul k.period (ops.constant multiplier),
      ops.add k.next (ops.mul k.period (ops.constant multiplier))⟩
  else ⟨clamped, k.period, k.next⟩

/-- The returned rate `0.5 * LR * (1 + torch.cos(math.pi * T_cur))` (line 281). -/
def scheduledRate (E : Environment C) (o : Options) (k : ControlState C) : C :=
  E.ops.mul (E.ops.mul (E.ops.constant (1 / 2)) (E.ops.constant o.learningRate))
    (E.ops.add (E.ops.constant 1) (E.library.cos (E.ops.mul E.library.pi k.phase)))

/-- The current decay assigned by train.lua lines 70 to 78 from the multiplier
`rate / LR`: `multiplier * wd` for `SGDdec` and `ADAMdec`, and
`multiplier * (wd / math.pow(trainSize * Te, 0.5))` for `SGDW` and `ADAMW`. The
coupled branches assign none; their optimizer syntax does not read it, and the
value here is zero. -/
def currentDecay (E : Environment C) (o : Options) (size : ℕ) (rate : C) (k : ControlState C) : C :=
  let ops := E.ops
  let multiplier := ops.div rate (ops.constant o.learningRate)
  match o.algorithm.convention with
  | .l2 => ops.constant 0
  | .rawDecay => ops.mul multiplier (ops.constant o.weightDecay)
  | .normalizedDecay =>
      ops.mul multiplier (ops.div (ops.constant o.weightDecay)
        (E.library.pow (ops.mul (ops.constant size) k.period) (ops.constant (1 / 2))))

/-- One evaluation of the trainer control before an optimizer call, in the
environment's arithmetic: the rate and the current decay handed to the
optimizer, and the next control state. With `annealing = false` the scheduled
rate is `LR` and the state is unchanged. -/
def controlCall (E : Environment C) (o : Options) (epoch size : ℕ) (k : ControlState C) :
    (C × C) × ControlState C :=
  let k' := if o.annealing then annealedState E epoch size o.periodMultiplier k else k
  let rate := if o.annealing then scheduledRate E o k' else E.ops.constant o.learningRate
  ((rate, currentDecay E o size rate k'), k')

/-! ## Optimizer call -/

/-- Optimizer state of one run: the call counter (`state.t` of adam.lua), the
parameters and the two moment buffers. -/
structure OptimizerState (C : Type*) (m : ℕ) where
  calls : ℕ
  param : Fin m → C
  first : Fin m → C
  second : Fin m → C

variable {m : ℕ}

/-- The state before the first call: the given parameters and zero buffers. -/
def initialState (E : Environment C) (θ : Fin m → C) : OptimizerState C m :=
  ⟨0, θ, fun _ => E.ops.constant 0, fun _ => E.ops.constant 0⟩

/-- Values of the `Source` variables for coordinate `i` of one optimizer call:
the state, the update vector (the gradient that the network semantics computes), the fixed
constants, the scheduled rate, the `weightDecay` option and the current decay. -/
def bindings (E : Environment C) (κ : OptimizerConstants) (o : Options) (s : OptimizerState C m)
    (update : Fin m → C) (rate decayNow : C) (i : Fin m) : Source.Variable → C
  | .param => s.param i
  | .gradient => update i
  | .first => s.first i
  | .second => s.second i
  | .beta1 => E.ops.constant κ.beta1
  | .beta2 => E.ops.constant κ.beta2
  | .epsilon => E.ops.constant κ.epsilon
  | .rate => rate
  | .rateDecay => E.ops.constant κ.learningRateDecay
  | .decay => E.ops.constant o.weightDecay
  | .decayCurrent => decayNow
  | .currentRate => E.ops.constant 0
  | .denominator => E.ops.constant 0
  | .correction1 => E.ops.constant 0
  | .correction2 => E.ops.constant 0
  | .stepSize => E.ops.constant 0
  | .oldParam => E.ops.constant 0

/-- One optimizer call: the syntax for the old call counter, executed on every
coordinate in the environment's arithmetic. -/
def optimizerCall (E : Environment C) (κ : OptimizerConstants) (o : Options)
    (callSyntax : ℕ → List Source.Assignment) (s : OptimizerState C m) (update : Fin m → C)
    (rate decayNow : C) : OptimizerState C m :=
  let after := fun i => Source.execute E.ops (callSyntax s.calls) (bindings E κ o s update rate decayNow i)
  ⟨s.calls + 1, fun i => after i .param, fun i => after i .first, fun i => after i .second⟩

/-! ## Real-idealization links -/

/-- The optimizer state as the existing Adam state. -/
def OptimizerState.toAdam (s : OptimizerState ℝ m) : AdamState m :=
  ⟨s.calls, s.param, s.first, s.second⟩

/-- The configuration read by one call in the real idealization. -/
noncomputable def realConfig (κ : OptimizerConstants) (o : Options) (rate : ℝ) : AdamConfig :=
  ⟨rate, κ.beta1, κ.beta2, κ.epsilon, o.weightDecay⟩

theorem bindings_real (κ : OptimizerConstants) (o : Options) (s : OptimizerState ℝ m)
    (update : Fin m → ℝ) (rate decayNow : ℝ) (i : Fin m) :
    bindings realEnvironment κ o s update rate decayNow i =
      Source.adamEnvironment (realConfig κ o rate) κ.learningRateDecay decayNow s.toAdam update i := by
  funext v
  cases v <;> simp [bindings, Source.adamEnvironment, realEnvironment, Source.realOps, realConfig,
    OptimizerState.toAdam]

/-- Coupled-branch syntax in exact reals: the parameter coordinate of
`sourceAdamStep` without decoupling. -/
theorem adamL2Program_param (c : AdamConfig) (lrd wdcur : ℝ) (s : AdamState m) (g : Vec m)
    (i : Fin m) :
    Source.execute Source.realOps (adamL2Program true s.step)
        (Source.adamEnvironment c lrd wdcur s g i) .param =
      (sourceAdamStep c lrd wdcur false s g).param i := by
  simp [adamL2Program, Source.execute, Source.Expr.eval, Source.realOps, Source.adamEnvironment,
    sourceAdamStep, sourceAdamDirection, firstMomentUpdate, secondMomentUpdate,
    pow_two, mul_assoc, sub_eq_add_neg, div_eq_mul_inv]

theorem adamL2Program_first (c : AdamConfig) (lrd wdcur : ℝ) (s : AdamState m) (g : Vec m)
    (i : Fin m) :
    Source.execute Source.realOps (adamL2Program true s.step)
        (Source.adamEnvironment c lrd wdcur s g i) .first =
      (sourceAdamStep c lrd wdcur false s g).firstMoment i := by
  simp [adamL2Program, Source.execute, Source.Expr.eval, Source.realOps, Source.adamEnvironment,
    sourceAdamStep, firstMomentUpdate]

theorem adamL2Program_second (c : AdamConfig) (lrd wdcur : ℝ) (s : AdamState m) (g : Vec m)
    (i : Fin m) :
    Source.execute Source.realOps (adamL2Program true s.step)
        (Source.adamEnvironment c lrd wdcur s g i) .second =
      (sourceAdamStep c lrd wdcur false s g).secondMoment i := by
  simp [adamL2Program, Source.execute, Source.Expr.eval, Source.realOps, Source.adamEnvironment,
    sourceAdamStep, secondMomentUpdate, pow_two, mul_assoc]

/-- Without the decay assignment the coupled syntax is `sourceAdamStep` without
decoupling at zero regularization. -/
theorem adamL2Program_param_zero (c : AdamConfig) (lrd wdcur : ℝ) (s : AdamState m) (g : Vec m)
    (i : Fin m) (hz : c.regularization = 0) :
    Source.execute Source.realOps (adamL2Program false s.step)
        (Source.adamEnvironment c lrd wdcur s g i) .param =
      (sourceAdamStep c lrd wdcur false s g).param i := by
  simp [adamL2Program, Source.execute, Source.Expr.eval, Source.realOps, Source.adamEnvironment,
    sourceAdamStep, sourceAdamDirection, firstMomentUpdate, secondMomentUpdate, hz,
    pow_two, mul_assoc, sub_eq_add_neg, div_eq_mul_inv]

theorem adamL2Program_first_zero (c : AdamConfig) (lrd wdcur : ℝ) (s : AdamState m) (g : Vec m)
    (i : Fin m) (hz : c.regularization = 0) :
    Source.execute Source.realOps (adamL2Program false s.step)
        (Source.adamEnvironment c lrd wdcur s g i) .first =
      (sourceAdamStep c lrd wdcur false s g).firstMoment i := by
  simp [adamL2Program, Source.execute, Source.Expr.eval, Source.realOps, Source.adamEnvironment,
    sourceAdamStep, firstMomentUpdate, hz]

theorem adamL2Program_second_zero (c : AdamConfig) (lrd wdcur : ℝ) (s : AdamState m) (g : Vec m)
    (i : Fin m) (hz : c.regularization = 0) :
    Source.execute Source.realOps (adamL2Program false s.step)
        (Source.adamEnvironment c lrd wdcur s g i) .second =
      (sourceAdamStep c lrd wdcur false s g).secondMoment i := by
  simp [adamL2Program, Source.execute, Source.Expr.eval, Source.realOps, Source.adamEnvironment,
    sourceAdamStep, secondMomentUpdate, hz, pow_two, mul_assoc]

theorem adamState_eq {a b : AdamState m} (h0 : a.step = b.step) (h1 : a.param = b.param)
    (h2 : a.firstMoment = b.firstMoment) (h3 : a.secondMoment = b.secondMoment) : a = b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only at h0 h1 h2 h3
  subst h0 h1 h2 h3
  rfl

/-- A decoupled call of the released program in the real idealization is
`sourceAdamStep` with decoupling, coordinate by coordinate, and advances the
call counter by one. -/
theorem optimizerCall_real_decoupled (κ : OptimizerConstants) (o : Options)
    (s : OptimizerState ℝ m) (update : Fin m → ℝ) (rate decayNow : ℝ) :
    (optimizerCall realEnvironment κ o Source.adamWProgram s update rate decayNow).toAdam =
      sourceAdamStep (realConfig κ o rate) κ.learningRateDecay decayNow true s.toAdam update := by
  apply adamState_eq
  · rfl
  · funext i
    show Source.execute Source.realOps (Source.adamWProgram s.calls)
      (bindings realEnvironment κ o s update rate decayNow i) .param = _
    rw [bindings_real]
    exact Source.adamWProgram_param _ _ _ _ _ _
  · funext i
    show Source.execute Source.realOps (Source.adamWProgram s.calls)
      (bindings realEnvironment κ o s update rate decayNow i) .first = _
    rw [bindings_real]
    exact Source.adamWProgram_first _ _ _ _ _ _
  · funext i
    show Source.execute Source.realOps (Source.adamWProgram s.calls)
      (bindings realEnvironment κ o s update rate decayNow i) .second = _
    rw [bindings_real]
    exact Source.adamWProgram_second _ _ _ _ _ _

/-- A coupled call of the released program in the real idealization is
`sourceAdamStep` without decoupling, with the `weightDecay` option as
regularization coefficient. -/
theorem optimizerCall_real_coupled (κ : OptimizerConstants) (o : Options)
    (s : OptimizerState ℝ m) (update : Fin m → ℝ) (rate decayNow : ℝ) :
    (optimizerCall realEnvironment κ o (adamL2Program (decide (o.weightDecay ≠ 0))) s update rate
        decayNow).toAdam =
      sourceAdamStep (realConfig κ o rate) κ.learningRateDecay decayNow false s.toAdam update := by
  by_cases hw : o.weightDecay = 0
  · have hz : (realConfig κ o rate).regularization = 0 := by simp [realConfig, hw]
    have hd : decide (o.weightDecay ≠ 0) = false := by simp [hw]
    rw [hd]
    apply adamState_eq
    · rfl
    · funext i
      show Source.execute Source.realOps (adamL2Program false s.calls)
        (bindings realEnvironment κ o s update rate decayNow i) .param = _
      rw [bindings_real]
      exact adamL2Program_param_zero _ _ _ _ _ _ hz
    · funext i
      show Source.execute Source.realOps (adamL2Program false s.calls)
        (bindings realEnvironment κ o s update rate decayNow i) .first = _
      rw [bindings_real]
      exact adamL2Program_first_zero _ _ _ _ _ _ hz
    · funext i
      show Source.execute Source.realOps (adamL2Program false s.calls)
        (bindings realEnvironment κ o s update rate decayNow i) .second = _
      rw [bindings_real]
      exact adamL2Program_second_zero _ _ _ _ _ _ hz
  · have hd : decide (o.weightDecay ≠ 0) = true := by simp [hw]
    rw [hd]
    apply adamState_eq
    · rfl
    · funext i
      show Source.execute Source.realOps (adamL2Program true s.calls)
        (bindings realEnvironment κ o s update rate decayNow i) .param = _
      rw [bindings_real]
      exact adamL2Program_param _ _ _ _ _ _
    · funext i
      show Source.execute Source.realOps (adamL2Program true s.calls)
        (bindings realEnvironment κ o s update rate decayNow i) .first = _
      rw [bindings_real]
      exact adamL2Program_first _ _ _ _ _ _
    · funext i
      show Source.execute Source.realOps (adamL2Program true s.calls)
        (bindings realEnvironment κ o s update rate decayNow i) .second = _
      rw [bindings_real]
      exact adamL2Program_second _ _ _ _ _ _

/-- The control state as the existing schedule state. -/
def ControlState.toSchedule (k : ControlState ℝ) : ScheduleState := ⟨k.phase, k.period, k.next⟩

/-- In the real idealization the annealed control update is
`sourceScheduleStep` at the Lua epoch, the number of batches per epoch and
`Tmult`. -/
theorem annealedState_real (epoch size multiplier : ℕ) (k : ControlState ℝ) :
    (annealedState realEnvironment epoch size multiplier k).toSchedule =
      sourceScheduleStep epoch size multiplier k.toSchedule := by
  have hmin : ∀ x : ℝ, (if (1 : ℝ) ≤ x then 1 else x) = min x 1 := by
    intro x
    split_ifs with h
    · exact (min_eq_right h).symm
    · exact (min_eq_left (le_of_lt (not_le.mp h))).symm
  simp only [annealedState, sourceScheduleStep, realEnvironment, realLibrary, Source.realOps,
    ControlState.toSchedule, Rat.cast_one, Rat.cast_zero, Rat.cast_natCast, hmin,
    Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  split_ifs <;> rfl

/-- In the real idealization the scheduled rate is `LR * cosineMultiplier T_cur`. -/
theorem scheduledRate_real (o : Options) (k : ControlState ℝ) :
    scheduledRate realEnvironment o k = (o.learningRate : ℝ) * cosineMultiplier k.phase := by
  simp only [scheduledRate, realEnvironment, realLibrary, Source.realOps, cosineMultiplier]
  push_cast
  ring

/-- In the real idealization the normalized current decay is the multiplier
`rate / LR` times `sourceNormalizedDecay wd trainSize Te`, with the period after
the control update. -/
theorem controlCall_real_normalized (o : Options) (epoch size : ℕ) (k : ControlState ℝ)
    (h : o.algorithm.convention = .normalizedDecay) :
    (controlCall realEnvironment o epoch size k).1.2 =
      (controlCall realEnvironment o epoch size k).1.1 / o.learningRate *
        sourceNormalizedDecay o.weightDecay size (controlCall realEnvironment o epoch size k).2.period := by
  simp only [controlCall, currentDecay, h, sourceNormalizedDecay, realEnvironment, realLibrary,
    Source.realOps]
  rw [Real.sqrt_eq_rpow]
  push_cast
  ring_nf

end AdamW.Execution
