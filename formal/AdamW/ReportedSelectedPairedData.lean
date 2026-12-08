import AdamW.ReportedPairedMeaning
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Full annotated selected supports. Coordinates and reading bounds are transcribed
from the identified source, not historical records. Array positions retain
multiplicity; no ordering or complete enumeration of hidden marks is asserted.
-/

namespace AdamW.ReportedSelectedPairedData

open AdamW.Execution

structure Mark where
  x : ℚ
  y : ℚ
  radius : ℚ
  errorLower : ℚ
  errorUpper : ℚ
  deriving DecidableEq, Repr

def Mark.xLower (p : Mark) : ℚ := p.x - p.radius
def Mark.xUpper (p : Mark) : ℚ := p.x + p.radius
def Mark.yLower (p : Mark) : ℚ := p.y - p.radius
def Mark.yUpper (p : Mark) : ℚ := p.y + p.radius

structure Point (p : Mark) where
  x : ℝ
  y : ℝ
  error : ℝ
  x_bounds : (p.xLower : ℝ) ≤ x ∧ x ≤ (p.xUpper : ℝ)
  y_bounds : (p.yLower : ℝ) ≤ y ∧ y ≤ (p.yUpper : ℝ)
  error_bounds : (p.errorLower : ℝ) ≤ error ∧ error ≤ (p.errorUpper : ℝ)

/-- One shared ordinate interpretation. The interval bounds are conservative
reading constraints, not independent random measurements. -/
structure Realization {n k : ℕ} (baseline : Fin n → Mark) (candidate : Fin k → Mark) where
  b : (i : Fin n) → Point (baseline i)
  c : (j : Fin k) → Point (candidate j)
  ordinate : ℝ → ℝ
  decreasing : StrictAnti ordinate
  baseline_error : ∀ i, (b i).error = ordinate (b i).y
  candidate_error : ∀ j, (c j).error = ordinate (c j).y

def inputSHA256 : String :=
  "8fea6171d7dc0a3ea2b369aa7d19f1021fb3a77631dfa53db375826cc24f5ac9"
def generatorSHA256 : String :=
  "46ea475ae8a77a006ce23215d3aaef0bbdad542af1a8c54496637c4405a4dea8"

def cifarSource : PaperLocation :=
  ⟨"arXiv:1711.05101v3", "Adam_AdamWR2_4_fixed.pdf",
    "e6b7d7dbde15503cf0d6d3d33e0a25e1d8360d9cfb0ba1ddeaed83237b452f12",
    "Figure 3 bottom right; annotated black-bordered filled selected layer"⟩

def imageNetSource : PaperLocation :=
  ⟨"arXiv:1711.05101v3", "ImageNetAdam_AdamWR2_2.pdf",
    "0aa4106fcc895f61925e43dd4d995394191d21f3ab018edbf62af4e48f9c763d",
    "Supplement Figure 4 bottom right; annotated black-bordered filled selected layer"⟩

def cifarMetadata : ReportedPaired.QuantityMetadata :=
  ⟨some "reported paired aggregate; trajectory loss is not final-model risk",
    some "training cross-entropy", some "cross-entropy",
    .top1, .percent, none, some "paper-attributed best setting; rule unspecified"⟩

def imageNetMetadata : ReportedPaired.QuantityMetadata :=
  { cifarMetadata with errorMetric := .top5 }

def cifarAdam : Fin 61 → Mark :=
  ![⟨523, 874, 4, (167 / 47 : ℚ), (4197 / 1175 : ℚ)⟩,
    ⟨538, 877, 4, (4169 / 1175 : ℚ), (4191 / 1175 : ℚ)⟩,
    ⟨555, 876, 4, (4171 / 1175 : ℚ), (4193 / 1175 : ℚ)⟩,
    ⟨571, 877, 4, (4169 / 1175 : ℚ), (4191 / 1175 : ℚ)⟩,
    ⟨586, 878, 4, (4167 / 1175 : ℚ), (4189 / 1175 : ℚ)⟩,
    ⟨602, 878, 4, (4167 / 1175 : ℚ), (4189 / 1175 : ℚ)⟩,
    ⟨617, 878, 4, (4167 / 1175 : ℚ), (4189 / 1175 : ℚ)⟩,
    ⟨633, 877, 4, (4169 / 1175 : ℚ), (4191 / 1175 : ℚ)⟩,
    ⟨648, 876, 4, (4171 / 1175 : ℚ), (4193 / 1175 : ℚ)⟩,
    ⟨663, 875, 4, (4173 / 1175 : ℚ), (839 / 235 : ℚ)⟩,
    ⟨679, 873, 4, (4177 / 1175 : ℚ), (4199 / 1175 : ℚ)⟩,
    ⟨694, 871, 4, (4181 / 1175 : ℚ), (4203 / 1175 : ℚ)⟩,
    ⟨710, 868, 4, (4187 / 1175 : ℚ), (4209 / 1175 : ℚ)⟩,
    ⟨725, 865, 4, (4193 / 1175 : ℚ), (843 / 235 : ℚ)⟩,
    ⟨740, 862, 4, (4199 / 1175 : ℚ), (4221 / 1175 : ℚ)⟩,
    ⟨756, 858, 4, (4207 / 1175 : ℚ), (4229 / 1175 : ℚ)⟩,
    ⟨771, 854, 4, (843 / 235 : ℚ), (4237 / 1175 : ℚ)⟩,
    ⟨786, 850, 4, (4223 / 1175 : ℚ), (849 / 235 : ℚ)⟩,
    ⟨802, 844, 4, (847 / 235 : ℚ), (4257 / 1175 : ℚ)⟩,
    ⟨817, 839, 4, (849 / 235 : ℚ), (4267 / 1175 : ℚ)⟩,
    ⟨832, 833, 4, (4257 / 1175 : ℚ), (4279 / 1175 : ℚ)⟩,
    ⟨848, 826, 4, (4271 / 1175 : ℚ), (4293 / 1175 : ℚ)⟩,
    ⟨863, 820, 4, (4283 / 1175 : ℚ), (861 / 235 : ℚ)⟩,
    ⟨879, 812, 4, (4299 / 1175 : ℚ), (4321 / 1175 : ℚ)⟩,
    ⟨894, 805, 4, (4313 / 1175 : ℚ), (867 / 235 : ℚ)⟩,
    ⟨910, 796, 4, (4331 / 1175 : ℚ), (4353 / 1175 : ℚ)⟩,
    ⟨925, 789, 4, (869 / 235 : ℚ), (4367 / 1175 : ℚ)⟩,
    ⟨941, 779, 4, (873 / 235 : ℚ), (4387 / 1175 : ℚ)⟩,
    ⟨956, 771, 4, (4381 / 1175 : ℚ), (4403 / 1175 : ℚ)⟩,
    ⟨972, 760, 4, (4403 / 1175 : ℚ), (177 / 47 : ℚ)⟩,
    ⟨987, 751, 4, (4421 / 1175 : ℚ), (4443 / 1175 : ℚ)⟩,
    ⟨1003, 740, 4, (4443 / 1175 : ℚ), (19 / 5 : ℚ)⟩,
    ⟨1018, 729, 4, (19 / 5 : ℚ), (4487 / 1175 : ℚ)⟩,
    ⟨1034, 717, 4, (4489 / 1175 : ℚ), (4511 / 1175 : ℚ)⟩,
    ⟨1049, 706, 4, (4511 / 1175 : ℚ), (4533 / 1175 : ℚ)⟩,
    ⟨1065, 693, 4, (4537 / 1175 : ℚ), (97 / 25 : ℚ)⟩,
    ⟨1080, 681, 4, (4561 / 1175 : ℚ), (4583 / 1175 : ℚ)⟩,
    ⟨1096, 667, 4, (4589 / 1175 : ℚ), (4611 / 1175 : ℚ)⟩,
    ⟨1111, 654, 4, (923 / 235 : ℚ), (4637 / 1175 : ℚ)⟩,
    ⟨1127, 638, 4, (4647 / 1175 : ℚ), (4669 / 1175 : ℚ)⟩,
    ⟨1142, 624, 4, (187 / 47 : ℚ), (4697 / 1175 : ℚ)⟩,
    ⟨1158, 607, 4, (4709 / 1175 : ℚ), (4731 / 1175 : ℚ)⟩,
    ⟨1173, 591, 4, (4741 / 1175 : ℚ), (4763 / 1175 : ℚ)⟩,
    ⟨1189, 573, 4, (4777 / 1175 : ℚ), (4799 / 1175 : ℚ)⟩,
    ⟨1205, 555, 4, (4813 / 1175 : ℚ), (967 / 235 : ℚ)⟩,
    ⟨1220, 536, 6, (4847 / 1175 : ℚ), (4877 / 1175 : ℚ)⟩,
    ⟨1236, 516, 6, (4887 / 1175 : ℚ), (4917 / 1175 : ℚ)⟩,
    ⟨1251, 496, 6, (4927 / 1175 : ℚ), (4957 / 1175 : ℚ)⟩,
    ⟨1267, 474, 6, (4971 / 1175 : ℚ), (5001 / 1175 : ℚ)⟩,
    ⟨1282, 450, 6, (5019 / 1175 : ℚ), (5049 / 1175 : ℚ)⟩,
    ⟨1297, 425, 6, (5069 / 1175 : ℚ), (5099 / 1175 : ℚ)⟩,
    ⟨1313, 398, 6, (109 / 25 : ℚ), (5153 / 1175 : ℚ)⟩,
    ⟨1328, 372, 6, (207 / 47 : ℚ), (1041 / 235 : ℚ)⟩,
    ⟨1343, 343, 6, (5233 / 1175 : ℚ), (5263 / 1175 : ℚ)⟩,
    ⟨1359, 312, 6, (1059 / 235 : ℚ), (213 / 47 : ℚ)⟩,
    ⟨1375, 277, 6, (1073 / 235 : ℚ), (1079 / 235 : ℚ)⟩,
    ⟨1390, 245, 6, (5429 / 1175 : ℚ), (5459 / 1175 : ℚ)⟩,
    ⟨1406, 207, 6, (1101 / 235 : ℚ), (1107 / 235 : ℚ)⟩,
    ⟨1421, 167, 6, (1117 / 235 : ℚ), (1123 / 235 : ℚ)⟩,
    ⟨1437, 122, 6, (227 / 47 : ℚ), (1141 / 235 : ℚ)⟩,
    ⟨1452, 76, 6, (5767 / 1175 : ℚ), (5797 / 1175 : ℚ)⟩]

def cifarAdamW : Fin 68 → Mark :=
  ![⟨254, 1133, 4, (3657 / 1175 : ℚ), (3679 / 1175 : ℚ)⟩,
    ⟨272, 1125, 4, (3673 / 1175 : ℚ), (739 / 235 : ℚ)⟩,
    ⟨290, 1119, 4, (737 / 235 : ℚ), (3707 / 1175 : ℚ)⟩,
    ⟨308, 1113, 4, (3697 / 1175 : ℚ), (3719 / 1175 : ℚ)⟩,
    ⟨326, 1108, 4, (3707 / 1175 : ℚ), (3729 / 1175 : ℚ)⟩,
    ⟨345, 1104, 4, (743 / 235 : ℚ), (3737 / 1175 : ℚ)⟩,
    ⟨363, 1099, 4, (149 / 47 : ℚ), (3747 / 1175 : ℚ)⟩,
    ⟨381, 1095, 4, (3733 / 1175 : ℚ), (751 / 235 : ℚ)⟩,
    ⟨399, 1090, 4, (3743 / 1175 : ℚ), (753 / 235 : ℚ)⟩,
    ⟨417, 1087, 4, (3749 / 1175 : ℚ), (3771 / 1175 : ℚ)⟩,
    ⟨436, 1085, 4, (3753 / 1175 : ℚ), (151 / 47 : ℚ)⟩,
    ⟨454, 1081, 4, (3761 / 1175 : ℚ), (3783 / 1175 : ℚ)⟩,
    ⟨472, 1078, 4, (3767 / 1175 : ℚ), (3789 / 1175 : ℚ)⟩,
    ⟨490, 1073, 4, (3777 / 1175 : ℚ), (3799 / 1175 : ℚ)⟩,
    ⟨508, 1070, 4, (3783 / 1175 : ℚ), (761 / 235 : ℚ)⟩,
    ⟨526, 1067, 4, (3789 / 1175 : ℚ), (3811 / 1175 : ℚ)⟩,
    ⟨545, 1063, 4, (3797 / 1175 : ℚ), (3819 / 1175 : ℚ)⟩,
    ⟨563, 1059, 4, (761 / 235 : ℚ), (3827 / 1175 : ℚ)⟩,
    ⟨581, 1055, 4, (3813 / 1175 : ℚ), (767 / 235 : ℚ)⟩,
    ⟨599, 1050, 4, (3823 / 1175 : ℚ), (769 / 235 : ℚ)⟩,
    ⟨617, 1045, 4, (3833 / 1175 : ℚ), (771 / 235 : ℚ)⟩,
    ⟨636, 1041, 4, (3841 / 1175 : ℚ), (3863 / 1175 : ℚ)⟩,
    ⟨654, 1035, 4, (3853 / 1175 : ℚ), (155 / 47 : ℚ)⟩,
    ⟨672, 1029, 4, (773 / 235 : ℚ), (3887 / 1175 : ℚ)⟩,
    ⟨690, 1023, 4, (3877 / 1175 : ℚ), (3899 / 1175 : ℚ)⟩,
    ⟨708, 1017, 4, (3889 / 1175 : ℚ), (3911 / 1175 : ℚ)⟩,
    ⟨726, 1010, 4, (3903 / 1175 : ℚ), (157 / 47 : ℚ)⟩,
    ⟨745, 1003, 4, (3917 / 1175 : ℚ), (3939 / 1175 : ℚ)⟩,
    ⟨763, 995, 4, (3933 / 1175 : ℚ), (791 / 235 : ℚ)⟩,
    ⟨781, 987, 4, (3949 / 1175 : ℚ), (3971 / 1175 : ℚ)⟩,
    ⟨799, 979, 4, (793 / 235 : ℚ), (3987 / 1175 : ℚ)⟩,
    ⟨817, 970, 4, (3983 / 1175 : ℚ), (801 / 235 : ℚ)⟩,
    ⟨836, 961, 4, (4001 / 1175 : ℚ), (4023 / 1175 : ℚ)⟩,
    ⟨854, 951, 4, (4021 / 1175 : ℚ), (4043 / 1175 : ℚ)⟩,
    ⟨872, 941, 4, (4041 / 1175 : ℚ), (4063 / 1175 : ℚ)⟩,
    ⟨890, 930, 4, (4063 / 1175 : ℚ), (817 / 235 : ℚ)⟩,
    ⟨908, 919, 4, (817 / 235 : ℚ), (4107 / 1175 : ℚ)⟩,
    ⟨926, 907, 4, (4109 / 1175 : ℚ), (4131 / 1175 : ℚ)⟩,
    ⟨945, 895, 4, (4133 / 1175 : ℚ), (831 / 235 : ℚ)⟩,
    ⟨963, 882, 4, (4159 / 1175 : ℚ), (4181 / 1175 : ℚ)⟩,
    ⟨981, 869, 4, (837 / 235 : ℚ), (4207 / 1175 : ℚ)⟩,
    ⟨999, 855, 4, (4213 / 1175 : ℚ), (847 / 235 : ℚ)⟩,
    ⟨1017, 840, 4, (4243 / 1175 : ℚ), (853 / 235 : ℚ)⟩,
    ⟨1036, 826, 4, (4271 / 1175 : ℚ), (4293 / 1175 : ℚ)⟩,
    ⟨1054, 810, 4, (4303 / 1175 : ℚ), (173 / 47 : ℚ)⟩,
    ⟨1072, 793, 4, (4337 / 1175 : ℚ), (4359 / 1175 : ℚ)⟩,
    ⟨1090, 776, 4, (93 / 25 : ℚ), (4393 / 1175 : ℚ)⟩,
    ⟨1108, 758, 4, (4407 / 1175 : ℚ), (4429 / 1175 : ℚ)⟩,
    ⟨1126, 740, 4, (4443 / 1175 : ℚ), (19 / 5 : ℚ)⟩,
    ⟨1145, 719, 4, (897 / 235 : ℚ), (4507 / 1175 : ℚ)⟩,
    ⟨1163, 699, 4, (181 / 47 : ℚ), (4547 / 1175 : ℚ)⟩,
    ⟨1181, 677, 4, (4569 / 1175 : ℚ), (4591 / 1175 : ℚ)⟩,
    ⟨1197, 654, 4, (923 / 235 : ℚ), (4637 / 1175 : ℚ)⟩,
    ⟨1215, 628, 4, (4667 / 1175 : ℚ), (4689 / 1175 : ℚ)⟩,
    ⟨1233, 602, 4, (4719 / 1175 : ℚ), (4741 / 1175 : ℚ)⟩,
    ⟨1252, 573, 4, (4777 / 1175 : ℚ), (4799 / 1175 : ℚ)⟩,
    ⟨1270, 543, 4, (4837 / 1175 : ℚ), (4859 / 1175 : ℚ)⟩,
    ⟨1289, 514, 4, (979 / 235 : ℚ), (4917 / 1175 : ℚ)⟩,
    ⟨1307, 480, 4, (4963 / 1175 : ℚ), (997 / 235 : ℚ)⟩,
    ⟨1324, 444, 4, (1007 / 235 : ℚ), (5057 / 1175 : ℚ)⟩,
    ⟨1343, 407, 4, (5109 / 1175 : ℚ), (5131 / 1175 : ℚ)⟩,
    ⟨1361, 366, 4, (5191 / 1175 : ℚ), (5213 / 1175 : ℚ)⟩,
    ⟨1379, 322, 4, (5279 / 1175 : ℚ), (5301 / 1175 : ℚ)⟩,
    ⟨1397, 278, 4, (5367 / 1175 : ℚ), (5389 / 1175 : ℚ)⟩,
    ⟨1416, 227, 4, (5469 / 1175 : ℚ), (5491 / 1175 : ℚ)⟩,
    ⟨1434, 173, 4, (5577 / 1175 : ℚ), (5599 / 1175 : ℚ)⟩,
    ⟨1452, 113, 4, (5697 / 1175 : ℚ), (5719 / 1175 : ℚ)⟩,
    ⟨1470, 50, 4, (5823 / 1175 : ℚ), (1169 / 235 : ℚ)⟩]

def imageNetAdam : Fin 55 → Mark :=
  ![⟨261, 949, 6, (21195 / 1174 : ℚ), (10710 / 587 : ℚ)⟩,
    ⟨277, 947, 6, (21225 / 1174 : ℚ), (10725 / 587 : ℚ)⟩,
    ⟨283, 955, 6, (21105 / 1174 : ℚ), (10665 / 587 : ℚ)⟩,
    ⟨299, 953, 6, (21135 / 1174 : ℚ), (10680 / 587 : ℚ)⟩,
    ⟨314, 946, 6, (10620 / 587 : ℚ), (21465 / 1174 : ℚ)⟩,
    ⟨332, 937, 4, (21405 / 1174 : ℚ), (10785 / 587 : ℚ)⟩,
    ⟨354, 934, 4, (10725 / 587 : ℚ), (21615 / 1174 : ℚ)⟩,
    ⟨385, 943, 4, (21315 / 1174 : ℚ), (10740 / 587 : ℚ)⟩,
    ⟨409, 932, 4, (10740 / 587 : ℚ), (21645 / 1174 : ℚ)⟩,
    ⟨437, 921, 4, (21645 / 1174 : ℚ), (10905 / 587 : ℚ)⟩,
    ⟨467, 918, 4, (10845 / 587 : ℚ), (21855 / 1174 : ℚ)⟩,
    ⟨497, 902, 4, (10965 / 587 : ℚ), (22095 / 1174 : ℚ)⟩,
    ⟨529, 889, 4, (22125 / 1174 : ℚ), (11145 / 587 : ℚ)⟩,
    ⟨562, 888, 4, (11070 / 587 : ℚ), (22305 / 1174 : ℚ)⟩,
    ⟨592, 875, 4, (22335 / 1174 : ℚ), (11250 / 587 : ℚ)⟩,
    ⟨626, 872, 4, (11190 / 587 : ℚ), (22545 / 1174 : ℚ)⟩,
    ⟨656, 844, 4, (11400 / 587 : ℚ), (22965 / 1174 : ℚ)⟩,
    ⟨689, 846, 4, (11385 / 587 : ℚ), (22935 / 1174 : ℚ)⟩,
    ⟨718, 826, 4, (11535 / 587 : ℚ), (23235 / 1174 : ℚ)⟩,
    ⟨745, 807, 4, (23355 / 1174 : ℚ), (11760 / 587 : ℚ)⟩,
    ⟨776, 796, 4, (11760 / 587 : ℚ), (23685 / 1174 : ℚ)⟩,
    ⟨808, 788, 4, (11820 / 587 : ℚ), (23805 / 1174 : ℚ)⟩,
    ⟨831, 768, 4, (11970 / 587 : ℚ), (24105 / 1174 : ℚ)⟩,
    ⟨864, 772, 4, (11940 / 587 : ℚ), (24045 / 1174 : ℚ)⟩,
    ⟨883, 739, 4, (24375 / 1174 : ℚ), (12270 / 587 : ℚ)⟩,
    ⟨911, 755, 4, (24135 / 1174 : ℚ), (12150 / 587 : ℚ)⟩,
    ⟨932, 702, 4, (12465 / 587 : ℚ), (25095 / 1174 : ℚ)⟩,
    ⟨954, 693, 4, (25065 / 1174 : ℚ), (12615 / 587 : ℚ)⟩,
    ⟨976, 689, 4, (25125 / 1174 : ℚ), (12645 / 587 : ℚ)⟩,
    ⟨996, 682, 4, (12615 / 587 : ℚ), (25395 / 1174 : ℚ)⟩,
    ⟨1016, 631, 4, (25995 / 1174 : ℚ), (13080 / 587 : ℚ)⟩,
    ⟨1037, 634, 4, (12975 / 587 : ℚ), (26115 / 1174 : ℚ)⟩,
    ⟨1059, 610, 4, (13155 / 587 : ℚ), (26475 / 1174 : ℚ)⟩,
    ⟨1078, 596, 4, (13260 / 587 : ℚ), (26685 / 1174 : ℚ)⟩,
    ⟨1093, 576, 4, (13410 / 587 : ℚ), (26985 / 1174 : ℚ)⟩,
    ⟨1111, 561, 4, (27045 / 1174 : ℚ), (13605 / 587 : ℚ)⟩,
    ⟨1126, 525, 4, (27585 / 1174 : ℚ), (13875 / 587 : ℚ)⟩,
    ⟨1147, 533, 4, (27465 / 1174 : ℚ), (13815 / 587 : ℚ)⟩,
    ⟨1157, 503, 4, (27915 / 1174 : ℚ), (14040 / 587 : ℚ)⟩,
    ⟨1175, 492, 4, (14040 / 587 : ℚ), (28245 / 1174 : ℚ)⟩,
    ⟨1188, 461, 4, (28545 / 1174 : ℚ), (14355 / 587 : ℚ)⟩,
    ⟨1203, 454, 4, (14325 / 587 : ℚ), (28815 / 1174 : ℚ)⟩,
    ⟨1216, 404, 4, (14700 / 587 : ℚ), (29565 / 1174 : ℚ)⟩,
    ⟨1232, 399, 6, (29445 / 1174 : ℚ), (14835 / 587 : ℚ)⟩,
    ⟨1248, 396, 6, (14745 / 587 : ℚ), (29715 / 1174 : ℚ)⟩,
    ⟨1262, 358, 6, (15030 / 587 : ℚ), (30285 / 1174 : ℚ)⟩,
    ⟨1278, 333, 6, (30435 / 1174 : ℚ), (15330 / 587 : ℚ)⟩,
    ⟨1294, 306, 6, (15420 / 587 : ℚ), (31065 / 1174 : ℚ)⟩,
    ⟨1310, 307, 6, (30825 / 1174 : ℚ), (15525 / 587 : ℚ)⟩,
    ⟨1325, 241, 6, (31815 / 1174 : ℚ), (16020 / 587 : ℚ)⟩,
    ⟨1343, 196, 6, (16245 / 587 : ℚ), (32715 / 1174 : ℚ)⟩,
    ⟨1361, 193, 6, (32535 / 1174 : ℚ), (16380 / 587 : ℚ)⟩,
    ⟨1386, 132, 6, (16725 / 587 : ℚ), (33675 / 1174 : ℚ)⟩,
    ⟨1413, 146, 6, (16620 / 587 : ℚ), (33465 / 1174 : ℚ)⟩,
    ⟨1443, 58, 6, (17280 / 587 : ℚ), (34785 / 1174 : ℚ)⟩]

def imageNetAdamW : Fin 40 → Mark :=
  ![⟨406, 1112, 4, (9390 / 587 : ℚ), (18945 / 1174 : ℚ)⟩,
    ⟨422, 1112, 4, (9390 / 587 : ℚ), (18945 / 1174 : ℚ)⟩,
    ⟨441, 1105, 4, (18885 / 1174 : ℚ), (9525 / 587 : ℚ)⟩,
    ⟨471, 1103, 4, (18915 / 1174 : ℚ), (9540 / 587 : ℚ)⟩,
    ⟨505, 1089, 4, (19125 / 1174 : ℚ), (9645 / 587 : ℚ)⟩,
    ⟨542, 1072, 4, (9690 / 587 : ℚ), (19545 / 1174 : ℚ)⟩,
    ⟨585, 1054, 4, (9825 / 587 : ℚ), (19815 / 1174 : ℚ)⟩,
    ⟨632, 1044, 4, (9900 / 587 : ℚ), (19965 / 1174 : ℚ)⟩,
    ⟨678, 993, 4, (20565 / 1174 : ℚ), (10365 / 587 : ℚ)⟩,
    ⟨726, 987, 4, (20655 / 1174 : ℚ), (10410 / 587 : ℚ)⟩,
    ⟨769, 946, 4, (10635 / 587 : ℚ), (21435 / 1174 : ℚ)⟩,
    ⟨815, 927, 4, (21555 / 1174 : ℚ), (10860 / 587 : ℚ)⟩,
    ⟨856, 897, 4, (22005 / 1174 : ℚ), (11085 / 587 : ℚ)⟩,
    ⟨897, 848, 4, (11370 / 587 : ℚ), (22905 / 1174 : ℚ)⟩,
    ⟨935, 829, 4, (23025 / 1174 : ℚ), (11595 / 587 : ℚ)⟩,
    ⟨972, 766, 4, (11985 / 587 : ℚ), (24135 / 1174 : ℚ)⟩,
    ⟨1005, 767, 4, (23955 / 1174 : ℚ), (12060 / 587 : ℚ)⟩,
    ⟨1039, 701, 4, (24945 / 1174 : ℚ), (12555 / 587 : ℚ)⟩,
    ⟨1066, 674, 4, (12675 / 587 : ℚ), (25515 / 1174 : ℚ)⟩,
    ⟨1097, 648, 4, (12870 / 587 : ℚ), (25905 / 1174 : ℚ)⟩,
    ⟨1123, 624, 4, (13050 / 587 : ℚ), (26265 / 1174 : ℚ)⟩,
    ⟨1148, 579, 4, (26775 / 1174 : ℚ), (13470 / 587 : ℚ)⟩,
    ⟨1173, 540, 4, (13680 / 587 : ℚ), (27525 / 1174 : ℚ)⟩,
    ⟨1197, 517, 4, (27705 / 1174 : ℚ), (13935 / 587 : ℚ)⟩,
    ⟨1220, 493, 4, (28065 / 1174 : ℚ), (14115 / 587 : ℚ)⟩,
    ⟨1240, 471, 4, (28395 / 1174 : ℚ), (14280 / 587 : ℚ)⟩,
    ⟨1258, 431, 4, (28995 / 1174 : ℚ), (14580 / 587 : ℚ)⟩,
    ⟨1279, 351, 4, (30195 / 1174 : ℚ), (15180 / 587 : ℚ)⟩,
    ⟨1294, 368, 4, (14970 / 587 : ℚ), (30105 / 1174 : ℚ)⟩,
    ⟨1314, 338, 4, (15195 / 587 : ℚ), (30555 / 1174 : ℚ)⟩,
    ⟨1331, 316, 4, (15360 / 587 : ℚ), (30885 / 1174 : ℚ)⟩,
    ⟨1342, 239, 4, (31875 / 1174 : ℚ), (16020 / 587 : ℚ)⟩,
    ⟨1361, 168, 6, (16455 / 587 : ℚ), (33135 / 1174 : ℚ)⟩,
    ⟨1374, 229, 6, (31995 / 1174 : ℚ), (16110 / 587 : ℚ)⟩,
    ⟨1388, 176, 6, (16395 / 587 : ℚ), (33015 / 1174 : ℚ)⟩,
    ⟨1401, 110, 6, (16890 / 587 : ℚ), (34005 / 1174 : ℚ)⟩,
    ⟨1413, 96, 6, (16995 / 587 : ℚ), (34215 / 1174 : ℚ)⟩,
    ⟨1424, 111, 6, (33765 / 1174 : ℚ), (16995 / 587 : ℚ)⟩,
    ⟨1438, 119, 6, (33645 / 1174 : ℚ), (16935 / 587 : ℚ)⟩,
    ⟨1447, 75, 6, (34305 / 1174 : ℚ), (17265 / 587 : ℚ)⟩]


/-- All four numbered CIFAR horizontal anchors are retained. -/
structure CifarCalibration where
  slope : ℝ
  origin : ℝ
  positive : 0 < slope
  origin_bounds : (543 : ℝ) ≤ origin ∧ origin ≤ 546
  tick1 : ∃ p : ℝ, 907 ≤ p ∧ p ≤ 910 ∧ slope * (p - origin) = 1
  tick2 : ∃ p : ℝ, 1270 ≤ p ∧ p ≤ 1273 ∧ slope * (p - origin) = 2
  tick3 : ∃ p : ℝ, 1634 ≤ p ∧ p ≤ 1637 ∧ slope * (p - origin) = 3

noncomputable def CifarCalibration.loss (a : CifarCalibration) (x : ℝ) : ℝ :=
  Real.exp (Real.log 10 * (-4 + a.slope * (x - a.origin)))

theorem CifarCalibration.slope_bounds (a : CifarCalibration) :
    (3 / 1094 : ℝ) ≤ a.slope ∧ a.slope ≤ 3 / 1088 := by
  obtain ⟨p, hl, hu, eq⟩ := a.tick3
  have h₁ := mul_le_mul_of_nonneg_left
    (show p - a.origin ≤ 1094 by linarith [a.origin_bounds.1]) a.positive.le
  have h₂ := mul_le_mul_of_nonneg_left
    (show (1088 : ℝ) ≤ p - a.origin by linarith [a.origin_bounds.2]) a.positive.le
  constructor <;> nlinarith

structure ImageNetCalibration where
  slope : ℝ
  origin : ℝ
  positive : 0 < slope
  origin_bounds : (164 : ℝ) ≤ origin ∧ origin ≤ 167

noncomputable def ImageNetCalibration.loss (a : ImageNetCalibration) (x : ℝ) : ℝ :=
  Real.exp (a.slope * (x - a.origin))

/-- Tick compatibility is separate from per-mark interval admission. -/
def imageNetOrdinateTicks (f : ℝ → ℝ) : Prop :=
  (∃ p : ℝ, 20 ≤ p ∧ p ≤ 23 ∧ f p = 30) ∧
  (∃ p : ℝ, 411 ≤ p ∧ p ≤ 414 ∧ f p = 25) ∧
  (∃ p : ℝ, 803 ≤ p ∧ p ≤ 806 ∧ f p = 20) ∧
  (∃ p : ℝ, 1194 ≤ p ∧ p ≤ 1197 ∧ f p = 15)

def cifarOrdinateTicks (f : ℝ → ℝ) : Prop :=
  (∃ p : ℝ, 28 ≤ p ∧ p ≤ 31 ∧ f p = 5) ∧
  (∃ p : ℝ, 322 ≤ p ∧ p ≤ 325 ∧ f p = 9 / 2) ∧
  (∃ p : ℝ, 615 ≤ p ∧ p ≤ 618 ∧ f p = 4) ∧
  (∃ p : ℝ, 909 ≤ p ∧ p ≤ 912 ∧ f p = 7 / 2) ∧
  (∃ p : ℝ, 1203 ≤ p ∧ p ≤ 1206 ∧ f p = 3)

def affineOrdinate (f : ℝ → ℝ) : Prop :=
  ∃ offset slope : ℝ, 0 < slope ∧ ∀ y, f y = offset - slope * y


/-- The smaller lower x endpoint and a lower bound on centre separation. -/
def cifarLowerPixel (i : Fin 61) (j : Fin 68) : ℚ :=
  min (cifarAdam i).xLower (cifarAdamW j).xLower

def cifarPixelGap (i : Fin 61) (j : Fin 68) : ℚ :=
  max ((cifarAdam i).xLower - (cifarAdamW j).xUpper)
    ((cifarAdamW j).xLower - (cifarAdam i).xUpper)

/-- Exhaustive rational coordinate certificate, conditional only on the
necessary shared-ordinate test. These bounds do not compare measured errors. -/
def cifarBadPairCertificate (i : Fin 61) (j : Fin 68) : Prop :=
  (cifarAdamW j).yLower ≤ (cifarAdam i).yUpper →
    (519 ≤ cifarLowerPixel i j ∧ 120 ≤ cifarPixelGap i j) ∨
    (546 ≤ cifarLowerPixel i j ∧ 12 ≤ cifarPixelGap i j) ∨
    (1276 ≤ cifarLowerPixel i j ∧ 3 ≤ cifarPixelGap i j)

/-- Expose the rational predicate to computable instance synthesis. -/
local instance cifarBadPairCertificateDecidable (i : Fin 61) (j : Fin 68) :
    Decidable (cifarBadPairCertificate i j) := by
  unfold cifarBadPairCertificate
  infer_instance

/- Separate rows keep each kernel arithmetic certificate bounded. -/

private theorem cifar_bad_row0 : ∀ j : Fin 68, cifarBadPairCertificate 0 j := by
  decide +kernel

private theorem cifar_bad_row1 : ∀ j : Fin 68, cifarBadPairCertificate 1 j := by
  decide +kernel

private theorem cifar_bad_row2 : ∀ j : Fin 68, cifarBadPairCertificate 2 j := by
  decide +kernel

private theorem cifar_bad_row3 : ∀ j : Fin 68, cifarBadPairCertificate 3 j := by
  decide +kernel

private theorem cifar_bad_row4 : ∀ j : Fin 68, cifarBadPairCertificate 4 j := by
  decide +kernel

private theorem cifar_bad_row5 : ∀ j : Fin 68, cifarBadPairCertificate 5 j := by
  decide +kernel

private theorem cifar_bad_row6 : ∀ j : Fin 68, cifarBadPairCertificate 6 j := by
  decide +kernel

private theorem cifar_bad_row7 : ∀ j : Fin 68, cifarBadPairCertificate 7 j := by
  decide +kernel

private theorem cifar_bad_row8 : ∀ j : Fin 68, cifarBadPairCertificate 8 j := by
  decide +kernel

private theorem cifar_bad_row9 : ∀ j : Fin 68, cifarBadPairCertificate 9 j := by
  decide +kernel

private theorem cifar_bad_row10 : ∀ j : Fin 68, cifarBadPairCertificate 10 j := by
  decide +kernel

private theorem cifar_bad_row11 : ∀ j : Fin 68, cifarBadPairCertificate 11 j := by
  decide +kernel

private theorem cifar_bad_row12 : ∀ j : Fin 68, cifarBadPairCertificate 12 j := by
  decide +kernel

private theorem cifar_bad_row13 : ∀ j : Fin 68, cifarBadPairCertificate 13 j := by
  decide +kernel

private theorem cifar_bad_row14 : ∀ j : Fin 68, cifarBadPairCertificate 14 j := by
  decide +kernel

private theorem cifar_bad_row15 : ∀ j : Fin 68, cifarBadPairCertificate 15 j := by
  decide +kernel

private theorem cifar_bad_row16 : ∀ j : Fin 68, cifarBadPairCertificate 16 j := by
  decide +kernel

private theorem cifar_bad_row17 : ∀ j : Fin 68, cifarBadPairCertificate 17 j := by
  decide +kernel

private theorem cifar_bad_row18 : ∀ j : Fin 68, cifarBadPairCertificate 18 j := by
  decide +kernel

private theorem cifar_bad_row19 : ∀ j : Fin 68, cifarBadPairCertificate 19 j := by
  decide +kernel

private theorem cifar_bad_row20 : ∀ j : Fin 68, cifarBadPairCertificate 20 j := by
  decide +kernel

private theorem cifar_bad_row21 : ∀ j : Fin 68, cifarBadPairCertificate 21 j := by
  decide +kernel

private theorem cifar_bad_row22 : ∀ j : Fin 68, cifarBadPairCertificate 22 j := by
  decide +kernel

private theorem cifar_bad_row23 : ∀ j : Fin 68, cifarBadPairCertificate 23 j := by
  decide +kernel

private theorem cifar_bad_row24 : ∀ j : Fin 68, cifarBadPairCertificate 24 j := by
  decide +kernel

private theorem cifar_bad_row25 : ∀ j : Fin 68, cifarBadPairCertificate 25 j := by
  decide +kernel

private theorem cifar_bad_row26 : ∀ j : Fin 68, cifarBadPairCertificate 26 j := by
  decide +kernel

private theorem cifar_bad_row27 : ∀ j : Fin 68, cifarBadPairCertificate 27 j := by
  decide +kernel

private theorem cifar_bad_row28 : ∀ j : Fin 68, cifarBadPairCertificate 28 j := by
  decide +kernel

private theorem cifar_bad_row29 : ∀ j : Fin 68, cifarBadPairCertificate 29 j := by
  decide +kernel

private theorem cifar_bad_row30 : ∀ j : Fin 68, cifarBadPairCertificate 30 j := by
  decide +kernel

private theorem cifar_bad_row31 : ∀ j : Fin 68, cifarBadPairCertificate 31 j := by
  decide +kernel

private theorem cifar_bad_row32 : ∀ j : Fin 68, cifarBadPairCertificate 32 j := by
  decide +kernel

private theorem cifar_bad_row33 : ∀ j : Fin 68, cifarBadPairCertificate 33 j := by
  decide +kernel

private theorem cifar_bad_row34 : ∀ j : Fin 68, cifarBadPairCertificate 34 j := by
  decide +kernel

private theorem cifar_bad_row35 : ∀ j : Fin 68, cifarBadPairCertificate 35 j := by
  decide +kernel

private theorem cifar_bad_row36 : ∀ j : Fin 68, cifarBadPairCertificate 36 j := by
  decide +kernel

private theorem cifar_bad_row37 : ∀ j : Fin 68, cifarBadPairCertificate 37 j := by
  decide +kernel

private theorem cifar_bad_row38 : ∀ j : Fin 68, cifarBadPairCertificate 38 j := by
  decide +kernel

private theorem cifar_bad_row39 : ∀ j : Fin 68, cifarBadPairCertificate 39 j := by
  decide +kernel

private theorem cifar_bad_row40 : ∀ j : Fin 68, cifarBadPairCertificate 40 j := by
  decide +kernel

private theorem cifar_bad_row41 : ∀ j : Fin 68, cifarBadPairCertificate 41 j := by
  decide +kernel

private theorem cifar_bad_row42 : ∀ j : Fin 68, cifarBadPairCertificate 42 j := by
  decide +kernel

private theorem cifar_bad_row43 : ∀ j : Fin 68, cifarBadPairCertificate 43 j := by
  decide +kernel

private theorem cifar_bad_row44 : ∀ j : Fin 68, cifarBadPairCertificate 44 j := by
  decide +kernel

private theorem cifar_bad_row45 : ∀ j : Fin 68, cifarBadPairCertificate 45 j := by
  decide +kernel

private theorem cifar_bad_row46 : ∀ j : Fin 68, cifarBadPairCertificate 46 j := by
  decide +kernel

private theorem cifar_bad_row47 : ∀ j : Fin 68, cifarBadPairCertificate 47 j := by
  decide +kernel

private theorem cifar_bad_row48 : ∀ j : Fin 68, cifarBadPairCertificate 48 j := by
  decide +kernel

private theorem cifar_bad_row49 : ∀ j : Fin 68, cifarBadPairCertificate 49 j := by
  decide +kernel

private theorem cifar_bad_row50 : ∀ j : Fin 68, cifarBadPairCertificate 50 j := by
  decide +kernel

private theorem cifar_bad_row51 : ∀ j : Fin 68, cifarBadPairCertificate 51 j := by
  decide +kernel

private theorem cifar_bad_row52 : ∀ j : Fin 68, cifarBadPairCertificate 52 j := by
  decide +kernel

private theorem cifar_bad_row53 : ∀ j : Fin 68, cifarBadPairCertificate 53 j := by
  decide +kernel

private theorem cifar_bad_row54 : ∀ j : Fin 68, cifarBadPairCertificate 54 j := by
  decide +kernel

private theorem cifar_bad_row55 : ∀ j : Fin 68, cifarBadPairCertificate 55 j := by
  decide +kernel

private theorem cifar_bad_row56 : ∀ j : Fin 68, cifarBadPairCertificate 56 j := by
  decide +kernel

private theorem cifar_bad_row57 : ∀ j : Fin 68, cifarBadPairCertificate 57 j := by
  decide +kernel

private theorem cifar_bad_row58 : ∀ j : Fin 68, cifarBadPairCertificate 58 j := by
  decide +kernel

private theorem cifar_bad_row59 : ∀ j : Fin 68, cifarBadPairCertificate 59 j := by
  decide +kernel

private theorem cifar_bad_row60 : ∀ j : Fin 68, cifarBadPairCertificate 60 j := by
  decide +kernel

theorem cifar_possible_bad_certificate (i : Fin 61) (j : Fin 68) :
    cifarBadPairCertificate i j := by
  fin_cases i
  · exact cifar_bad_row0 j
  · exact cifar_bad_row1 j
  · exact cifar_bad_row2 j
  · exact cifar_bad_row3 j
  · exact cifar_bad_row4 j
  · exact cifar_bad_row5 j
  · exact cifar_bad_row6 j
  · exact cifar_bad_row7 j
  · exact cifar_bad_row8 j
  · exact cifar_bad_row9 j
  · exact cifar_bad_row10 j
  · exact cifar_bad_row11 j
  · exact cifar_bad_row12 j
  · exact cifar_bad_row13 j
  · exact cifar_bad_row14 j
  · exact cifar_bad_row15 j
  · exact cifar_bad_row16 j
  · exact cifar_bad_row17 j
  · exact cifar_bad_row18 j
  · exact cifar_bad_row19 j
  · exact cifar_bad_row20 j
  · exact cifar_bad_row21 j
  · exact cifar_bad_row22 j
  · exact cifar_bad_row23 j
  · exact cifar_bad_row24 j
  · exact cifar_bad_row25 j
  · exact cifar_bad_row26 j
  · exact cifar_bad_row27 j
  · exact cifar_bad_row28 j
  · exact cifar_bad_row29 j
  · exact cifar_bad_row30 j
  · exact cifar_bad_row31 j
  · exact cifar_bad_row32 j
  · exact cifar_bad_row33 j
  · exact cifar_bad_row34 j
  · exact cifar_bad_row35 j
  · exact cifar_bad_row36 j
  · exact cifar_bad_row37 j
  · exact cifar_bad_row38 j
  · exact cifar_bad_row39 j
  · exact cifar_bad_row40 j
  · exact cifar_bad_row41 j
  · exact cifar_bad_row42 j
  · exact cifar_bad_row43 j
  · exact cifar_bad_row44 j
  · exact cifar_bad_row45 j
  · exact cifar_bad_row46 j
  · exact cifar_bad_row47 j
  · exact cifar_bad_row48 j
  · exact cifar_bad_row49 j
  · exact cifar_bad_row50 j
  · exact cifar_bad_row51 j
  · exact cifar_bad_row52 j
  · exact cifar_bad_row53 j
  · exact cifar_bad_row54 j
  · exact cifar_bad_row55 j
  · exact cifar_bad_row56 j
  · exact cifar_bad_row57 j
  · exact cifar_bad_row58 j
  · exact cifar_bad_row59 j
  · exact cifar_bad_row60 j

end AdamW.ReportedSelectedPairedData

