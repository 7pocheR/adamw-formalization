import AdamW.ExecutionPaperInputs

/-!
Explicit judgment criteria for qualitative readings of reported comparisons.

The Figure 2 quantities below retain the designated runs, meanings and
`ReportedHolds` premises of `ExecutionPaperInputs`. Differences are percentage
points of reported test error. Their intervals are figure-reading bounds, not
statistical confidence intervals. An effectiveness predicate and its numerical
criterion are additional hypotheses; no threshold is selected as scientifically
appropriate here.
-/

namespace AdamW.AnnotationJudgment

open Execution Execution.Paper

/-- A judgment requiring a strict improvement above a threshold is excluded by
an upper bound at or below that threshold. -/
theorem not_judgment_of_upper_bound {Judgment : Prop} {benefit upper threshold : ℚ}
    (hupper : benefit ≤ upper) (hthreshold : upper ≤ threshold)
    (criterion : Judgment → threshold < benefit) : ¬ Judgment := by
  intro h
  exact (not_lt_of_ge (le_trans hupper hthreshold)) (criterion h)

/-- A proved lower bound can discharge an explicitly supplied strict-margin
criterion, for example a chosen interpretation of a substantial improvement. -/
theorem judgment_of_lower_bound {Judgment : Prop} {benefit lower threshold : ℚ}
    (hlower : lower ≤ benefit) (hthreshold : threshold < lower)
    (criterion : threshold < benefit → Judgment) : Judgment :=
  criterion (lt_of_lt_of_le hthreshold hlower)

/-- A closed numerical lower-bound criterion retains its boundary case. -/
theorem judgment_of_nonstrict_lower_bound {Judgment : Prop} {benefit lower threshold : ℚ}
    (hlower : lower ≤ benefit) (hthreshold : threshold ≤ lower)
    (criterion : threshold ≤ benefit → Judgment) : Judgment :=
  criterion (le_trans hthreshold hlower)

/-- A proved upper bound on a distance or gap can discharge an explicitly
supplied tolerance criterion, for example comparability or near optimality. -/
theorem judgment_of_tolerance {Judgment : Prop} {gap upper tolerance : ℚ}
    (hupper : gap ≤ upper) (htolerance : upper ≤ tolerance)
    (criterion : gap ≤ tolerance → Judgment) : Judgment :=
  criterion (le_trans hupper htolerance)

/-- A two-sided difference bound supplies an explicit absolute-distance
criterion for a chosen tolerance. -/
theorem judgment_of_two_sided_tolerance {Judgment : Prop} {difference upper tolerance : ℚ}
    (hlower : -upper ≤ difference) (hupper : difference ≤ upper)
    (htolerance : upper ≤ tolerance)
    (criterion : |difference| ≤ tolerance → Judgment) : Judgment :=
  criterion (abs_le.mpr ⟨le_trans (neg_le_neg htolerance) hlower,
    le_trans hupper htolerance⟩)

/-- The Figure 2 Adam benefit is the zero-L2 minimum minus the positive-L2
minimum. The two actual reported observations bound it by `[1/16, 1/2]`. -/
theorem adam_l2_benefit_bounds (adam : DesignatedRuns)
    (hap : ReportedHolds f2AdamNonzeroMin adam.runs)
    (haz : ReportedHolds f2AdamZeroMin adam.runs) :
    ∃ ap az : ℚ, f2AdamNonzeroMin.meaning.quantity adam.runs = some ap ∧
      f2AdamZeroMin.meaning.quantity adam.runs = some az ∧
      1 / 16 ≤ az - ap ∧ az - ap ≤ 1 / 2 := by
  obtain ⟨ap, hqp, p1, p2⟩ := holds_figure hap rfl
  obtain ⟨az, hqz, z1, z2⟩ := holds_figure haz rfl
  exact ⟨ap, az, hqp, hqz, by linarith, by linarith⟩

/-- The bound concerns these identified quantities, not independent values
introduced solely for the judgment criterion. -/
theorem adam_l2_benefit_bounds_of_quantities (adam : DesignatedRuns)
    (hap : ReportedHolds f2AdamNonzeroMin adam.runs)
    (haz : ReportedHolds f2AdamZeroMin adam.runs) {ap az : ℚ}
    (hqp : f2AdamNonzeroMin.meaning.quantity adam.runs = some ap)
    (hqz : f2AdamZeroMin.meaning.quantity adam.runs = some az) :
    1 / 16 ≤ az - ap ∧ az - ap ≤ 1 / 2 := by
  obtain ⟨ap', az', hp', hz', hlo, hhi⟩ := adam_l2_benefit_bounds adam hap haz
  have hp : ap' = ap := Option.some.inj (hp'.symm.trans hqp)
  have hz : az' = az := Option.some.inj (hz'.symm.trans hqz)
  simpa only [hp, hz] using And.intro hlo hhi

/-- THEORY-008 under an explicit absolute effectiveness criterion. This
concludes only that the chosen predicate is false for the designated Figure 2
comparison, conditional on its threshold requirement. -/
theorem adam_not_effective_of_threshold (adam : DesignatedRuns)
    (hap : ReportedHolds f2AdamNonzeroMin adam.runs)
    (haz : ReportedHolds f2AdamZeroMin adam.runs) {ap az threshold : ℚ}
    (hqp : f2AdamNonzeroMin.meaning.quantity adam.runs = some ap)
    (hqz : f2AdamZeroMin.meaning.quantity adam.runs = some az)
    {Effective : Prop} (hthreshold : 1 / 2 ≤ threshold)
    (criterion : Effective → threshold < az - ap) : ¬ Effective := by
  exact not_judgment_of_upper_bound
    (adam_l2_benefit_bounds_of_quantities adam hap haz hqp hqz).2 hthreshold criterion

/-- The accepted four-premise comparison, with every quantity identified,
together with the explicit Adam benefit interval. -/
theorem sgd_adam_l2_benefit_bounds_of_quantities (sgd adam : DesignatedRuns)
    (hsp : ReportedHolds f2SgdNonzeroMin sgd.runs)
    (hsz : ReportedHolds f2SgdZeroMin sgd.runs)
    (hap : ReportedHolds f2AdamNonzeroMin adam.runs)
    (haz : ReportedHolds f2AdamZeroMin adam.runs) {sp sz ap az : ℚ}
    (hqsp : f2SgdNonzeroMin.meaning.quantity sgd.runs = some sp)
    (hqsz : f2SgdZeroMin.meaning.quantity sgd.runs = some sz)
    (hqap : f2AdamNonzeroMin.meaning.quantity adam.runs = some ap)
    (hqaz : f2AdamZeroMin.meaning.quantity adam.runs = some az) :
    (29 / 16 ≤ sz - sp ∧ sz - sp ≤ 35 / 16) ∧
      (1 / 16 ≤ az - ap ∧ az - ap ≤ 1 / 2) ∧ az - ap < sz - sp := by
  obtain ⟨sp', sz', ap', az', hsp', hsz', hap', haz', _, hslo, hshi, hlt, _, _⟩ :=
    sgd_l2_benefit sgd adam hsp hsz hap haz
  have esp : sp' = sp := Option.some.inj (hsp'.symm.trans hqsp)
  have esz : sz' = sz := Option.some.inj (hsz'.symm.trans hqsz)
  have eap : ap' = ap := Option.some.inj (hap'.symm.trans hqap)
  have eaz : az' = az := Option.some.inj (haz'.symm.trans hqaz)
  refine ⟨?_, adam_l2_benefit_bounds_of_quantities adam hap haz hqap hqaz, ?_⟩
  · simpa only [esp, esz] using And.intro hslo hshi
  · simpa only [esp, esz, eap, eaz] using hlt

/-- The Adam benefit is at most `8/29` of the positive SGD benefit, using the
same four reported observations and the quantities they denote. -/
theorem adam_sgd_l2_benefit_ratio_upper (sgd adam : DesignatedRuns)
    (hsp : ReportedHolds f2SgdNonzeroMin sgd.runs)
    (hsz : ReportedHolds f2SgdZeroMin sgd.runs)
    (hap : ReportedHolds f2AdamNonzeroMin adam.runs)
    (haz : ReportedHolds f2AdamZeroMin adam.runs) {sp sz ap az : ℚ}
    (hqsp : f2SgdNonzeroMin.meaning.quantity sgd.runs = some sp)
    (hqsz : f2SgdZeroMin.meaning.quantity sgd.runs = some sz)
    (hqap : f2AdamNonzeroMin.meaning.quantity adam.runs = some ap)
    (hqaz : f2AdamZeroMin.meaning.quantity adam.runs = some az) :
    0 < sz - sp ∧ (az - ap) / (sz - sp) ≤ 8 / 29 := by
  obtain ⟨hs, ha, _⟩ :=
    sgd_adam_l2_benefit_bounds_of_quantities sgd adam hsp hsz hap haz hqsp hqsz hqap hqaz
  have hpos : 0 < sz - sp := by linarith [hs.1]
  refine ⟨hpos, (div_le_iff₀ hpos).2 ?_⟩
  linarith [hs.1, ha.2]

/-- A distinct relative effectiveness criterion: effectiveness must require
an Adam benefit greater than a selected fraction of the SGD benefit. -/
theorem adam_not_effective_of_relative_threshold (sgd adam : DesignatedRuns)
    (hsp : ReportedHolds f2SgdNonzeroMin sgd.runs)
    (hsz : ReportedHolds f2SgdZeroMin sgd.runs)
    (hap : ReportedHolds f2AdamNonzeroMin adam.runs)
    (haz : ReportedHolds f2AdamZeroMin adam.runs) {sp sz ap az fraction : ℚ}
    (hqsp : f2SgdNonzeroMin.meaning.quantity sgd.runs = some sp)
    (hqsz : f2SgdZeroMin.meaning.quantity sgd.runs = some sz)
    (hqap : f2AdamNonzeroMin.meaning.quantity adam.runs = some ap)
    (hqaz : f2AdamZeroMin.meaning.quantity adam.runs = some az)
    {Effective : Prop} (hfraction : 8 / 29 ≤ fraction)
    (criterion : Effective → fraction * (sz - sp) < az - ap) : ¬ Effective := by
  obtain ⟨hpos, hratio⟩ :=
    adam_sgd_l2_benefit_ratio_upper sgd adam hsp hsz hap haz hqsp hqsz hqap hqaz
  have hbound : az - ap ≤ fraction * (sz - sp) :=
    le_trans ((div_le_iff₀ hpos).1 hratio)
      (mul_le_mul_of_nonneg_right hfraction (le_of_lt hpos))
  intro h
  exact (not_lt_of_ge hbound) (criterion h)

end AdamW.AnnotationJudgment
