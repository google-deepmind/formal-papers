module

public import PaperLib.Geometry.Incidence.NeutralGeometry.Protractor

/-!
# Segment Midpoints, the Crossbar Theorem, Vertical Angles, and Triangle Congruence

Ray point-off laws, segment midpoints, opposite rays, half-plane separation, the Crossbar Theorem,
vertical angles, same-side angle ordering, angle bisectors, and triangle congruence (SAS, ASA, Pons
Asinorum and converse, and SSS) in `namespace BirkhoffGeometry`, with pullbacks and witnesses.

## Main declarations

- `BirkhoffGeometry.IsMetricMidpoint`, `BirkhoffGeometry.OppositeSide`,
  `BirkhoffGeometry.IsAngleBisectorPoint`, `BirkhoffGeometry.AreCongruentTriangles`.
- `BirkhoffGeometry.IsMetricGeometry.existsUnique_mem_metricRay_dist_eq`,
  `BirkhoffGeometry.IsMetricGeometry.midpoint`,
  `BirkhoffGeometry.IsPaschGeometry.oppositeSide_iff_not_sameSide`,
  `BirkhoffGeometry.IsPaschGeometry.existsUnique_inter_openMetricSegment_of_mem_angleInterior`,
  `BirkhoffGeometry.IsProtractorGeometry.ang_eq_of_metricBetween_vertical`,
  `BirkhoffGeometry.IsProtractorGeometry.mem_angleInterior_iff_ang_lt`,
  `BirkhoffGeometry.IsProtractorGeometry.existsUnique_mem_openMetricSegment_isAngleBisectorPoint`.
- `BirkhoffGeometry.IsNeutralGeometry.areCongruentTriangles_of_sas`,
  `BirkhoffGeometry.IsNeutralGeometry.areCongruentTriangles_of_asa`,
  `BirkhoffGeometry.IsNeutralGeometry.dist_eq_iff_ang_eq`,
  `BirkhoffGeometry.IsNeutralGeometry.areCongruentTriangles_of_sss`.
-/

@[expose] public section

namespace BirkhoffGeometry

section Definitions
variable {P : Type*}
/-- Point $m \in P$ is a *metric midpoint* of $[a, b]$ if $m \in [a, b]$ and $d(a, m) = d(m, b)$. -/
def IsMetricMidpoint (L : Set (Set P)) (d : P → P → ℝ) (m a b : P) : Prop :=
  m ∈ metricSegment L d a b ∧ d a m = d m b

/-- Definitional unfolding of `BirkhoffGeometry.IsMetricMidpoint`. -/
lemma isMetricMidpoint_def (L : Set (Set P)) (d : P → P → ℝ) (m a b : P) :
    IsMetricMidpoint L d m a b = (m ∈ metricSegment L d a b ∧ d a m = d m b) := rfl

/-- Characterization of `BirkhoffGeometry.IsMetricMidpoint` via membership in `[a, b]` and equal
distances to the endpoints. -/
@[simp, grind =] lemma isMetricMidpoint_iff {L : Set (Set P)} {d : P → P → ℝ} {m a b : P} :
    IsMetricMidpoint L d m a b ↔ m ∈ metricSegment L d a b ∧ d a m = d m b := Iff.rfl

/-- Points $p, q$ lie on *opposite sides* of $l$ if $p, q \notin l$ and $(p, q)$ meets $l$. -/
def OppositeSide (L : Set (Set P)) (d : P → P → ℝ) (l : Set P) (p q : P) : Prop :=
  p ∉ l ∧ q ∉ l ∧ (openMetricSegment L d p q ∩ l).Nonempty

/-- Definitional unfolding of `BirkhoffGeometry.OppositeSide`. -/
lemma oppositeSide_def (L : Set (Set P)) (d : P → P → ℝ) (l : Set P) (p q : P) :
    OppositeSide L d l p q = (p ∉ l ∧ q ∉ l ∧ (openMetricSegment L d p q ∩ l).Nonempty) := rfl

/-- Characterization of `BirkhoffGeometry.OppositeSide` via non-membership in $l$ and nonempty
intersection of the open segment with $l$. -/
@[simp, grind =] lemma oppositeSide_iff {L : Set (Set P)} {d : P → P → ℝ} {l : Set P} {p q : P} :
    OppositeSide L d l p q ↔ p ∉ l ∧ q ∉ l ∧ (openMetricSegment L d p q ∩ l).Nonempty := Iff.rfl

/-- Point $p$ bisects $\angle bac$ if $p$ is interior and $\mathrm{ang}(b,a,p) =
\mathrm{ang}(p,a,c)$. -/
def IsAngleBisectorPoint (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) (a b c p : P) :
    Prop := p ∈ angleInterior L d a b c ∧ ang b a p = ang p a c

/-- Definitional unfolding of `BirkhoffGeometry.IsAngleBisectorPoint`. -/
lemma isAngleBisectorPoint_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ)
    (a b c p : P) : IsAngleBisectorPoint L d ang a b c p =
      (p ∈ angleInterior L d a b c ∧ ang b a p = ang p a c) := rfl

/-- Characterization of `BirkhoffGeometry.IsAngleBisectorPoint` via angle-interior membership and
equality of the two split angles. -/
@[simp, grind =] lemma isAngleBisectorPoint_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} {a b c p : P} : IsAngleBisectorPoint L d ang a b c p ↔
      p ∈ angleInterior L d a b c ∧ ang b a p = ang p a c := Iff.rfl

/-- Non-collinear triangles are *congruent* if all corresponding sides and angles agree. -/
def AreCongruentTriangles (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ)
    (a b c a' b' c' : P) : Prop :=
  ¬ AreCollinear L a b c ∧ ¬ AreCollinear L a' b' c' ∧ d a b = d a' b' ∧ d b c = d b' c' ∧
    d a c = d a' c' ∧ ang b a c = ang b' a' c' ∧ ang a b c = ang a' b' c' ∧ ang a c b = ang a' c' b'

/-- Definitional unfolding of `BirkhoffGeometry.AreCongruentTriangles`. -/
lemma areCongruentTriangles_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ)
    (a b c a' b' c' : P) : AreCongruentTriangles L d ang a b c a' b' c' =
      (¬ AreCollinear L a b c ∧ ¬ AreCollinear L a' b' c' ∧ d a b = d a' b' ∧ d b c = d b' c' ∧
        d a c = d a' c' ∧ ang b a c = ang b' a' c' ∧ ang a b c = ang a' b' c' ∧
        ang a c b = ang a' c' b') := rfl

/-- Characterization of `BirkhoffGeometry.AreCongruentTriangles` by non-collinearity and equality
of all three corresponding sides and angles. -/
@[simp, grind =] lemma areCongruentTriangles_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} {a b c a' b' c' : P} : AreCongruentTriangles L d ang a b c a' b' c' ↔
      ¬ AreCollinear L a b c ∧ ¬ AreCollinear L a' b' c' ∧ d a b = d a' b' ∧ d b c = d b' c' ∧
        d a c = d a' c' ∧ ang b a c = ang b' a' c' ∧ ang a b c = ang a' b' c' ∧
        ang a c b = ang a' c' b' := Iff.rfl
end Definitions

section Pullback
variable {P₁ P₂ : Type*} (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ)
  (ang₂ : P₂ → P₂ → P₂ → ℝ)
/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.IsMetricMidpoint`. -/
theorem isMetricMidpoint_comap (m a b : P₁) :
    IsMetricMidpoint (comapLines e L₂) (comapDist e d₂) m a b ↔
      IsMetricMidpoint L₂ d₂ (e m) (e a) (e b) := by
  simp [isMetricMidpoint_iff, metricSegment_comap]

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.OppositeSide`. -/
theorem oppositeSide_comap (l : Set P₁) (p q : P₁) :
    OppositeSide (comapLines e L₂) (comapDist e d₂) l p q ↔
      OppositeSide L₂ d₂ (e.symm ⁻¹' l) (e p) (e q) := by
  simp only [oppositeSide_iff, openMetricSegment_comap, Set.mem_preimage, Equiv.symm_apply_apply]
  exact ⟨fun ⟨hp, hq, w, hwpq, hwl⟩ ↦ ⟨hp, hq, e w, hwpq, by simpa using hwl⟩,
    fun ⟨hp, hq, y, hypq, hyl⟩ ↦ ⟨hp, hq, e.symm y, by simpa using hypq, hyl⟩⟩

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.IsAngleBisectorPoint`. -/
theorem isAngleBisectorPoint_comap (a b c p : P₁) :
    IsAngleBisectorPoint (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) a b c p ↔
      IsAngleBisectorPoint L₂ d₂ ang₂ (e a) (e b) (e c) (e p) := by
  simp [isAngleBisectorPoint_iff, angleInterior_comap]

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.AreCongruentTriangles`. -/
theorem areCongruentTriangles_comap (a b c a' b' c' : P₁) :
    AreCongruentTriangles (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) a b c a' b' c' ↔
      AreCongruentTriangles L₂ d₂ ang₂ (e a) (e b) (e c) (e a') (e b') (e c') := by
  simp only [areCongruentTriangles_iff, areCollinear_comapLines, comapDist_apply, comapAngle_apply]
end Pullback

section CoreTheorems
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
/-- The apex $a$ always belongs to `metricRay L d a b`. -/
lemma left_mem_metricRay (L : Set (Set P)) (d : P → P → ℝ) (a b : P) :
    a ∈ metricRay L d a b := mem_metricRay_iff.mpr (Or.inl rfl)

/-- The directing point $b$ always belongs to `metricRay L d a b`. -/
lemma right_mem_metricRay (L : Set (Set P)) (d : P → P → ℝ) (a b : P) :
    b ∈ metricRay L d a b := mem_metricRay_iff.mpr (Or.inr (Or.inl rfl))

/-- When $a \neq b$, the directing point $b$ belongs to the open ray `metricRay L d a b \ {a}`. -/
lemma right_mem_metricRay_sdiff {a b : P} (hab : a ≠ b) : b ∈ metricRay L d a b \ {a} :=
  ⟨right_mem_metricRay L d a b, fun h ↦ hab (Set.mem_singleton_iff.mp h).symm⟩

/-- If $x * a * y$ in an incidence geometry, the lines $\overleftrightarrow{xy}$,
$\overleftrightarrow{ax}$, and $\overleftrightarrow{ay}$ all coincide. -/
lemma lineThrough_eq_of_metricBetween_mid (hL : IsIncidenceGeometry L) {x a y : P}
    (hbtw : MetricBetween L d x a y) :
    lineThrough L x y = lineThrough L a y ∧ lineThrough L a x = lineThrough L a y := by
  obtain ⟨hxa, hay, hxy, hcol, _⟩ := metricBetween_iff.mp hbtw
  have ha_xy := (areCollinear_iff_mem_lineThrough hL hxy a).mp hcol.perm₂₃
  have h1 := eq_lineThrough_of_mem hL hay (lineThrough_mem hL hxy) ha_xy
    (mem_lineThrough_right L x y)
  exact ⟨h1, ((eq_lineThrough_of_mem hL hxa.symm (lineThrough_mem hL hxy) ha_xy
    (mem_lineThrough_left L x y)).symm).trans h1⟩

/-- Given a line $l \in L$ and a point $c \notin l$ in a Pasch geometry, there is a half-plane pair
$(h, h')$ for $l$ with $c \in h$. -/
lemma choose_halfPlane_of_notMem (hP : IsPaschGeometry L d) {l : Set P} (hl : l ∈ L)
    {c : P} (hc : c ∉ l) : ∃ h h' : Set P, IsHalfPlanePairFor L d l h h' ∧ c ∈ h := by
  obtain ⟨h₁, h₂, hh⟩ := hP.satisfiesPlaneSeparation l hl
  rcases ((isHalfPlanePairFor_iff.mp hh).1.symm ▸ hc : c ∈ h₁ ∪ h₂) with hc₁ | hc₂
  · exact ⟨h₁, h₂, hh, hc₁⟩
  · exact ⟨h₂, h₁, hh.symm hP.isMetricGeometry.isDistanceFunction, hc₂⟩

/-- If $x$ lies in half-plane $h$ of $l$ and $y$ lies on the same side of $l$ as $x$, then
$y \in h$. -/
lemma mem_halfPlane_of_sameSide {l h h' : Set P} (hh : IsHalfPlanePairFor L d l h h')
    (hd : IsDistanceFunction d) {x y : P} (hx : x ∈ h) (hss : SameSide L d l x y) : y ∈ h :=
  ((hh.sameSide_iff hd).mp hss).elim And.right fun ⟨hx', _⟩ ↦
    False.elim (Set.disjoint_left.mp (isHalfPlanePairFor_iff.mp hh).2.1 hx hx')

/-- **Point-Off Theorem**: for $a \neq b$ and $r \ge 0$, a unique ray point has $d(a, p) = r$. -/
theorem IsMetricGeometry.existsUnique_mem_metricRay_dist_eq (hM : IsMetricGeometry L d) {a b : P}
    (hab : a ≠ b) {r : ℝ} (hr : 0 ≤ r) : ∃! p : P, p ∈ metricRay L d a b ∧ d a p = r := by
  have hL := hM.isIncidenceGeometry; have hl := lineThrough_mem hL hab
  have ha := mem_lineThrough_left L a b; have hb := mem_lineThrough_right L a b
  obtain ⟨f, hf⟩ := hM.hasRulerPostulate _ hl
  have hfab : f ⟨a, ha⟩ ≠ f ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val (hf.injective h))
  set t : ℝ := if f ⟨a, ha⟩ < f ⟨b, hb⟩ then f ⟨a, ha⟩ + r else f ⟨a, ha⟩ - r
  obtain ⟨x, hx⟩ := hf.surjective t
  have hxray : (x : P) ∈ metricRay L d a b := by
    apply (mem_metricRay_subtype_iff_ruler hl ha hb hab hf x).mpr
    rcases lt_or_gt_of_ne hfab with hlt | hgt
    · exact Or.inl ⟨hlt, by simp only [hx, t, hlt, ite_true]; linarith⟩
    · exact Or.inr ⟨hgt, by simp only [hx, t, not_lt_of_gt hgt, ite_false]; linarith⟩
  have hxdist : d a x.val = r := by
    rw [← hf.abs_sub_eq ⟨a, ha⟩ x, hx]; rcases lt_or_gt_of_ne hfab with hlt | hgt
    · simp only [t, hlt, ite_true, show f ⟨a, ha⟩ - (f ⟨a, ha⟩ + r) = -r by ring, abs_neg,
        abs_of_nonneg hr]
    · simp only [t, not_lt_of_gt hgt, ite_false, show f ⟨a, ha⟩ - (f ⟨a, ha⟩ - r) = r by ring,
        abs_of_nonneg hr]
  refine ⟨x.val, ⟨hxray, hxdist⟩, fun p ⟨hpray, hpdist⟩ ↦ ?_⟩
  have hpl := metricRay_subset_of_mem hL hl ha hb hab hpray
  have hmem := (mem_metricRay_subtype_iff_ruler hl ha hb hab hf ⟨p, hpl⟩).mp hpray
  have habs := (hf.abs_sub_eq ⟨a, ha⟩ ⟨p, hpl⟩).trans hpdist
  have hfp : f ⟨p, hpl⟩ = f x := by
    rw [hx]; rcases lt_or_gt_of_ne hfab with hlt | hgt
    · rw [abs_of_nonpos (by linarith [(hmem.resolve_right fun h ↦ by linarith [h.1]).2])] at habs
      simp only [t, hlt, ite_true]; linarith
    · rw [abs_of_nonneg (by linarith [(hmem.resolve_left fun h ↦ by linarith [h.1]).2])] at habs
      simp only [t, not_lt_of_gt hgt, ite_false]; linarith
  exact congrArg Subtype.val (hf.injective hfp)

/-- Along $\overrightarrow{ab}$ ($a \neq b$), $0 < d(a, p) < d(a, b)$ implies $a * p * b$. -/
theorem IsMetricGeometry.metricBetween_of_mem_metricRay_of_dist_lt (hM : IsMetricGeometry L d)
    {a b p : P} (hab : a ≠ b) (hp : p ∈ metricRay L d a b) (hpos : 0 < d a p)
    (hlt : d a p < d a b) :
    MetricBetween L d a p b := by
  have hd := hM.isDistanceFunction; rcases mem_metricRay_iff.mp hp with rfl | rfl | hapb | habp
  · rw [hd.self] at hpos; exact False.elim (lt_irrefl 0 hpos)
  · exact False.elim (lt_irrefl _ hlt)
  · exact hapb
  · linarith [(metricBetween_iff.mp habp).2.2.2.2, hd.pos_of_ne (metricBetween_iff.mp habp).2.1]

/-- Along $\overrightarrow{ab}$ ($a \neq b$), $d(a, b) < d(a, p)$ implies $a * b * p$. -/
theorem IsMetricGeometry.metricBetween_of_mem_metricRay_of_dist_gt (hM : IsMetricGeometry L d)
    {a b p : P} (hab : a ≠ b) (hp : p ∈ metricRay L d a b) (hgt : d a b < d a p) :
    MetricBetween L d a b p := by
  have hd := hM.isDistanceFunction; rcases mem_metricRay_iff.mp hp with rfl | rfl | hapb | habp
  · rw [hd.self] at hgt; exact False.elim (not_lt_of_ge (hd.nonneg p b) hgt)
  · exact False.elim (lt_irrefl _ hgt)
  · linarith [(metricBetween_iff.mp hapb).2.2.2.2, hd.pos_of_ne (metricBetween_iff.mp hapb).2.1]
  · exact habp

/-- Any $p \neq a$ on ray `metricRay L d a b` ($a \neq b$) generates the same ray from $a$. -/
theorem IsMetricGeometry.metricRay_eq_of_mem (hM : IsMetricGeometry L d) {a b p : P} (hab : a ≠ b)
    (hp : p ∈ metricRay L d a b \ {a}) : metricRay L d a p = metricRay L d a b := by
  have hL := hM.isIncidenceGeometry; have hap : a ≠ p := fun h ↦ hp.2 (h.symm)
  have hl := lineThrough_mem hL hab; have ha := mem_lineThrough_left L a b
  have hb := mem_lineThrough_right L a b; have hpl := metricRay_subset_of_mem hL hl ha hb hab hp.1
  obtain ⟨f, hf⟩ := hM.hasRulerPostulate _ hl
  rw [metricRay_eq_image_ruler hL hl ha hpl hap hf, metricRay_eq_image_ruler hL hl ha hb hab hf]
  have hfab : f ⟨a, ha⟩ ≠ f ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val (hf.injective h))
  have hfap : f ⟨a, ha⟩ ≠ f ⟨p, hpl⟩ := fun h ↦ hap (congrArg Subtype.val (hf.injective h))
  have hmem := (mem_metricRay_subtype_iff_ruler hl ha hb hab hf ⟨p, hpl⟩).mp hp.1
  congr 2; rcases lt_or_gt_of_ne hfab with hlt | hgt
  · simp only [hlt, lt_of_le_of_ne (hmem.resolve_right fun h ↦ by linarith [h.1]).2 hfap, ite_true]
  · simp only [not_lt_of_gt hgt,
      not_lt_of_gt (lt_of_le_of_ne (hmem.resolve_left fun h ↦ by linarith [h.1]).2 hfap.symm),
      ite_false]

/-- Every closed segment $[a, b]$ in a metric geometry admits a unique metric midpoint. -/
theorem IsMetricGeometry.existsUnique_isMetricMidpoint (hM : IsMetricGeometry L d) (a b : P) :
    ∃! m : P, IsMetricMidpoint L d m a b := by
  have hd := hM.isDistanceFunction; obtain rfl | hab := eq_or_ne a b
  · exact ⟨a, ⟨left_mem_metricSegment a a, rfl⟩,
      fun m ⟨hm, _⟩ ↦ by simpa [metricSegment_self] using hm⟩
  · have hdpos := hd.pos_of_ne hab
    obtain ⟨m, ⟨hmray, hmdist⟩, huniq⟩ :=
      hM.existsUnique_mem_metricRay_dist_eq hab (by positivity : 0 ≤ d a b / 2)
    have hbtw := hM.metricBetween_of_mem_metricRay_of_dist_lt hab hmray (by linarith) (by linarith)
    refine ⟨m, ⟨Or.inr (Or.inr hbtw), by linarith [(metricBetween_iff.mp hbtw).2.2.2.2]⟩,
      fun m' ⟨hm'seg, hm'eq⟩ ↦ huniq m' ?_⟩
    rcases mem_metricSegment_iff.mp hm'seg with rfl | rfl | hm'btw
    · rw [hd.self] at hm'eq; linarith
    · rw [hd.self] at hm'eq; linarith
    · exact ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl hm'btw))),
        by linarith [(metricBetween_iff.mp hm'btw).2.2.2.2]⟩

/-- The canonical metric midpoint of $[a, b]$ in a metric geometry $(L, d)$. -/
noncomputable def IsMetricGeometry.midpoint (hM : IsMetricGeometry L d) (a b : P) : P :=
  (hM.existsUnique_isMetricMidpoint a b).choose

/-- Definitional unfolding of `BirkhoffGeometry.IsMetricGeometry.midpoint`. -/
lemma IsMetricGeometry.midpoint_def (hM : IsMetricGeometry L d) (a b : P) :
    hM.midpoint a b = (hM.existsUnique_isMetricMidpoint a b).choose := rfl

/-- The canonical midpoint `hM.midpoint a b` satisfies `BirkhoffGeometry.IsMetricMidpoint`. -/
theorem IsMetricGeometry.midpoint_spec (hM : IsMetricGeometry L d) (a b : P) :
    IsMetricMidpoint L d (hM.midpoint a b) a b :=
  (hM.existsUnique_isMetricMidpoint a b).choose_spec.1

/-- Uniqueness of `hM.midpoint a b`: any metric midpoint of $[a, b]$ equals `hM.midpoint a b`. -/
theorem IsMetricGeometry.midpoint_unique (hM : IsMetricGeometry L d) {m a b : P}
    (hm : IsMetricMidpoint L d m a b) : m = hM.midpoint a b :=
  (hM.existsUnique_isMetricMidpoint a b).choose_spec.2 m hm

/-- Distance from the left endpoint $a$ to `hM.midpoint a b` is $d(a, b) / 2$. -/
theorem IsMetricGeometry.dist_midpoint_left (hM : IsMetricGeometry L d) (a b : P) :
    d a (hM.midpoint a b) = d a b / 2 := by
  have hd := hM.isDistanceFunction; obtain ⟨hseg, heq⟩ := hM.midpoint_spec a b
  rcases mem_metricSegment_iff.mp hseg with h | h | hbtw
  · rw [h, hd.self] at heq ⊢; linarith
  · rw [h] at heq ⊢; rw [hd.self] at heq; linarith
  · linarith [(metricBetween_iff.mp hbtw).2.2.2.2]

/-- Distance from `hM.midpoint a b` to the right endpoint $b$ is $d(a, b) / 2$. -/
theorem IsMetricGeometry.dist_midpoint_right (hM : IsMetricGeometry L d) (a b : P) :
    d (hM.midpoint a b) b = d a b / 2 :=
  (hM.midpoint_spec a b).2.symm.trans (hM.dist_midpoint_left a b)

/-- When $a \neq b$, `hM.midpoint a b` lies strictly metrically between $a$ and $b$. -/
theorem IsMetricGeometry.metricBetween_midpoint (hM : IsMetricGeometry L d) {a b : P}
    (hab : a ≠ b) :
    MetricBetween L d a (hM.midpoint a b) b := by
  have hd := hM.isDistanceFunction; have hdpos := hd.pos_of_ne hab
  obtain ⟨hseg, heq⟩ := hM.midpoint_spec a b
  rcases mem_metricSegment_iff.mp hseg with h | h | hbtw
  · rw [h, hd.self] at heq; linarith
  · rw [h, hd.self] at heq; linarith
  · exact hbtw

/-- The metric midpoint of the degenerate segment $[a, a]$ is $a$. -/
@[simp] theorem IsMetricGeometry.midpoint_self (hM : IsMetricGeometry L d) (a : P) :
    hM.midpoint a a = a := (hM.midpoint_unique ⟨left_mem_metricSegment a a, rfl⟩).symm

/-- Symmetry of the metric midpoint: `hM.midpoint a b = hM.midpoint b a`. -/
theorem IsMetricGeometry.midpoint_comm (hM : IsMetricGeometry L d) (a b : P) :
    hM.midpoint a b = hM.midpoint b a := by
  have hd := hM.isDistanceFunction; obtain ⟨hseg, heq⟩ := hM.midpoint_spec a b
  exact hM.midpoint_unique ⟨metricSegment_comm hd b a ▸ hseg, by
    rw [hd.comm b _, hd.comm _ a, heq.symm]⟩

/-- **Opposite Rays Union**: if $b * a * c$, rays from $a$ through $b, c$ cover line $bc$. -/
theorem IsMetricGeometry.metricRay_union_of_metricBetween (hM : IsMetricGeometry L d) {a b c : P}
    (hbac : MetricBetween L d b a c) :
    metricRay L d a b ∪ metricRay L d a c = lineThrough L b c := by
  have hL := hM.isIncidenceGeometry; obtain ⟨hba, hac, hbc, hcol, _⟩ := metricBetween_iff.mp hbac
  have hl := lineThrough_mem hL hbc; have hb := mem_lineThrough_left L b c
  have hc := mem_lineThrough_right L b c
  have ha := (areCollinear_iff_mem_lineThrough hL hbc a).mp hcol.perm₂₃
  obtain ⟨f, hf⟩ := hM.hasRulerPostulate _ hl
  have hord := (metricBetween_iff_ruler hl hb ha hc hf).mp hbac; ext p; simp only [Set.mem_union]
  refine ⟨fun hp ↦ hp.elim (fun h ↦ metricRay_subset_of_mem hL hl ha hb hba.symm h)
      (fun h ↦ metricRay_subset_of_mem hL hl ha hc hac h), fun hpl ↦ ?_⟩
  rw [mem_metricRay_subtype_iff_ruler hl ha hb hba.symm hf ⟨p, hpl⟩,
    mem_metricRay_subtype_iff_ruler hl ha hc hac hf ⟨p, hpl⟩]
  rcases hord with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> rcases le_total (f ⟨p, hpl⟩) (f ⟨a, ha⟩) with hle | hle
  · exact Or.inl (Or.inr ⟨h1, hle⟩)
  · exact Or.inr (Or.inl ⟨h2, hle⟩)
  · exact Or.inr (Or.inr ⟨h2, hle⟩)
  · exact Or.inl (Or.inl ⟨h1, hle⟩)

/-- **Opposite Rays Intersection**: if $b * a * c$, opposite rays from $a$ meet in $\{a\}$. -/
theorem IsMetricGeometry.metricRay_inter_of_metricBetween (hM : IsMetricGeometry L d) {a b c : P}
    (hbac : MetricBetween L d b a c) : metricRay L d a b ∩ metricRay L d a c = {a} := by
  have hL := hM.isIncidenceGeometry; obtain ⟨hba, hac, hbc, hcol, _⟩ := metricBetween_iff.mp hbac
  have hl := lineThrough_mem hL hbc; have hb := mem_lineThrough_left L b c
  have hc := mem_lineThrough_right L b c
  have ha := (areCollinear_iff_mem_lineThrough hL hbc a).mp hcol.perm₂₃
  obtain ⟨f, hf⟩ := hM.hasRulerPostulate _ hl
  have hord := (metricBetween_iff_ruler hl hb ha hc hf).mp hbac
  ext p; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hpb, hpc⟩ ↦ ?_,
    fun hp ↦ by rw [hp]; exact ⟨left_mem_metricRay L d a b, left_mem_metricRay L d a c⟩⟩
  have hpl := metricRay_subset_of_mem hL hl ha hb hba.symm hpb
  have h1 := (mem_metricRay_subtype_iff_ruler hl ha hb hba.symm hf ⟨p, hpl⟩).mp hpb
  have h2 := (mem_metricRay_subtype_iff_ruler hl ha hc hac hf ⟨p, hpl⟩).mp hpc
  have hfp : f ⟨p, hpl⟩ = f ⟨a, ha⟩ := by
    rcases hord with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  exact congrArg Subtype.val (hf.injective hfp)

/-- Reflexivity of `BirkhoffGeometry.SameSide` for points outside $l$. -/
theorem SameSide.refl {l : Set P} {p : P} (hp : p ∉ l) : SameSide L d l p p :=
  sameSide_iff.mpr ⟨hp, hp, Or.inl rfl⟩

/-- Transitivity of `BirkhoffGeometry.SameSide` across any line $l \in L$ in a Pasch geometry. -/
theorem IsPaschGeometry.sameSide_trans (hP : IsPaschGeometry L d) {l : Set P} (hl : l ∈ L)
    {p q r : P} (hpq : SameSide L d l p q) (hqr : SameSide L d l q r) : SameSide L d l p r := by
  have hd := hP.isMetricGeometry.isDistanceFunction
  obtain ⟨h₁, h₂, hh⟩ := hP.satisfiesPlaneSeparation l hl; rw [hh.sameSide_iff hd] at hpq hqr ⊢
  rcases hpq with ⟨hp₁, hq₁⟩ | ⟨hp₂, hq₂⟩ <;> rcases hqr with ⟨hq₁', hr₁⟩ | ⟨hq₂', hr₂⟩
  · exact Or.inl ⟨hp₁, hr₁⟩
  · exact False.elim (Set.disjoint_left.mp (isHalfPlanePairFor_iff.mp hh).2.1 hq₁ hq₂')
  · exact False.elim (Set.disjoint_left.mp (isHalfPlanePairFor_iff.mp hh).2.1 hq₁' hq₂)
  · exact Or.inr ⟨hp₂, hr₂⟩

/-- Symmetry of `BirkhoffGeometry.OppositeSide` whenever $d$ is a distance function. -/
theorem OppositeSide.symm (hd : IsDistanceFunction d) {l : Set P} {p q : P}
    (h : OppositeSide L d l p q) : OppositeSide L d l q p := by
  rw [oppositeSide_iff] at h ⊢; rw [openMetricSegment_comm hd]; exact ⟨h.2.1, h.1, h.2.2⟩

/-- For $p, q \notin l$ ($l \in L$) in a Pasch geometry, `OppositeSide` holds iff `¬ SameSide`. -/
theorem IsPaschGeometry.oppositeSide_iff_not_sameSide (hP : IsPaschGeometry L d) {l : Set P}
    (hl : l ∈ L) {p q : P} (hp : p ∉ l) (hq : q ∉ l) :
    OppositeSide L d l p q ↔ ¬ SameSide L d l p q := by
  have hd := hP.isMetricGeometry.isDistanceFunction
  obtain ⟨h₁, h₂, hh⟩ := hP.satisfiesPlaneSeparation l hl; rw [oppositeSide_iff, hh.sameSide_iff hd]
  have hu := (isHalfPlanePairFor_iff.mp hh).1
  have hsep := (isHalfPlanePairFor_iff_openMetricSegment.mp hh).2.2.2.2
  refine ⟨fun ⟨_, _, w, hw_seg, hwl⟩ hss ↦ ?_, fun hnss ↦ ⟨hp, hq, ?_⟩⟩
  · exact Set.notMem_empty w
      ((sameSide_iff_openMetricSegment.mp ((hh.sameSide_iff hd).mpr hss)).2.2 ▸ ⟨hw_seg, hwl⟩)
  · rcases (hu.symm ▸ hp : p ∈ h₁ ∪ h₂) with hp₁ | hp₂ <;>
      rcases (hu.symm ▸ hq : q ∈ h₁ ∪ h₂) with hq₁ | hq₂
    · exact False.elim (hnss (Or.inl ⟨hp₁, hq₁⟩))
    · exact hsep p hp₁ q hq₂
    · rw [openMetricSegment_comm hd]; exact hsep q hq₁ p hp₂
    · exact False.elim (hnss (Or.inr ⟨hp₂, hq₂⟩))

/-- Composing an opposite-side step with a same-side step across $l \in L$ yields opposite sides. -/
theorem IsPaschGeometry.oppositeSide_of_oppositeSide_of_sameSide (hP : IsPaschGeometry L d)
    {l : Set P} (hl : l ∈ L) {p q r : P} (hpq : OppositeSide L d l p q) (hqr : SameSide L d l q r) :
    OppositeSide L d l p r := by
  have hd := hP.isMetricGeometry.isDistanceFunction; obtain ⟨hp, hq, _⟩ := oppositeSide_iff.mp hpq
  rw [hP.oppositeSide_iff_not_sameSide hl hp (sameSide_iff.mp hqr).2.1]
  exact fun hpr ↦ (hP.oppositeSide_iff_not_sameSide hl hp hq).mp hpq
    (hP.sameSide_trans hl hpr (hqr.symm hd))

/-- Two points on the opposite side of $l \in L$ from a common point lie on the same side of $l$. -/
theorem IsPaschGeometry.sameSide_of_oppositeSide_of_oppositeSide (hP : IsPaschGeometry L d)
    {l : Set P} (hl : l ∈ L) {p q r : P} (hpq : OppositeSide L d l p q)
    (hqr : OppositeSide L d l q r) : SameSide L d l p r := by
  have hd := hP.isMetricGeometry.isDistanceFunction
  obtain ⟨hp, hq, _⟩ := oppositeSide_iff.mp hpq; obtain ⟨_, hr, _⟩ := oppositeSide_iff.mp hqr
  obtain ⟨h, h', hh, hph⟩ := choose_halfPlane_of_notMem hP hl hp
  have hu := (isHalfPlanePairFor_iff.mp hh).1
  have hn₁ := (hP.oppositeSide_iff_not_sameSide hl hp hq).mp hpq
  have hn₂ := (hP.oppositeSide_iff_not_sameSide hl hq hr).mp hqr
  rw [hh.sameSide_iff hd] at hn₁ hn₂ ⊢
  have hqh' : q ∈ h' := (hu.symm ▸ hq : q ∈ h ∪ h').resolve_left fun hqh ↦ hn₁ (Or.inl ⟨hph, hqh⟩)
  exact Or.inl ⟨hph, (hu.symm ▸ hr : r ∈ h ∪ h').resolve_right fun hrh' ↦ hn₂ (Or.inr ⟨hqh', hrh'⟩)⟩

/-- If $p * a * q$ with $a \in l$ and $p \notin l$ ($l \in L$), $p$ and $q$ have opposite sides. -/
theorem IsPaschGeometry.oppositeSide_of_metricBetween (hP : IsPaschGeometry L d) {l : Set P}
    (hl : l ∈ L) {a p q : P} (ha : a ∈ l) (hp : p ∉ l) (hbtw : MetricBetween L d p a q) :
    OppositeSide L d l p q := by
  have hL := hP.isMetricGeometry.isIncidenceGeometry
  have hq : q ∉ l := fun hql ↦ hp <|
    ((eq_lineThrough_of_mem hL (metricBetween_iff.mp hbtw).2.1 hl ha hql).trans
      (lineThrough_eq_of_metricBetween_mid hL hbtw).1.symm) ▸ mem_lineThrough_left L p q
  exact oppositeSide_iff.mpr ⟨hp, hq, ⟨a, mem_openMetricSegment_iff.mpr hbtw, ha⟩⟩

/-- If $a \in l$, $c \notin l$, and $a * b * c$ ($l \in L$), then $b, c$ lie on the same side. -/
theorem IsPaschGeometry.sameSide_of_metricBetween_mem_line (hP : IsPaschGeometry L d) {l : Set P}
    (hl : l ∈ L) {a b c : P} (ha : a ∈ l) (hc : c ∉ l) (habc : MetricBetween L d a b c) :
    SameSide L d l b c := by
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  obtain ⟨hab, _, hac, hcol, _⟩ := metricBetween_iff.mp habc
  have hbm := (areCollinear_iff_mem_lineThrough hL hac b).mp hcol.perm₂₃
  have hm := lineThrough_mem hL hac
  have hb : b ∉ l := fun hbl ↦ hc <| ((eq_lineThrough_of_mem hL hab hl ha hbl).trans
    (eq_lineThrough_of_mem hL hab hm (mem_lineThrough_left L a c) hbm).symm) ▸
      mem_lineThrough_right L a c
  refine sameSide_iff_openMetricSegment.mpr
    ⟨hb, hc, Set.eq_empty_of_forall_notMem fun x ⟨hxbc, hxl⟩ ↦ ?_⟩
  have hxa : x ≠ a := fun h ↦ by subst h; exact habc.not_left hd (mem_openMetricSegment_iff.mp hxbc)
  have hxm := metricSegment_subset_of_mem hL hm hbm (mem_lineThrough_right L a c)
    (openMetricSegment_subset_metricSegment b c hxbc)
  exact hxa (subsingleton_inter_of_mem_ne hL hm hl
    (fun heq ↦ hc (heq ▸ mem_lineThrough_right L a c)) ⟨hxm, hxl⟩ ⟨mem_lineThrough_left L a c, ha⟩)

/-- Open ray points from $a \in l$ through $b \notin l$ lie on the same side of $l$ as $b$. -/
theorem IsPaschGeometry.sameSide_of_mem_metricRay (hP : IsPaschGeometry L d) {l : Set P}
    (hl : l ∈ L) {a b p : P} (ha : a ∈ l) (hb : b ∉ l) (hp : p ∈ metricRay L d a b \ {a}) :
    SameSide L d l b p := by
  have hd := hP.isMetricGeometry.isDistanceFunction
  rcases mem_metricRay_iff.mp hp.1 with rfl | rfl | hapb | habp
  · exact False.elim (hp.2 rfl)
  · exact SameSide.refl hb
  · exact (hP.sameSide_of_metricBetween_mem_line hl ha hb hapb).symm hd
  · have hL := hP.isMetricGeometry.isIncidenceGeometry
    obtain ⟨_, _, hap, hcol, _⟩ := metricBetween_iff.mp habp
    have hpl : p ∉ l := fun hpl' ↦ hb (eq_lineThrough_of_mem hL hap hl ha hpl' ▸
      (areCollinear_iff_mem_lineThrough hL hap b).mp hcol.perm₂₃)
    exact hP.sameSide_of_metricBetween_mem_line hl ha hpl habp

/-- Symmetry of the angle interior in the two side points. -/
theorem angleInterior_comm (L : Set (Set P)) (d : P → P → ℝ) (a b c : P) :
    angleInterior L d a b c = angleInterior L d a c b := by
  ext p; simp only [mem_angleInterior_iff, and_comm]

/-- Interior points of non-collinear $\angle bac$ satisfy $a \neq p$ and side non-collinearity. -/
theorem IsIncidenceGeometry.ne_and_not_areCollinear_of_mem_angleInterior
    (hL : IsIncidenceGeometry L) {a b c p : P} (hnc : ¬ AreCollinear L a b c)
    (hp : p ∈ angleInterior L d a b c) :
    a ≠ p ∧ ¬ AreCollinear L a b p ∧ ¬ AreCollinear L a p c := by
  obtain ⟨hpab, hpac⟩ := mem_angleInterior_iff.mp hp
  have hp_ab := (sameSide_iff.mp hpab).1; have hp_ac := (sameSide_iff.mp hpac).1
  exact ⟨fun hap ↦ hp_ab (hap ▸ mem_lineThrough_left L a b), fun hc ↦ hp_ab
      ((areCollinear_iff_mem_lineThrough hL (ne₁₂_of_not_areCollinear hL hnc) p).mp hc),
    fun hc ↦ hp_ac ((areCollinear_iff_mem_lineThrough hL
      (ne₁₃_of_not_areCollinear hL hnc) p).mp hc.perm₂₃)⟩

/-- Every $p$ with $b * p * c$ for non-collinear $(a, b, c)$ lies in $\mathrm{Int}(\angle bac)$. -/
theorem IsPaschGeometry.mem_angleInterior_of_metricBetween (hP : IsPaschGeometry L d) {a b c p : P}
    (hnc : ¬ AreCollinear L a b c) (hbpc : MetricBetween L d b p c) :
    p ∈ angleInterior L d a b c := by
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have hab := ne₁₂_of_not_areCollinear hL hnc; have hac := ne₁₃_of_not_areCollinear hL hnc
  exact mem_angleInterior_iff.mpr
    ⟨hP.sameSide_of_metricBetween_mem_line (lineThrough_mem hL hab) (mem_lineThrough_right L a b)
       (fun hc ↦ hnc ((areCollinear_iff_mem_lineThrough hL hab c).mpr hc)) hbpc,
     hP.sameSide_of_metricBetween_mem_line (lineThrough_mem hL hac) (mem_lineThrough_right L a c)
       (fun hb ↦ hnc ((areCollinear_iff_mem_lineThrough hL hac b).mpr hb).perm₂₃) (hbpc.symm hd)⟩

/-- Open rays from the vertex $a$ preserve membership in `BirkhoffGeometry.angleInterior`. -/
theorem IsPaschGeometry.mem_angleInterior_of_mem_metricRay (hP : IsPaschGeometry L d)
    {a b c p q : P} (hnc : ¬ AreCollinear L a b c) (hp : p ∈ angleInterior L d a b c)
    (hq : q ∈ metricRay L d a p \ {a}) : q ∈ angleInterior L d a b c := by
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  obtain ⟨hpab, hpac⟩ := mem_angleInterior_iff.mp hp
  have hlab := lineThrough_mem hL (ne₁₂_of_not_areCollinear hL hnc)
  have hlac := lineThrough_mem hL (ne₁₃_of_not_areCollinear hL hnc)
  have hqab := hP.sameSide_of_mem_metricRay hlab (mem_lineThrough_left L a b)
    (sameSide_iff.mp hpab).1 hq
  have hqac := hP.sameSide_of_mem_metricRay hlac (mem_lineThrough_left L a c)
    (sameSide_iff.mp hpac).1 hq
  exact mem_angleInterior_iff.mpr
    ⟨hP.sameSide_trans hlab (hqab.symm hd) hpab, hP.sameSide_trans hlac (hqac.symm hd) hpac⟩

/-- If $a \in l$, $p \notin l$, and $p * a * p'$, no point $x \neq a$ on the same side of $l$ as
$p$ lies on the opposite ray $\overrightarrow{ap'}$. -/
lemma not_mem_opp_ray_of_sameSide (hP : IsPaschGeometry L d) {l : Set P} (hl : l ∈ L)
    {a p p' x : P} (ha : a ∈ l) (hp : p ∉ l) (hp_ext : MetricBetween L d p a p')
    (hss : SameSide L d l x p) (hxa : x ≠ a) (hxp' : x ∈ metricRay L d a p') : False := by
  have hd := hP.isMetricGeometry.isDistanceFunction
  have hp'_opp := (hP.oppositeSide_of_metricBetween hl ha hp hp_ext).symm hd
  have hx_ss := hP.sameSide_of_mem_metricRay hl ha (oppositeSide_iff.mp hp'_opp).1 ⟨hxp', hxa⟩
  have hx_opp := (hP.oppositeSide_of_oppositeSide_of_sameSide hl (hp'_opp.symm hd) hx_ss).symm hd
  exact (hP.oppositeSide_iff_not_sameSide hl (oppositeSide_iff.mp hx_opp).1 hp).mp hx_opp hss

/-- **Crossbar Theorem**: for $p$ in `angleInterior`, open ray $ap$ meets $(b, c)$ uniquely. -/
theorem IsPaschGeometry.existsUnique_inter_openMetricSegment_of_mem_angleInterior
    (hP : IsPaschGeometry L d) {a b c p : P} (hnc : ¬ AreCollinear L a b c)
    (hp : p ∈ angleInterior L d a b c) :
    ∃! w : P, w ∈ openMetricSegment L d b c ∧ w ∈ metricRay L d a p \ {a} := by
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have hPasch := hM.satisfiesPlaneSeparation_iff_satisfiesPaschAxiom.mp hP.satisfiesPlaneSeparation
  have hab := ne₁₂_of_not_areCollinear hL hnc; have hbc := ne₂₃_of_not_areCollinear hL hnc
  have hac := ne₁₃_of_not_areCollinear hL hnc
  obtain ⟨hap, hnc_abp, hnc_apc⟩ := hL.ne_and_not_areCollinear_of_mem_angleInterior hnc hp
  obtain ⟨hpab, hpac⟩ := mem_angleInterior_iff.mp hp
  have hlap := lineThrough_mem hL hap; have hlab := lineThrough_mem hL hab
  have hlac := lineThrough_mem hL hac
  have hb_not_ap : b ∉ lineThrough L a p := fun hb ↦
    hnc_abp ((areCollinear_iff_mem_lineThrough hL hap b).mpr hb).perm₂₃
  have hc_not_ap : c ∉ lineThrough L a p := fun hc ↦
    hnc_apc ((areCollinear_iff_mem_lineThrough hL hap c).mpr hc)
  have hb_not_ac := (sameSide_iff.mp hpac).2.1; have hc_not_ab := (sameSide_iff.mp hpab).2.1
  obtain ⟨b', hb_ext⟩ := hM.exists_metricBetween_ext hab.symm
  have hb'ab := hb_ext.symm hd; have hline_b'b := (lineThrough_eq_of_metricBetween_mid hL hb'ab).1
  have hb'_ab : b' ∈ lineThrough L a b := hline_b'b ▸ mem_lineThrough_left L b' b
  have hb'a := (metricBetween_iff.mp hb'ab).1; have hb'b := (metricBetween_iff.mp hb'ab).2.2.1
  have hb'_not_ap : b' ∉ lineThrough L a p := fun hb' ↦ hb_not_ap <|
    ((eq_lineThrough_of_mem hL hb'a.symm hlap (mem_lineThrough_left L a p) hb').trans
      (eq_lineThrough_of_mem hL hb'a.symm hlab (mem_lineThrough_left L a b) hb'_ab).symm) ▸
      mem_lineThrough_right L a b
  have hnc_b'bc : ¬ AreCollinear L b' b c := fun hcol ↦
    hc_not_ab (hline_b'b ▸ (areCollinear_iff_mem_lineThrough hL hb'b c).mp hcol)
  obtain ⟨p', hp_ext⟩ := hM.exists_metricBetween_ext hap.symm; have hp'ap := hp_ext.symm hd
  have hray_union : metricRay L d a p' ∪ metricRay L d a p = lineThrough L a p :=
    (hM.metricRay_union_of_metricBetween hp'ap).trans
      (lineThrough_eq_of_metricBetween_mid hL hp'ap).1
  have h_not_b'c : ¬ (openMetricSegment L d b' c ∩ lineThrough L a p).Nonempty := by
    rintro ⟨q, hqb'c, hqap⟩; have hqbtw := mem_openMetricSegment_iff.mp hqb'c
    have hb'_opp_b := (hP.oppositeSide_of_metricBetween hlac (mem_lineThrough_left L a c)
      hb_not_ac hb_ext).symm hd
    have hq_ss_b' := (hP.sameSide_of_metricBetween_mem_line hlac (mem_lineThrough_right L a c)
      (oppositeSide_iff.mp hb'_opp_b).1 (hqbtw.symm hd)).symm hd
    have hq_opp_b := (hP.oppositeSide_of_oppositeSide_of_sameSide hlac
      (hb'_opp_b.symm hd) hq_ss_b').symm hd
    have hq_opp_p := hP.oppositeSide_of_oppositeSide_of_sameSide hlac hq_opp_b (hpac.symm hd)
    have hqa : q ≠ a := fun h ↦ (oppositeSide_iff.mp hq_opp_p).1 (h ▸ mem_lineThrough_left L a c)
    have hqu : q ∈ metricRay L d a p' ∪ metricRay L d a p := hray_union.symm ▸ hqap
    have hq_p' : q ∈ metricRay L d a p' := hqu.resolve_right fun hqp ↦
      (hP.oppositeSide_iff_not_sameSide hlac (oppositeSide_iff.mp hq_opp_p).1
        (sameSide_iff.mp hpac).1).mp hq_opp_p
        ((hP.sameSide_of_mem_metricRay hlac (mem_lineThrough_left L a c)
          (sameSide_iff.mp hpac).1 ⟨hqp, hqa⟩).symm hd)
    have hq_ss_c := hP.sameSide_of_metricBetween_mem_line hlab hb'_ab hc_not_ab hqbtw
    exact not_mem_opp_ray_of_sameSide hP hlab (mem_lineThrough_left L a b)
      (sameSide_iff.mp hpab).1 hp_ext (hP.sameSide_trans hlab hq_ss_c (hpab.symm hd)) hqa hq_p'
  obtain ⟨w, hwbc, hwap⟩ :=
    (hPasch b' b c hnc_b'bc (lineThrough L a p) hlap hb'_not_ap hb_not_ap hc_not_ap
      ⟨a, mem_openMetricSegment_iff.mpr hb'ab, mem_lineThrough_left L a p⟩).resolve_left h_not_b'c
  have hw_int := hP.mem_angleInterior_of_metricBetween hnc (mem_openMetricSegment_iff.mp hwbc)
  obtain ⟨haw, _, _⟩ := hL.ne_and_not_areCollinear_of_mem_angleInterior hnc hw_int
  have hwu : w ∈ metricRay L d a p' ∪ metricRay L d a p := hray_union.symm ▸ hwap
  have hw_ray : w ∈ metricRay L d a p \ {a} := ⟨hwu.resolve_left fun hwp' ↦
    not_mem_opp_ray_of_sameSide hP hlab (mem_lineThrough_left L a b) (sameSide_iff.mp hpab).1 hp_ext
      (hP.sameSide_trans hlab (mem_angleInterior_iff.mp hw_int).1 (hpab.symm hd)) haw.symm hwp',
    haw.symm⟩
  refine ⟨w, ⟨hwbc, hw_ray⟩, fun w' ⟨hw'bc, hw'ray⟩ ↦ ?_⟩; have hlbc := lineThrough_mem hL hbc
  have hw_lbc := metricSegment_subset_of_mem hL hlbc (mem_lineThrough_left L b c)
    (mem_lineThrough_right L b c) (openMetricSegment_subset_metricSegment b c hwbc)
  have hw'_lbc := metricSegment_subset_of_mem hL hlbc (mem_lineThrough_left L b c)
    (mem_lineThrough_right L b c) (openMetricSegment_subset_metricSegment b c hw'bc)
  have hw'_lap := metricRay_subset_of_mem hL hlap (mem_lineThrough_left L a p)
    (mem_lineThrough_right L a p) hap hw'ray.1
  exact subsingleton_inter_of_mem_ne hL hlbc hlap
    (fun heq ↦ hb_not_ap (heq ▸ mem_lineThrough_left L b c)) ⟨hw'_lbc, hw'_lap⟩ ⟨hw_lbc, hwap⟩

/-- Symmetry of angle measure in the two side points in any protractor geometry. -/
theorem IsProtractorGeometry.ang_comm (hG : IsProtractorGeometry L d ang) (b a c : P) :
    ang b a c = ang c a b :=
  (hasProtractorRayLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.1).1 a b c

/-- Every non-collinear $(a, b, c)$ in a protractor geometry has $\mathrm{ang}(b, a, c) > 0$. -/
theorem IsProtractorGeometry.ang_pos_of_not_areCollinear (hG : IsProtractorGeometry L d ang)
    {a b c : P} (hnc : ¬ AreCollinear L a b c) : 0 < ang b a c :=
  ((hasProtractorRayLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.1).2.2.1 a b c hnc).1

/-- Every non-collinear $(a, b, c)$ in a protractor geometry has $\mathrm{ang}(b, a, c) < \pi$. -/
theorem IsProtractorGeometry.ang_lt_pi_of_not_areCollinear (hG : IsProtractorGeometry L d ang)
    {a b c : P} (hnc : ¬ AreCollinear L a b c) : ang b a c < Real.pi :=
  ((hasProtractorRayLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.1).2.2.1 a b c hnc).2

/-- Invariance of angle measure along open rays from the vertex $a$ in a protractor geometry. -/
theorem IsProtractorGeometry.ang_eq_of_mem_metricRay (hG : IsProtractorGeometry L d ang)
    {a b b' c c' : P} (hab : a ≠ b) (hac : a ≠ c) (hb' : b' ∈ metricRay L d a b \ {a})
    (hc' : c' ∈ metricRay L d a c \ {a}) : ang b a c = ang b' a c' :=
  (hasProtractorRayLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.1).2.1 a b b' c c' hab hac hb' hc'

/-- **Supplementary Linear Pair**: if $b * a * b'$ and $(a, b, c)$ non-collinear, sum is $\pi$. -/
theorem IsProtractorGeometry.ang_add_ang_eq_pi_of_metricBetween (hG : IsProtractorGeometry L d ang)
    {a b b' c : P} (hbab' : MetricBetween L d b a b') (hnc : ¬ AreCollinear L a b c) :
    ang b a c + ang c a b' = Real.pi := by
  have hL := hG.isPaschGeometry.isMetricGeometry.isIncidenceGeometry
  have hab := ne₁₂_of_not_areCollinear hL hnc
  have hc_not_bb' : c ∉ lineThrough L b b' := fun hc ↦ by
    have heq := (lineThrough_eq_of_metricBetween_mid hL (hbab'.symm
      hG.isPaschGeometry.isMetricGeometry.isDistanceFunction)).1
    exact hnc ((areCollinear_iff_mem_lineThrough hL hab c).mpr
      (heq ▸ lineThrough_comm L b b' ▸ hc))
  exact (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).2 a b b' c
    hbab' hc_not_bb'

/-- **Vertical Angles Theorem**: opposite rays $b * a * b'$ and $c * a * c'$ have equal angles. -/
theorem IsProtractorGeometry.ang_eq_of_metricBetween_vertical (hG : IsProtractorGeometry L d ang)
    {a b b' c c' : P} (hnc : ¬ AreCollinear L a b c) (hbab' : MetricBetween L d b a b')
    (hcac' : MetricBetween L d c a c') : ang b a c = ang b' a c' := by
  have hL := hG.isPaschGeometry.isMetricGeometry.isIncidenceGeometry
  have hnc' : ¬ AreCollinear L a c b' := fun hcol ↦ by
    have hac := ne₁₃_of_not_areCollinear hL hnc
    have hb'_ac := (areCollinear_iff_mem_lineThrough hL hac b').mp hcol
    have heq := (lineThrough_eq_of_metricBetween_mid hL hbab').1.trans
      (eq_lineThrough_of_mem hL (metricBetween_iff.mp hbab').2.1 (lineThrough_mem hL hac)
        (mem_lineThrough_left L a c) hb'_ac).symm
    exact hnc ((areCollinear_iff_mem_lineThrough hL hac b).mpr
      (heq ▸ mem_lineThrough_left L b b')).perm₂₃
  linarith [hG.ang_add_ang_eq_pi_of_metricBetween hbab' hnc,
    hG.ang_add_ang_eq_pi_of_metricBetween hcac' hnc']

/-- **Same-Side Angle Ordering**: on the $c$-side of $ab$ off $ac$, interior iff smaller angle. -/
theorem IsProtractorGeometry.mem_angleInterior_iff_ang_lt (hG : IsProtractorGeometry L d ang)
    {a b c p : P} (hnc : ¬ AreCollinear L a b c) (hss : SameSide L d (lineThrough L a b) p c)
    (hp_not_ac : p ∉ lineThrough L a c) : p ∈ angleInterior L d a b c ↔ ang b a p < ang b a c := by
  have hP := hG.isPaschGeometry; have hM := hP.isMetricGeometry
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  have hadd := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
  refine ⟨fun hp ↦ ?_, fun hlt ↦ ?_⟩
  · linarith [hadd a b c p hnc hp,
      hG.ang_pos_of_not_areCollinear (hL.ne_and_not_areCollinear_of_mem_angleInterior hnc hp).2.2]
  · rw [mem_angleInterior_iff]; refine ⟨hss, ?_⟩
    have hab := ne₁₂_of_not_areCollinear hL hnc; have hac := ne₁₃_of_not_areCollinear hL hnc
    have hlac := lineThrough_mem hL hac
    have hb_not_ac : b ∉ lineThrough L a c := fun hb ↦
      hnc ((areCollinear_iff_mem_lineThrough hL hac b).mpr hb).perm₂₃
    by_contra hnot_ss
    have hopp_bp := (hP.oppositeSide_iff_not_sameSide hlac hp_not_ac hb_not_ac).mpr hnot_ss
    obtain ⟨b', hb_ext⟩ := hM.exists_metricBetween_ext hab.symm
    have hopp_bb' :=
      hP.oppositeSide_of_metricBetween hlac (mem_lineThrough_left L a c) hb_not_ac hb_ext
    have hss_pb' := hP.sameSide_of_oppositeSide_of_oppositeSide hlac hopp_bp hopp_bb'
    have hline := (lineThrough_eq_of_metricBetween_mid hL (hb_ext.symm hd)).2
    have hp_int := mem_angleInterior_iff.mpr ⟨hline.symm ▸ hss, hss_pb'⟩
    have hnc_abp : ¬ AreCollinear L a b p := fun hcol ↦
      (sameSide_iff.mp hss).1 ((areCollinear_iff_mem_lineThrough hL hab p).mp hcol)
    have hnc_ab'c : ¬ AreCollinear L a b' c := fun hcol ↦
      (sameSide_iff.mp hss).2.1 (hline ▸ (areCollinear_iff_mem_lineThrough hL
        (metricBetween_iff.mp hb_ext).2.1 c).mp hcol)
    have hsupp_c := hG.ang_add_ang_eq_pi_of_metricBetween hb_ext hnc
    have hsupp_p := hG.ang_add_ang_eq_pi_of_metricBetween hb_ext hnc_abp
    rw [hG.ang_comm c a b'] at hsupp_c; rw [hG.ang_comm p a b'] at hsupp_p
    linarith [hadd a b' c p hnc_ab'c hp_int, hG.ang_pos_of_not_areCollinear
      (hL.ne_and_not_areCollinear_of_mem_angleInterior hnc_ab'c hp_int).2.2]

/-- Left half-angle formula $\mathrm{ang}(b, a, p) = \mathrm{ang}(b, a, c) / 2$ for a bisector. -/
theorem IsProtractorGeometry.ang_left_of_isAngleBisectorPoint (hG : IsProtractorGeometry L d ang)
    {a b c p : P} (hnc : ¬ AreCollinear L a b c) (hp : IsAngleBisectorPoint L d ang a b c p) :
    ang b a p = ang b a c / 2 := by
  obtain ⟨hp_int, heq⟩ := isAngleBisectorPoint_iff.mp hp
  linarith [(hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    a b c p hnc hp_int]

/-- Right half-angle formula $\mathrm{ang}(p, a, c) = \mathrm{ang}(b, a, c) / 2$ for a bisector. -/
theorem IsProtractorGeometry.ang_right_of_isAngleBisectorPoint (hG : IsProtractorGeometry L d ang)
    {a b c p : P} (hnc : ¬ AreCollinear L a b c) (hp : IsAngleBisectorPoint L d ang a b c p) :
    ang p a c = ang b a c / 2 :=
  (isAngleBisectorPoint_iff.mp hp).2.symm.trans (hG.ang_left_of_isAngleBisectorPoint hnc hp)

/-- **Angle Bisector Theorem**: non-collinear $\angle bac$ has a unique bisector $m \in (b, c)$. -/
theorem IsProtractorGeometry.existsUnique_mem_openMetricSegment_isAngleBisectorPoint
    (hG : IsProtractorGeometry L d ang) {a b c : P} (hnc : ¬ AreCollinear L a b c) :
    ∃! m : P, m ∈ openMetricSegment L d b c ∧ IsAngleBisectorPoint L d ang a b c m := by
  have hP := hG.isPaschGeometry; have hM := hP.isMetricGeometry
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  have hray_laws := hasProtractorRayLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.1
  have hadd := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
  have hab := ne₁₂_of_not_areCollinear hL hnc; have hac := ne₁₃_of_not_areCollinear hL hnc
  have hlab := lineThrough_mem hL hab
  have hc_not_ab : c ∉ lineThrough L a b := fun hc ↦
    hnc ((areCollinear_iff_mem_lineThrough hL hab c).mpr hc)
  obtain ⟨h, h', hh_pair, hch⟩ := choose_halfPlane_of_notMem hP hlab hc_not_ab
  obtain ⟨hpos, hlt_pi⟩ := hray_laws.2.2.1 a b c hnc
  obtain ⟨hex, huniq_ray⟩ := hray_laws.2.2.2 a b hab h h' hh_pair
  obtain ⟨p, hph, hp_ang⟩ := hex (ang b a c / 2) ⟨by linarith, by linarith⟩
  have hp_ss_c := (hh_pair.sameSide_iff hd).mpr (Or.inl ⟨hph, hch⟩)
  have hap : a ≠ p := fun heq ↦ hh_pair.notMem_line_left hph (heq ▸ mem_lineThrough_left L a b)
  have hp_not_ac : p ∉ lineThrough L a c := fun hpac ↦ by
    obtain ⟨c', hc_ext⟩ := hM.exists_metricBetween_ext hac.symm; have hc'ac := hc_ext.symm hd
    have hpu : p ∈ metricRay L d a c' ∪ metricRay L d a c := by
      rw [hM.metricRay_union_of_metricBetween hc'ac,
        (lineThrough_eq_of_metricBetween_mid hL hc'ac).1]; exact hpac
    rcases hpu with hpc' | hpc
    · exact not_mem_opp_ray_of_sameSide hP hlab (mem_lineThrough_left L a b) hc_not_ab hc_ext
        hp_ss_c hap.symm hpc'
    · linarith [hG.ang_eq_of_mem_metricRay hab hac (right_mem_metricRay_sdiff hab) ⟨hpc, hap.symm⟩]
  have hp_int := (hG.mem_angleInterior_iff_ang_lt hnc hp_ss_c hp_not_ac).mpr (by linarith)
  obtain ⟨m, ⟨hmbc, hm_ray⟩, huniq_cross⟩ :=
    hP.existsUnique_inter_openMetricSegment_of_mem_angleInterior hnc hp_int
  have hm_int := hP.mem_angleInterior_of_metricBetween hnc (mem_openMetricSegment_iff.mp hmbc)
  have hm_ang :=
    (hG.ang_eq_of_mem_metricRay hab hap (right_mem_metricRay_sdiff hab) hm_ray).symm.trans hp_ang
  refine ⟨m, ⟨hmbc, isAngleBisectorPoint_iff.mpr ⟨hm_int, by linarith [hadd a b c m hnc hm_int]⟩⟩,
    fun m' ⟨hm'bc, hm'bis⟩ ↦ ?_⟩
  have hm'_ang := hG.ang_left_of_isAngleBisectorPoint hnc hm'bis
  have hm'_int := (isAngleBisectorPoint_iff.mp hm'bis).1
  have hm'_h := mem_halfPlane_of_sameSide hh_pair hd hch
    ((mem_angleInterior_iff.mp hm'_int).1.symm hd)
  have hray_eq := huniq_ray m' hm'_h p hph (hm'_ang.trans hp_ang.symm)
  obtain ⟨ham', _, _⟩ := hL.ne_and_not_areCollinear_of_mem_angleInterior hnc hm'_int
  exact huniq_cross m' ⟨hm'bc, hray_eq ▸ right_mem_metricRay_sdiff ham'⟩

/-- Reflexivity of triangle congruence for any non-collinear triple $(a, b, c)$. -/
theorem AreCongruentTriangles.refl {a b c : P} (hnc : ¬ AreCollinear L a b c) :
    AreCongruentTriangles L d ang a b c a b c :=
  areCongruentTriangles_iff.mpr ⟨hnc, hnc, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Symmetry of `BirkhoffGeometry.AreCongruentTriangles`. -/
theorem AreCongruentTriangles.symm {a b c a' b' c' : P}
    (h : AreCongruentTriangles L d ang a b c a' b' c') :
    AreCongruentTriangles L d ang a' b' c' a b c := by
  obtain ⟨hnc, hnc', h1, h2, h3, h4, h5, h6⟩ := areCongruentTriangles_iff.mp h
  exact areCongruentTriangles_iff.mpr
    ⟨hnc', hnc, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm⟩

/-- Transitivity of `BirkhoffGeometry.AreCongruentTriangles`. -/
theorem AreCongruentTriangles.trans {a b c a' b' c' a'' b'' c'' : P}
    (h₁ : AreCongruentTriangles L d ang a b c a' b' c')
    (h₂ : AreCongruentTriangles L d ang a' b' c' a'' b'' c'') :
    AreCongruentTriangles L d ang a b c a'' b'' c'' := by
  obtain ⟨hnc, _, d1, d2, d3, g1, g2, g3⟩ := areCongruentTriangles_iff.mp h₁
  obtain ⟨_, hnc'', d1', d2', d3', g1', g2', g3'⟩ := areCongruentTriangles_iff.mp h₂
  exact areCongruentTriangles_iff.mpr
    ⟨hnc, hnc'', d1.trans d1', d2.trans d2', d3.trans d3', g1.trans g1', g2.trans g2', g3.trans g3'⟩

/-- Swapping the first two vertices of congruent triangles preserves congruence. -/
theorem AreCongruentTriangles.perm₁₂ (hd : IsDistanceFunction d)
    (hsym : ∀ x y z : P, ang x y z = ang z y x) {a b c a' b' c' : P}
    (h : AreCongruentTriangles L d ang a b c a' b' c') :
    AreCongruentTriangles L d ang b a c b' a' c' := by
  obtain ⟨hnc, hnc', d1, d2, d3, g1, g2, g3⟩ := areCongruentTriangles_iff.mp h
  exact areCongruentTriangles_iff.mpr
    ⟨fun hc ↦ hnc hc.perm₁₂, fun hc ↦ hnc' hc.perm₁₂, by rw [hd.comm b a, hd.comm b' a', d1],
      d3, d2, g2, g1, by rw [hsym b c a, hsym b' c' a', g3]⟩

/-- Swapping the last two vertices of congruent triangles preserves congruence. -/
theorem AreCongruentTriangles.perm₂₃ (hd : IsDistanceFunction d)
    (hsym : ∀ x y z : P, ang x y z = ang z y x) {a b c a' b' c' : P}
    (h : AreCongruentTriangles L d ang a b c a' b' c') :
    AreCongruentTriangles L d ang a c b a' c' b' := by
  obtain ⟨hnc, hnc', d1, d2, d3, g1, g2, g3⟩ := areCongruentTriangles_iff.mp h
  exact areCongruentTriangles_iff.mpr
    ⟨fun hc ↦ hnc hc.perm₂₃, fun hc ↦ hnc' hc.perm₂₃, d3, by rw [hd.comm c b, hd.comm c' b', d2],
      d1, by rw [hsym c a b, hsym c' a' b', g1], g3, g2⟩

/-- Cyclic rotation of vertices of congruent triangles preserves congruence. -/
theorem AreCongruentTriangles.rot (hd : IsDistanceFunction d)
    (hsym : ∀ x y z : P, ang x y z = ang z y x) {a b c a' b' c' : P}
    (h : AreCongruentTriangles L d ang a b c a' b' c') :
    AreCongruentTriangles L d ang b c a b' c' a' := (h.perm₁₂ hd hsym).perm₂₃ hd hsym

/-- Swapping the first and third vertices of congruent triangles preserves congruence. -/
theorem AreCongruentTriangles.perm₁₃ (hd : IsDistanceFunction d)
    (hsym : ∀ x y z : P, ang x y z = ang z y x) {a b c a' b' c' : P}
    (h : AreCongruentTriangles L d ang a b c a' b' c') :
    AreCongruentTriangles L d ang c b a c' b' a' := (h.rot hd hsym).perm₁₂ hd hsym

/-- **Side-Angle-Side (SAS) Congruence**: packaged in `BirkhoffGeometry.AreCongruentTriangles`. -/
theorem IsNeutralGeometry.areCongruentTriangles_of_sas (hN : IsNeutralGeometry L d ang)
    {a b c a' b' c' : P} (hnc : ¬ AreCollinear L a b c) (hnc' : ¬ AreCollinear L a' b' c')
    (hdab : d a b = d a' b') (hang : ang b a c = ang b' a' c') (hdac : d a c = d a' c') :
    AreCongruentTriangles L d ang a b c a' b' c' := by
  obtain ⟨hdbc, hang_b, hang_c⟩ :=
    (satisfiesSAS_iff.mp (isNeutralGeometry_iff.mp hN).2) a b c a' b' c' hnc hnc' hdab hang hdac
  exact areCongruentTriangles_iff.mpr ⟨hnc, hnc', hdab, hdbc, hdac, hang, hang_b, hang_c⟩

/-- **Angle-Side-Angle (ASA) Congruence** for non-collinear triangles in a neutral geometry. -/
theorem IsNeutralGeometry.areCongruentTriangles_of_asa (hN : IsNeutralGeometry L d ang)
    {a b c a' b' c' : P} (hnc : ¬ AreCollinear L a b c) (hnc' : ¬ AreCollinear L a' b' c')
    (hang_a : ang c a b = ang c' a' b') (hdab : d a b = d a' b')
    (hang_b : ang a b c = ang a' b' c') : AreCongruentTriangles L d ang a b c a' b' c' := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have hab := ne₁₂_of_not_areCollinear hL hnc; have hbc := ne₂₃_of_not_areCollinear hL hnc
  have hac := ne₁₃_of_not_areCollinear hL hnc; have hb'c' := ne₂₃_of_not_areCollinear hL hnc'
  obtain ⟨q, ⟨hq_ray, hd_bq⟩, _⟩ := hM.existsUnique_mem_metricRay_dist_eq hbc (hd.nonneg b' c')
  have hbq : b ≠ q := fun heq ↦ hb'c' (hd.eq_zero_iff.mp (by rw [← hd_bq, ← heq, hd.self]))
  have hq_sdiff : q ∈ metricRay L d b c \ {b} := ⟨hq_ray, fun h ↦ hbq h.symm⟩
  have hq_bc := metricRay_subset_of_mem hL (lineThrough_mem hL hbc)
    (mem_lineThrough_left L b c) (mem_lineThrough_right L b c) hbc hq_ray
  have hnc_baq : ¬ AreCollinear L b a q := fun hcol ↦ by
    have hq_ba := (areCollinear_iff_mem_lineThrough hL hab.symm q).mp hcol
    have heq := (eq_lineThrough_of_mem hL hbq (lineThrough_mem hL hbc)
      (mem_lineThrough_left L b c) hq_bc).trans
      (eq_lineThrough_of_mem hL hbq (lineThrough_mem hL hab.symm)
        (mem_lineThrough_left L b a) hq_ba).symm
    exact hnc ((areCollinear_iff_mem_lineThrough hL hab c).mpr
      (lineThrough_comm L b a ▸ heq ▸ mem_lineThrough_right L b c))
  have hang_abq := (hG.ang_eq_of_mem_metricRay hab.symm hbc (right_mem_metricRay_sdiff hab.symm)
    hq_sdiff).symm.trans hang_b
  have hcong_baq := hN.areCongruentTriangles_of_sas hnc_baq (fun hc ↦ hnc' hc.perm₁₂)
    (by rw [hd.comm b a, hd.comm b' a', hdab]) hang_abq hd_bq
  have hang_baq_eq_bac : ang b a q = ang b a c := by
    rw [(areCongruentTriangles_iff.mp hcong_baq).2.2.2.2.2.2.1, hG.ang_comm b' a' c',
      ← hang_a, hG.ang_comm c a b]
  have hlab := lineThrough_mem hL hab
  have hc_not_ab : c ∉ lineThrough L a b := fun hc ↦
    hnc ((areCollinear_iff_mem_lineThrough hL hab c).mpr hc)
  have hss_cq := hP.sameSide_of_mem_metricRay hlab (mem_lineThrough_right L a b) hc_not_ab hq_sdiff
  have hlab := lineThrough_mem hL hab
  obtain ⟨h, h', hh_pair, hch⟩ := choose_halfPlane_of_notMem hP hlab hc_not_ab
  have hqh := mem_halfPlane_of_sameSide hh_pair hd hch hss_cq
  have hray_aq := ((hasProtractorRayLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.1).2.2.2
    a b hab h h' hh_pair).2 q hqh c hch hang_baq_eq_bac
  have hq_ac := metricRay_subset_of_mem hL (lineThrough_mem hL hac) (mem_lineThrough_left L a c)
    (mem_lineThrough_right L a c) hac (hray_aq ▸ right_mem_metricRay L d a q)
  have hqc : q = c := subsingleton_inter_of_mem_ne hL (lineThrough_mem hL hac)
    (lineThrough_mem hL hbc) (fun heq ↦ hnc ((areCollinear_iff_mem_lineThrough hL hbc a).mpr
      (heq ▸ mem_lineThrough_left L a c)).rot.rot)
    ⟨hq_ac, hq_bc⟩ ⟨mem_lineThrough_right L a c, mem_lineThrough_right L b c⟩
  subst hqc; exact hcong_baq.perm₁₂ hd hG.ang_comm

/-- **Pons Asinorum and Converse**: $d(a, b) = d(a, c)$ iff base angles at $b, c$ are equal. -/
theorem IsNeutralGeometry.dist_eq_iff_ang_eq (hN : IsNeutralGeometry L d ang) {a b c : P}
    (hnc : ¬ AreCollinear L a b c) : d a b = d a c ↔ ang a b c = ang a c b := by
  have hG := (isNeutralGeometry_iff.mp hN).1
  have hd := hG.isPaschGeometry.isMetricGeometry.isDistanceFunction
  refine ⟨fun hd_eq ↦ (areCongruentTriangles_iff.mp (hN.areCongruentTriangles_of_sas hnc
    (fun hc ↦ hnc hc.perm₂₃) hd_eq (hG.ang_comm b a c) hd_eq.symm)).2.2.2.2.2.2.1, fun hang_eq ↦ ?_⟩
  have hcong := hN.areCongruentTriangles_of_asa (fun hc ↦ hnc hc.rot.rot) (fun hc ↦ hnc hc.perm₁₃)
    hang_eq (hd.comm b c) (by rw [hG.ang_comm b c a, ← hang_eq, hG.ang_comm a b c])
  have hd_ba_ca := (areCongruentTriangles_iff.mp hcong).2.2.2.2.1
  rwa [hd.comm b a, hd.comm c a] at hd_ba_ca

/-- **Side-Side-Side (SSS) Congruence** for non-collinear triangles in a neutral geometry. -/
theorem IsNeutralGeometry.areCongruentTriangles_of_sss (hN : IsNeutralGeometry L d ang)
    {a b c a' b' c' : P} (hnc : ¬ AreCollinear L a b c) (hnc' : ¬ AreCollinear L a' b' c')
    (hdab : d a b = d a' b') (hdbc : d b c = d b' c') (hdac : d a c = d a' c') :
    AreCongruentTriangles L d ang a b c a' b' c' := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have hray_laws := (hasProtractorRayLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.1).2.2.2
  have hab := ne₁₂_of_not_areCollinear hL hnc; have ha'c' := ne₁₃_of_not_areCollinear hL hnc'
  have hc_not_ab : c ∉ lineThrough L a b := fun hc ↦
    hnc ((areCollinear_iff_mem_lineThrough hL hab c).mpr hc)
  have hlab := lineThrough_mem hL hab
  obtain ⟨h, h', hh_pair, hch⟩ := choose_halfPlane_of_notMem hP hlab hc_not_ab
  obtain ⟨p, hph, hp_ang⟩ := (hray_laws a b hab h h' hh_pair).1 (ang b' a' c')
    ⟨hG.ang_pos_of_not_areCollinear hnc', hG.ang_lt_pi_of_not_areCollinear hnc'⟩
  have hap : a ≠ p := fun heq ↦ hh_pair.notMem_line_left hph (heq ▸ mem_lineThrough_left L a b)
  obtain ⟨c₁, ⟨hc₁_ray, hdc₁⟩, _⟩ := hM.existsUnique_mem_metricRay_dist_eq hap (hd.nonneg a' c')
  have hac₁ : a ≠ c₁ := fun heq ↦ ha'c' (hd.eq_zero_iff.mp (by rw [← hdc₁, ← heq, hd.self]))
  have hc₁_sdiff : c₁ ∈ metricRay L d a p \ {a} := ⟨hc₁_ray, fun h ↦ hac₁ h.symm⟩
  have hp_ss_c₁ := hP.sameSide_of_mem_metricRay hlab (mem_lineThrough_left L a b)
    (hh_pair.notMem_line_left hph) hc₁_sdiff
  have hc₁_h := mem_halfPlane_of_sameSide hh_pair hd hph hp_ss_c₁
  have hss := (hh_pair.sameSide_iff hd).mpr (Or.inl ⟨hc₁_h, hch⟩)
  have hnc₁ : ¬ AreCollinear L a b c₁ := fun hcol ↦
    (sameSide_iff.mp hss).1 ((areCollinear_iff_mem_lineThrough hL hab c₁).mp hcol)
  have hang_bac₁ :=
    (hG.ang_eq_of_mem_metricRay hab hap (right_mem_metricRay_sdiff hab) hc₁_sdiff).symm.trans hp_ang
  have hcong₁ := hN.areCongruentTriangles_of_sas hnc₁ hnc' hdab hang_bac₁ hdc₁
  have hd_ac₁ := hdc₁.trans hdac.symm
  have hd_bc₁ := (areCongruentTriangles_iff.mp hcong₁).2.2.2.1.trans hdbc.symm
  suffices hc₁c : c₁ = c from hc₁c ▸ hcong₁
  by_contra hne; have hm_btw := hM.metricBetween_midpoint hne; set m := hM.midpoint c₁ c
  have hc₁m := (metricBetween_iff.mp hm_btw).1; have hmc := (metricBetween_iff.mp hm_btw).2.1
  have hlcc₁ := lineThrough_mem hL hne; have hlmc₁ := lineThrough_mem hL hc₁m.symm
  have hm_lcc₁ :=
    (areCollinear_iff_mem_lineThrough hL hne m).mp (metricBetween_iff.mp hm_btw).2.2.2.1.perm₂₃
  have hline_mc₁ : lineThrough L m c₁ = lineThrough L c₁ c :=
    (eq_lineThrough_of_mem hL hc₁m.symm hlcc₁ hm_lcc₁ (mem_lineThrough_left L c₁ c)).symm
  have hv_not {v : P} (hv_ab : v ∈ lineThrough L a b) (hdv : d v c₁ = d v c) :
      v ∉ lineThrough L m c₁ := fun hv_mc₁ ↦ by
    have hv_cc₁ : v ∈ lineThrough L c₁ c := hline_mc₁ ▸ hv_mc₁
    have hvc : v ≠ c := fun h ↦ (sameSide_iff.mp hss).2.1 (h ▸ hv_ab)
    have hvc₁ : v ≠ c₁ := fun h ↦ (sameSide_iff.mp hss).1 (h ▸ hv_ab)
    obtain ⟨c₂, hc_ext⟩ := hM.exists_metricBetween_ext hvc.symm; have hc₂vc := hc_ext.symm hd
    have hc₁_vc : c₁ ∈ lineThrough L v c :=
      (eq_lineThrough_of_mem hL hvc hlcc₁ hv_cc₁ (mem_lineThrough_right L c₁ c)) ▸
        mem_lineThrough_left L c₁ c
    have hcu : c₁ ∈ metricRay L d v c₂ ∪ metricRay L d v c := by
      rw [hM.metricRay_union_of_metricBetween hc₂vc,
        (lineThrough_eq_of_metricBetween_mid hL hc₂vc).1]; exact hc₁_vc
    rcases hcu with hc₁_c₂ | hc₁_c
    · exact not_mem_opp_ray_of_sameSide hP hlab hv_ab hc_not_ab hc_ext hss hvc₁.symm hc₁_c₂
    · exact hne ((hM.existsUnique_mem_metricRay_dist_eq hvc (hd.nonneg v c)).unique
        ⟨hc₁_c, hdv⟩ ⟨right_mem_metricRay L d v c, rfl⟩)
  have hang_right {v : P} (hv_ab : v ∈ lineThrough L a b) (hdv : d v c₁ = d v c) :
      ang c₁ m v = Real.pi / 2 := by
    have hv_nmc₁ := hv_not hv_ab hdv
    have hv_ncc₁ : v ∉ lineThrough L c₁ c := fun h ↦ hv_nmc₁ (hline_mc₁.symm ▸ h)
    have hnc_v : ¬ AreCollinear L v c₁ c := fun hc ↦
      hv_ncc₁ ((areCollinear_iff_mem_lineThrough hL hne v).mp hc.rot)
    have hiso := (hN.dist_eq_iff_ang_eq hnc_v).mp hdv
    have hvc₁ := ne₁₂_of_not_areCollinear hL hnc_v; have hvc := ne₁₃_of_not_areCollinear hL hnc_v
    have hr₁ : m ∈ metricRay L d c₁ c \ {c₁} :=
      ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl hm_btw))), fun h ↦ hc₁m h.symm⟩
    have hr₂ : m ∈ metricRay L d c c₁ \ {c} :=
      ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl (hm_btw.symm hd)))), fun h ↦ hmc h⟩
    have hnc_c₁vm : ¬ AreCollinear L c₁ v m := fun hc ↦
      hv_nmc₁ ((areCollinear_iff_mem_lineThrough hL hc₁m.symm v).mp hc.perm₁₃.perm₂₃)
    have hnc_cvm : ¬ AreCollinear L c v m := fun hc ↦ hv_ncc₁
      ((eq_lineThrough_of_mem hL hmc hlcc₁ hm_lcc₁ (mem_lineThrough_right L c₁ c)).symm ▸
        (areCollinear_iff_mem_lineThrough hL hmc v).mp hc.perm₁₃.perm₂₃)
    have hang_m : ang v c₁ m = ang v c m := by
      rw [← hG.ang_eq_of_mem_metricRay hvc₁.symm hne (right_mem_metricRay_sdiff hvc₁.symm) hr₁,
        hiso, hG.ang_eq_of_mem_metricRay hvc.symm (Ne.symm hne)
          (right_mem_metricRay_sdiff hvc.symm) hr₂]
    have hd_m : d c₁ m = d c m := (hM.dist_midpoint_left c₁ c).trans
      ((hM.dist_midpoint_right c₁ c).symm.trans (hd.comm m c))
    have hcong := hN.areCongruentTriangles_of_sas hnc_c₁vm hnc_cvm
      (by rw [hd.comm c₁ v, hd.comm c v, hdv]) hang_m hd_m
    have hsupp := hG.ang_add_ang_eq_pi_of_metricBetween hm_btw (fun hc ↦ hnc_c₁vm hc.perm₁₂.perm₂₃)
    rw [hG.ang_comm v m c] at hsupp; linarith [(areCongruentTriangles_iff.mp hcong).2.2.2.2.2.2.2]
  have ha_ab := mem_lineThrough_left L a b; have hb_ab := mem_lineThrough_right L a b
  have ha_not := hv_not ha_ab hd_ac₁; have hb_not := hv_not hb_ab hd_bc₁
  have hma : m ≠ a := fun h ↦ ha_not (h ▸ mem_lineThrough_left L m c₁)
  obtain ⟨a₂, ha_ext⟩ := hM.exists_metricBetween_ext hma.symm; have hlma := lineThrough_mem hL hma
  have hline_maa₂ := (lineThrough_eq_of_metricBetween_mid hL ha_ext).2.symm
  have hnc_mc₁a : ¬ AreCollinear L m c₁ a := fun hc ↦
    ha_not ((areCollinear_iff_mem_lineThrough hL hc₁m.symm a).mp hc)
  have hsupp_a₂ := hG.ang_add_ang_eq_pi_of_metricBetween ha_ext (fun hc ↦ hnc_mc₁a hc.perm₂₃)
  have hang_a₂ : ang c₁ m a₂ = Real.pi / 2 := by
    rw [hG.ang_comm a m c₁, hang_right ha_ab hd_ac₁] at hsupp_a₂; linarith
  obtain ⟨k, k', hk, ha_k⟩ := choose_halfPlane_of_notMem hP hlmc₁ ha_not
  have hopp_aa₂ :=
    hP.oppositeSide_of_metricBetween hlmc₁ (mem_lineThrough_left L m c₁) ha_not ha_ext
  have hnss_aa₂ := (hP.oppositeSide_iff_not_sameSide hlmc₁ ha_not
    (oppositeSide_iff.mp hopp_aa₂).2.1).mp hopp_aa₂
  rw [hk.sameSide_iff hd] at hnss_aa₂
  have ha₂_k' : a₂ ∈ k' := ((isHalfPlanePairFor_iff.mp hk).1.symm ▸
    (oppositeSide_iff.mp hopp_aa₂).2.1 : a₂ ∈ k ∪ k').resolve_left fun ha₂_k ↦
      hnss_aa₂ (Or.inl ⟨ha_k, ha₂_k⟩)
  have hmem_of_ray {q q' : Set P} (hqq : IsHalfPlanePairFor L d (lineThrough L m c₁) q q')
      (hbq : b ∈ q) {x : P} (hxq : x ∈ q) (hmx : m ≠ x)
      (hlx : lineThrough L m x = lineThrough L m a)
      (hang_x : ang c₁ m x = Real.pi / 2) : b ∈ lineThrough L m a := by
    have hr := (hray_laws m c₁ hc₁m.symm q q' hqq).2 b hbq x hxq
      ((hang_right hb_ab hd_bc₁).trans hang_x.symm)
    exact hlx ▸ metricRay_subset_of_mem hL (lineThrough_mem hL hmx)
      (mem_lineThrough_left L m x) (mem_lineThrough_right L m x) hmx
      (hr ▸ right_mem_metricRay L d m b)
  have hb_ma : b ∈ lineThrough L m a := by
    rcases ((isHalfPlanePairFor_iff.mp hk).1.symm ▸ hb_not : b ∈ k ∪ k') with hbk | hbk'
    · exact hmem_of_ray hk hbk ha_k hma rfl (hang_right ha_ab hd_ac₁)
    · exact hmem_of_ray (hk.symm hd) hbk' ha₂_k'
        (metricBetween_iff.mp ha_ext).2.1 hline_maa₂ hang_a₂
  have hm_ab := (eq_lineThrough_of_mem hL hab hlma (mem_lineThrough_right L m a) hb_ma) ▸
    mem_lineThrough_left L m a
  exact Set.notMem_empty m ((sameSide_iff_openMetricSegment.mp hss).2.2 ▸
    ⟨mem_openMetricSegment_iff.mpr hm_btw, hm_ab⟩)
end CoreTheorems

section EuclideanWitnesses
private lemma euclideanPlaneDist_origin (x y r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 + y ^ 2 = r ^ 2) :
    euclideanPlaneDist (0, 0) (x, y) = r := by
  rw [euclideanPlaneDist_apply, show ((0 : ℝ) - x) ^ 2 + (0 - y) ^ 2 = r ^ 2 by
    linear_combination h, Real.sqrt_sq hr]

/-- Positive witness for `BirkhoffGeometry.IsMetricMidpoint` on the Euclidean plane. -/
theorem isMetricMidpoint_euclideanPlane_witness :
    IsMetricMidpoint euclideanPlaneLines euclideanPlaneDist (1, 0) (0, 0) (2, 0) :=
  isMetricMidpoint_iff.mpr ⟨Or.inr (Or.inr metricBetween_euclideanPlane_witness), by
    simp only [euclideanPlaneDist_apply]; congr 1; norm_num⟩

/-- Negative witness for `BirkhoffGeometry.IsMetricMidpoint` on the Euclidean plane. -/
theorem not_isMetricMidpoint_euclideanPlane_witness :
    ¬ IsMetricMidpoint euclideanPlaneLines euclideanPlaneDist (0, 0) (0, 0) (2, 0) := fun hm ↦ by
  have heq := (isMetricMidpoint_iff.mp hm).2; rw [isDistanceFunction_euclideanPlaneDist.self] at heq
  exact (by norm_num : ((0 : ℝ), (0 : ℝ)) ≠ (2, 0))
    (isDistanceFunction_euclideanPlaneDist.eq_zero_iff.mp heq.symm)

/-- Positive witness for `BirkhoffGeometry.OppositeSide` on the Euclidean plane. -/
theorem oppositeSide_euclideanPlane_witness :
    OppositeSide euclideanPlaneLines euclideanPlaneDist
      (lineThrough euclideanPlaneLines (0, 0) (1, 0)) (0, 1) (0, -1) := by
  have hnot {y : ℝ} (hy : y ≠ 0) :
      ((0 : ℝ), y) ∉ lineThrough euclideanPlaneLines (0, 0) (1, 0) := by
    rw [lineThrough_euclideanPlaneLines_eq (by norm_num)]
    rintro ⟨t, ht⟩; exact hy (by simpa using congrArg Prod.snd ht)
  exact (isPaschGeometry_euclideanPlane.oppositeSide_iff_not_sameSide
    (lineThrough_mem isIncidenceGeometry_euclideanPlaneLines (by norm_num))
    (hnot one_ne_zero) (hnot (by norm_num))).mpr not_sameSide_euclideanPlane_witness

/-- Negative witness for `BirkhoffGeometry.OppositeSide` on the Euclidean plane. -/
theorem not_oppositeSide_euclideanPlane_witness :
    ¬ OppositeSide euclideanPlaneLines euclideanPlaneDist
      (lineThrough euclideanPlaneLines (0, 0) (1, 0)) (0, 1) (1, 2) := by
  obtain ⟨hp, hq, _⟩ := sameSide_iff.mp sameSide_euclideanPlane_witness
  exact fun hopp ↦ (isPaschGeometry_euclideanPlane.oppositeSide_iff_not_sameSide
    (lineThrough_mem isIncidenceGeometry_euclideanPlaneLines (by norm_num)) hp hq).mp
    hopp sameSide_euclideanPlane_witness

/-- Positive witness for `BirkhoffGeometry.IsAngleBisectorPoint` on the Euclidean plane. -/
theorem isAngleBisectorPoint_euclideanPlane_witness :
    IsAngleBisectorPoint euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle
      (0, 0) (1, 0) (0, 1) (1, 1) := by
  refine isAngleBisectorPoint_iff.mpr ⟨mem_angleInterior_euclideanPlane_witness, ?_⟩
  have hbdd (p q : ℝ × ℝ) : euclideanPlaneAngle p (0, 0) q ∈ Set.Icc 0 Real.pi := by
    rw [euclideanPlaneAngle_apply]
    exact ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  exact Real.injOn_cos (hbdd (1, 0) (1, 1)) (hbdd (1, 1) (0, 1)) (by
    rw [cos_euclideanPlaneAngle, cos_euclideanPlaneAngle,
      euclideanPlaneDist_origin 1 0 1 (by norm_num) (by norm_num),
      euclideanPlaneDist_origin 0 1 1 (by norm_num) (by norm_num)]; ring)

/-- Negative witness for `BirkhoffGeometry.IsAngleBisectorPoint` on the Euclidean plane. -/
theorem not_isAngleBisectorPoint_euclideanPlane_witness :
    ¬ IsAngleBisectorPoint euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle
      (0, 0) (1, 0) (0, 1) (-1, 1) :=
  fun h ↦ notMem_angleInterior_euclideanPlane_witness (isAngleBisectorPoint_iff.mp h).1

/-- Positive witness for `BirkhoffGeometry.AreCongruentTriangles` on the Euclidean plane. -/
theorem areCongruentTriangles_euclideanPlane_witness :
    AreCongruentTriangles euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle
      (0, 0) (1, 0) (0, 1) (0, 0) (0, 1) (-1, 0) := by
  have hnc₂ : ¬ AreCollinear euclideanPlaneLines (0, 0) (0, 1) (-1, 0) := fun hcol ↦ by
    have h0 := planeCross_eq_zero_iff_areCollinear.mpr hcol; norm_num at h0
  refine isNeutralGeometry_euclideanPlane.areCongruentTriangles_of_sss
    not_areCollinear_euclideanPlaneLines_witness hnc₂ ?_ ?_ ?_ <;>
    (simp only [euclideanPlaneDist_apply]; congr 1; norm_num)

/-- Negative witness for `BirkhoffGeometry.AreCongruentTriangles` on the Euclidean plane. -/
theorem not_areCongruentTriangles_euclideanPlane_witness :
    ¬ AreCongruentTriangles euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle
      (0, 0) (1, 0) (0, 1) (0, 0) (2, 0) (0, 1) := fun h ↦ by
  linarith [(areCongruentTriangles_iff.mp h).2.2.1,
    euclideanPlaneDist_origin 1 0 1 (by norm_num) (by norm_num),
    euclideanPlaneDist_origin 2 0 2 (by norm_num) (by norm_num)]
end EuclideanWitnesses

end BirkhoffGeometry
