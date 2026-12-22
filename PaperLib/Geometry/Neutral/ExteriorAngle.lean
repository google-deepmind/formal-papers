module

public import PaperLib.Geometry.Neutral.Congruence

/-!
# The Exterior Angle Inequality, Metric Triangle Inequality, Perpendiculars, and Parallels

Euclid's exterior angle inequality, the two-angle sum bound, Angle-Angle-Side (AAS) congruence,
the scalene inequality, the global metric triangle inequality with exact betweenness equality
characterization, perpendicular lines, erected and dropped perpendiculars, orthogonal feet and
shortest-distance minimization, Hypotenuse-Leg (HL) congruence, and universal existence of
disjoint parallels via alternate interior angles in `namespace BirkhoffGeometry`.

## Main declarations

- `BirkhoffGeometry.ArePerpendicular`, `BirkhoffGeometry.IsPerpFoot`,
  `BirkhoffGeometry.IsNeutralGeometry.perpFoot`: perpendicular lines and canonical orthogonal feet.
- `BirkhoffGeometry.IsNeutralGeometry.ang_lt_exterior_left`,
  `BirkhoffGeometry.IsNeutralGeometry.ang_lt_exterior_right`,
  `BirkhoffGeometry.IsNeutralGeometry.ang_add_ang_lt_pi`,
  `BirkhoffGeometry.IsNeutralGeometry.areCongruentTriangles_of_aas`: exterior angle inequalities,
  two-angle sum bound, and AAS triangle congruence.
- `BirkhoffGeometry.IsNeutralGeometry.ang_lt_ang_of_dist_lt_dist`,
  `BirkhoffGeometry.IsNeutralGeometry.dist_lt_dist_iff_ang_lt_ang`,
  `BirkhoffGeometry.IsNeutralGeometry.dist_lt_add_of_not_areCollinear`,
  `BirkhoffGeometry.IsNeutralGeometry.dist_triangle`,
  `BirkhoffGeometry.IsNeutralGeometry.dist_eq_add_iff`: scalene and global metric triangle
  inequalities with equality criterion.
- `BirkhoffGeometry.IsProtractorGeometry.ang_eq_pi_div_two_of_arePerpendicular`,
  `BirkhoffGeometry.IsProtractorGeometry.existsUnique_arePerpendicular_mem`,
  `BirkhoffGeometry.IsNeutralGeometry.existsUnique_arePerpendicular_notMem`,
  `BirkhoffGeometry.IsNeutralGeometry.existsUnique_isPerpFoot`,
  `BirkhoffGeometry.IsNeutralGeometry.dist_lt_of_arePerpendicular`,
  `BirkhoffGeometry.IsNeutralGeometry.areCongruentTriangles_of_hl`: erected and dropped
  perpendiculars, foot minimization, and HL congruence.
- `BirkhoffGeometry.IsNeutralGeometry.areDisjointParallel_of_alternateInterior_eq`,
  `BirkhoffGeometry.IsNeutralGeometry.areDisjointParallel_of_arePerpendicular`,
  `BirkhoffGeometry.IsNeutralGeometry.exists_areDisjointParallel_mem`: alternate interior angles,
  common perpendiculars, and universal existence of disjoint parallels.
-/

@[expose] public section

namespace BirkhoffGeometry

section Definitions
variable {P : Type*}
/-- Two lines $l_1, l_2$ in $L$ are *perpendicular* ($l_1 \perp l_2$) if $l_1 \neq l_2$ and there
exist $a \in l_1 \cap l_2$, $b \in l_1 \setminus \{a\}$, and $c \in l_2 \setminus \{a\}$ satisfying
$\mathrm{ang}(b, a, c) = \pi / 2$. -/
def ArePerpendicular (L : Set (Set P)) (ang : P → P → P → ℝ) (l₁ l₂ : Set P) : Prop :=
  l₁ ∈ L ∧ l₂ ∈ L ∧ l₁ ≠ l₂ ∧
    ∃ a ∈ l₁ ∩ l₂, ∃ b ∈ l₁ \ {a}, ∃ c ∈ l₂ \ {a}, ang b a c = Real.pi / 2

/-- Definitional unfolding of `BirkhoffGeometry.ArePerpendicular`. -/
lemma arePerpendicular_def (L : Set (Set P)) (ang : P → P → P → ℝ) (l₁ l₂ : Set P) :
    ArePerpendicular L ang l₁ l₂ =
      (l₁ ∈ L ∧ l₂ ∈ L ∧ l₁ ≠ l₂ ∧
        ∃ a ∈ l₁ ∩ l₂, ∃ b ∈ l₁ \ {a}, ∃ c ∈ l₂ \ {a}, ang b a c = Real.pi / 2) := rfl

/-- Characterization of `BirkhoffGeometry.ArePerpendicular` via distinct intersecting lines
forming a right angle. -/
@[simp, grind =] lemma arePerpendicular_iff {L : Set (Set P)} {ang : P → P → P → ℝ}
    {l₁ l₂ : Set P} :
    ArePerpendicular L ang l₁ l₂ ↔
      l₁ ∈ L ∧ l₂ ∈ L ∧ l₁ ≠ l₂ ∧
        ∃ a ∈ l₁ ∩ l₂, ∃ b ∈ l₁ \ {a}, ∃ c ∈ l₂ \ {a}, ang b a c = Real.pi / 2 := Iff.rfl

/-- The left line in a perpendicular pair belongs to $L$. -/
lemma ArePerpendicular.mem_left {L : Set (Set P)} {ang : P → P → P → ℝ} {l₁ l₂ : Set P}
    (h : ArePerpendicular L ang l₁ l₂) : l₁ ∈ L := (arePerpendicular_iff.mp h).1

/-- The right line in a perpendicular pair belongs to $L$. -/
lemma ArePerpendicular.mem_right {L : Set (Set P)} {ang : P → P → P → ℝ} {l₁ l₂ : Set P}
    (h : ArePerpendicular L ang l₁ l₂) : l₂ ∈ L := (arePerpendicular_iff.mp h).2.1

/-- Perpendicular lines are distinct ($l_1 \neq l_2$). -/
theorem ArePerpendicular.ne {L : Set (Set P)} {ang : P → P → P → ℝ} {l₁ l₂ : Set P}
    (h : ArePerpendicular L ang l₁ l₂) : l₁ ≠ l₂ := (arePerpendicular_iff.mp h).2.2.1

/-- Irreflexivity of line perpendicularity: no subset $l$ satisfies $l \perp l$. -/
theorem ArePerpendicular.irrefl (L : Set (Set P)) (ang : P → P → P → ℝ) (l : Set P) :
    ¬ ArePerpendicular L ang l l := fun h ↦ h.ne rfl

/-- Symmetry of `BirkhoffGeometry.ArePerpendicular` whenever $\mathrm{ang}$ is symmetric in its
outer arguments. -/
theorem ArePerpendicular.symm {L : Set (Set P)} {ang : P → P → P → ℝ}
    (hsym : ∀ x y z : P, ang x y z = ang z y x) {l₁ l₂ : Set P}
    (h : ArePerpendicular L ang l₁ l₂) : ArePerpendicular L ang l₂ l₁ := by
  obtain ⟨hl₁, hl₂, hne, a, ⟨ha₁, ha₂⟩, b, hb, c, hc, hang⟩ := arePerpendicular_iff.mp h
  exact arePerpendicular_iff.mpr
    ⟨hl₂, hl₁, hne.symm, a, ⟨ha₂, ha₁⟩, c, hc, b, hb, (hsym c a b).trans hang⟩

/-- Point $q \in P$ is an *orthogonal foot* of $p$ on $l$ if $l \in L$, $q \in l$, and either
$p = q$ or $p \neq q$ with $\overleftrightarrow{pq} \perp l$. -/
def IsPerpFoot (L : Set (Set P)) (ang : P → P → P → ℝ) (p : P) (l : Set P) (q : P) : Prop :=
  l ∈ L ∧ q ∈ l ∧ (p = q ∨ p ≠ q ∧ ArePerpendicular L ang (lineThrough L p q) l)

/-- Definitional unfolding of `BirkhoffGeometry.IsPerpFoot`. -/
lemma isPerpFoot_def (L : Set (Set P)) (ang : P → P → P → ℝ) (p : P) (l : Set P) (q : P) :
    IsPerpFoot L ang p l q =
      (l ∈ L ∧ q ∈ l ∧ (p = q ∨ p ≠ q ∧ ArePerpendicular L ang (lineThrough L p q) l)) := rfl

/-- Characterization of `BirkhoffGeometry.IsPerpFoot` via incidence on $l$ and either equality or
perpendicularity of $\overleftrightarrow{pq}$ to $l$. -/
@[simp, grind =] lemma isPerpFoot_iff {L : Set (Set P)} {ang : P → P → P → ℝ}
    {p : P} {l : Set P} {q : P} :
    IsPerpFoot L ang p l q ↔
      l ∈ L ∧ q ∈ l ∧ (p = q ∨ p ≠ q ∧ ArePerpendicular L ang (lineThrough L p q) l) := Iff.rfl

/-- The target line $l$ of an orthogonal foot belongs to $L$. -/
lemma IsPerpFoot.line_mem {L : Set (Set P)} {ang : P → P → P → ℝ} {p : P} {l : Set P} {q : P}
    (h : IsPerpFoot L ang p l q) : l ∈ L := (isPerpFoot_iff.mp h).1

/-- An orthogonal foot $q$ of $p$ on $l$ belongs to $l$. -/
lemma IsPerpFoot.mem {L : Set (Set P)} {ang : P → P → P → ℝ} {p : P} {l : Set P} {q : P}
    (h : IsPerpFoot L ang p l q) : q ∈ l := (isPerpFoot_iff.mp h).2.1
end Definitions

section Pullback
variable {P₁ P₂ : Type*} (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (ang₂ : P₂ → P₂ → P₂ → ℝ)

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.ArePerpendicular`. -/
theorem arePerpendicular_comap (l₁ l₂ : Set P₁) :
    ArePerpendicular (comapLines e L₂) (comapAngle e ang₂) l₁ l₂ ↔
      ArePerpendicular L₂ ang₂ (e.symm ⁻¹' l₁) (e.symm ⁻¹' l₂) := by
  have hne_iff : l₁ ≠ l₂ ↔ e.symm ⁻¹' l₁ ≠ e.symm ⁻¹' l₂ :=
    ⟨fun h heq ↦ h (Set.ext fun x ↦ by simpa using congrArg (e x ∈ ·) heq),
      fun h heq ↦ h (heq ▸ rfl)⟩
  simp only [arePerpendicular_iff, mem_comapLines_iff, hne_iff, comapAngle_apply]
  refine ⟨fun ⟨hl₁, hl₂, hne, a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hba⟩, c, ⟨hc₂, hca⟩, hang⟩ ↦
      ⟨hl₁, hl₂, hne, e a, ⟨by simpa using ha₁, by simpa using ha₂⟩,
        e b, ⟨by simpa using hb₁, fun h ↦ hba (e.injective h)⟩,
        e c, ⟨by simpa using hc₂, fun h ↦ hca (e.injective h)⟩, hang⟩,
    fun ⟨hl₁, hl₂, hne, a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hba⟩, c, ⟨hc₂, hca⟩, hang⟩ ↦
      ⟨hl₁, hl₂, hne, e.symm a, ⟨ha₁, ha₂⟩,
        e.symm b, ⟨hb₁, fun h ↦ hba (e.symm.injective h)⟩,
        e.symm c, ⟨hc₂, fun h ↦ hca (e.symm.injective h)⟩, by simpa using hang⟩⟩

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.IsPerpFoot`. -/
theorem isPerpFoot_comap (p : P₁) (l : Set P₁) (q : P₁) :
    IsPerpFoot (comapLines e L₂) (comapAngle e ang₂) p l q ↔
      IsPerpFoot L₂ ang₂ (e p) (e.symm ⁻¹' l) (e q) := by
  have hpre : e.symm ⁻¹' lineThrough (comapLines e L₂) p q = lineThrough L₂ (e p) (e q) := by
    rw [lineThrough_comapLines]; ext y; simp
  simp only [isPerpFoot_iff, mem_comapLines_iff, Set.mem_preimage, e.symm_apply_apply,
    e.injective.eq_iff, ne_eq, arePerpendicular_comap, hpre]
end Pullback

section CoreTheorems
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
/-- If $a * b * c$ in an incidence geometry, the lines $\overleftrightarrow{ab}$,
$\overleftrightarrow{bc}$, and $\overleftrightarrow{ac}$ coincide. -/
lemma lineThrough_eq_of_metricBetween (hL : IsIncidenceGeometry L) {a b c : P}
    (habc : MetricBetween L d a b c) :
    lineThrough L a b = lineThrough L a c ∧ lineThrough L b c = lineThrough L a c := by
  have hm := lineThrough_eq_of_metricBetween_mid hL habc
  exact ⟨(lineThrough_comm L a b).trans (hm.2.trans hm.1.symm), hm.1.symm⟩

private lemma lineThrough_eq_of_mem_metricRay_sdiff (hL : IsIncidenceGeometry L) {a c q : P}
    (hac : a ≠ c) (hq : q ∈ metricRay L d a c \ {a}) :
    lineThrough L a q = lineThrough L a c := by
  have haq : a ≠ q := fun h ↦ hq.2 h.symm
  have hql := metricRay_subset_of_mem hL (lineThrough_mem hL hac) (mem_lineThrough_left L a c)
    (mem_lineThrough_right L a c) hac hq.1
  exact (eq_lineThrough_of_mem hL haq (lineThrough_mem hL hac)
    (mem_lineThrough_left L a c) hql).symm

private lemma not_areCollinear_of_lineThrough_eq (hL : IsIncidenceGeometry L) {a b c x : P}
    (hnc : ¬ AreCollinear L a b c) (hax : a ≠ x) (heq : lineThrough L a x = lineThrough L a c) :
    ¬ AreCollinear L a b x := fun hcol ↦ by
  have hb_ac : b ∈ lineThrough L a c :=
    heq ▸ (areCollinear_iff_mem_lineThrough hL hax b).mp hcol.perm₂₃
  exact hnc ((areCollinear_iff_mem_lineThrough hL
    (ne₁₃_of_not_areCollinear hL hnc) b).mpr hb_ac).perm₂₃

/-- Extending a segment beyond $y$ by any positive length $r > 0$ produces a point $z$ with
$x * y * z$ and $d(y, z) = r$. -/
lemma exists_metricBetween_dist_eq (hM : IsMetricGeometry L d) {x y : P} (hxy : x ≠ y)
    {r : ℝ} (hr : 0 < r) : ∃ z : P, MetricBetween L d x y z ∧ d y z = r := by
  have hxy_pos := hM.isDistanceFunction.pos_of_ne hxy
  obtain ⟨z, ⟨hz_ray, hdxz⟩, _⟩ := hM.existsUnique_mem_metricRay_dist_eq hxy
    (by positivity : 0 ≤ d x y + r)
  have hxyz := hM.metricBetween_of_mem_metricRay_of_dist_gt hxy hz_ray (by linarith)
  exact ⟨z, hxyz, by linarith [(metricBetween_iff.mp hxyz).2.2.2.2]⟩

/-- Replacing one side endpoint $c$ of $\angle bac$ by a point $m$ strictly between $a$ and $c$
preserves the angle measure $\mathrm{ang}(b, a, m) = \mathrm{ang}(b, a, c)$. -/
lemma ang_eq_of_metricBetween_mid (hG : IsProtractorGeometry L d ang) {a b m c : P}
    (hab : a ≠ b) (hamc : MetricBetween L d a m c) : ang b a m = ang b a c := by
  obtain ⟨ham, _, hac, _, _⟩ := metricBetween_iff.mp hamc
  exact (hG.ang_eq_of_mem_metricRay hab hac (right_mem_metricRay_sdiff hab)
    ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl hamc))), fun h ↦ ham h.symm⟩).symm

/-- Every line $l \in L$ in a metric geometry contains a point distinct from any given point $p$. -/
lemma exists_mem_line_sdiff (hM : IsMetricGeometry L d) {l : Set P} (hl : l ∈ L) (p : P) :
    ∃ q : P, q ∈ l \ {p} := by
  obtain ⟨f, hf⟩ := hM.hasRulerPostulate l hl
  obtain ⟨x₀, hx₀⟩ := hf.surjective 0; obtain ⟨x₁, hx₁⟩ := hf.surjective 1
  by_cases h0 : (x₀ : P) = p
  · exact ⟨x₁, x₁.property, fun h1 ↦ by
      linarith [congrArg f (Subtype.ext (h0.trans (Set.mem_singleton_iff.mp h1).symm))]⟩
  · exact ⟨x₀, x₀.property, h0⟩

private lemma mem_ray_or_metricBetween_of_mem_line_sdiff (hM : IsMetricGeometry L d)
    {l : Set P} (hl : l ∈ L) {a b x : P} (ha : a ∈ l) (hb : b ∈ l \ {a}) (hx : x ∈ l \ {a}) :
    x ∈ metricRay L d a b \ {a} ∨ MetricBetween L d x a b := by
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  have hab : a ≠ b := fun h ↦ hb.2 h.symm
  have hax : a ≠ x := fun h ↦ hx.2 h.symm
  obtain ⟨b', hb_ext⟩ := hM.exists_metricBetween_ext hab.symm
  have hb'ab := hb_ext.symm hd
  have hline_l : l = lineThrough L b' b := (eq_lineThrough_of_mem hL hab hl ha hb.1).trans
    (lineThrough_eq_of_metricBetween_mid hL hb'ab).1.symm
  have hxu : x ∈ metricRay L d a b' ∪ metricRay L d a b := by
    rw [hM.metricRay_union_of_metricBetween hb'ab]; exact hline_l ▸ hx.1
  rcases hxu with hxb' | hxb
  · refine Or.inr ?_
    have hb'_l : b' ∈ l := hline_l.symm ▸ mem_lineThrough_left L b' b
    obtain ⟨f, hf⟩ := hM.hasRulerPostulate l hl
    have hord := (metricBetween_iff_ruler hl hb'_l ha hb.1 hf).mp hb'ab
    have hray := (mem_metricRay_subtype_iff_ruler hl ha hb'_l
      (metricBetween_iff.mp hb'ab).1.symm hf ⟨x, hx.1⟩).mp hxb'
    have hfne : f ⟨a, ha⟩ ≠ f ⟨x, hx.1⟩ := fun h ↦ hax (congrArg Subtype.val (hf.injective h))
    apply (metricBetween_iff_ruler hl hx.1 ha hb.1 hf).mpr
    rcases hord with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> rcases hray with ⟨_, hle⟩ | ⟨_, hle⟩
    · linarith
    · exact Or.inl ⟨lt_of_le_of_ne hle hfne.symm, h2⟩
    · exact Or.inr ⟨h2, lt_of_le_of_ne hle hfne⟩
    · linarith
  · exact Or.inl ⟨hxb, hx.2⟩

/-- **Exterior Angle Inequality (Left Remote Interior Angle)**: for non-collinear $(a, b, c)$ and
$b * c * e$, $\mathrm{ang}(b, a, c) < \mathrm{ang}(a, c, e)$. -/
theorem IsNeutralGeometry.ang_lt_exterior_left (hN : IsNeutralGeometry L d ang) {a b c e : P}
    (hnc : ¬ AreCollinear L a b c) (hbce : MetricBetween L d b c e) :
    ang b a c < ang a c e := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have hab := ne₁₂_of_not_areCollinear hL hnc; have hbc := ne₂₃_of_not_areCollinear hL hnc
  have hac := ne₁₃_of_not_areCollinear hL hnc
  have hamc : MetricBetween L d a (hM.midpoint a c) c := hM.metricBetween_midpoint hac
  set m := hM.midpoint a c
  obtain ⟨ham, hmc, _, _, _⟩ := metricBetween_iff.mp hamc
  obtain ⟨hl_am_ac, hl_mc_ac⟩ := lineThrough_eq_of_metricBetween hL hamc
  have hm_ac : m ∈ lineThrough L a c := hl_mc_ac ▸ mem_lineThrough_left L m c
  have hb_not_ac : b ∉ lineThrough L a c := fun hb ↦
    hnc ((areCollinear_iff_mem_lineThrough hL hac b).mpr hb).perm₂₃
  have hbm : b ≠ m := fun h ↦ hb_not_ac (h ▸ hm_ac)
  obtain ⟨f, hbmf, hdmf⟩ := exists_metricBetween_dist_eq hM hbm (hd.pos_of_ne hbm.symm)
  obtain ⟨_, hmf, hbf, _, _⟩ := metricBetween_iff.mp hbmf
  have hnc_mab : ¬ AreCollinear L m a b := fun hcol ↦ hb_not_ac
    (((lineThrough_comm L m a).trans hl_am_ac) ▸
      (areCollinear_iff_mem_lineThrough hL ham.symm b).mp hcol)
  have hnc_mcf : ¬ AreCollinear L m c f := fun hcol ↦ by
    have hf_ac : f ∈ lineThrough L a c :=
      hl_mc_ac ▸ (areCollinear_iff_mem_lineThrough hL hmc f).mp hcol
    have heq_mf := (eq_lineThrough_of_mem hL hmf (lineThrough_mem hL hac) hm_ac hf_ac).symm
    exact hb_not_ac (heq_mf ▸ (lineThrough_eq_of_metricBetween hL hbmf).2.symm ▸
      mem_lineThrough_left L b f)
  have hdma_eq_dmc : d m a = d m c := by
    rw [hd.comm m a, hM.dist_midpoint_left a c, hM.dist_midpoint_right a c]
  have hcong := hN.areCongruentTriangles_of_sas hnc_mab hnc_mcf hdma_eq_dmc
    (hG.ang_eq_of_metricBetween_vertical hnc_mab hamc hbmf) hdmf.symm
  have hang_bac_acf : ang b a c = ang a c f := by
    rw [← ang_eq_of_metricBetween_mid hG hab hamc, hG.ang_comm b a m,
      (areCongruentTriangles_iff.mp hcong).2.2.2.2.2.2.1, hG.ang_comm m c f,
      ang_eq_of_metricBetween_mid hG (ne₂₃_of_not_areCollinear hL hnc_mcf) (hamc.symm hd),
      hG.ang_comm f c a]
  have hlca : lineThrough L c a ∈ L := lineThrough_mem hL hac.symm
  have hb_not_ca : b ∉ lineThrough L c a := lineThrough_comm L a c ▸ hb_not_ac
  have hopp_bf := hP.oppositeSide_of_metricBetween hlca (lineThrough_comm L a c ▸ hm_ac)
    hb_not_ca hbmf
  have hopp_be :=
    hP.oppositeSide_of_metricBetween hlca (mem_lineThrough_left L c a) hb_not_ca hbce
  have hss_fe := hP.sameSide_of_oppositeSide_of_oppositeSide hlca (hopp_bf.symm hd) hopp_be
  obtain ⟨hl_bc_be, hl_ce_be⟩ := lineThrough_eq_of_metricBetween hL hbce
  have hl_bc_ce : lineThrough L b c = lineThrough L c e := hl_bc_be.trans hl_ce_be.symm
  have hlbc : lineThrough L b c ∈ L := lineThrough_mem hL hbc
  have ha_not_bc : a ∉ lineThrough L b c := fun ha ↦
    hnc ((areCollinear_iff_mem_lineThrough hL hbc a).mpr ha).rot.rot
  have hss_ma := hP.sameSide_of_metricBetween_mem_line hlbc (mem_lineThrough_right L b c)
    ha_not_bc (hamc.symm hd)
  have hss_mf := hP.sameSide_of_mem_metricRay hlbc (mem_lineThrough_left L b c)
    (sameSide_iff.mp hss_ma).1
    ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inr hbmf))), fun h ↦ hbf h.symm⟩
  have hf_int : f ∈ angleInterior L d c a e := mem_angleInterior_iff.mpr
    ⟨hss_fe, hl_bc_ce ▸ hP.sameSide_trans hlbc (hss_mf.symm hd) hss_ma⟩
  have hnc_cae : ¬ AreCollinear L c a e :=
    not_areCollinear_of_lineThrough_eq hL (fun h ↦ hnc h.rot)
      (metricBetween_iff.mp hbce).2.1 (hl_bc_ce.symm.trans (lineThrough_comm L b c))
  linarith [(hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    c a e f hnc_cae hf_int, hG.ang_pos_of_not_areCollinear
    (hL.ne_and_not_areCollinear_of_mem_angleInterior hnc_cae hf_int).2.2]

/-- **Exterior Angle Inequality (Right Remote Interior Angle)**: for non-collinear $(a, b, c)$ and
$b * c * e$, $\mathrm{ang}(a, b, c) < \mathrm{ang}(a, c, e)$. -/
theorem IsNeutralGeometry.ang_lt_exterior_right (hN : IsNeutralGeometry L d ang) {a b c e : P}
    (hnc : ¬ AreCollinear L a b c) (hbce : MetricBetween L d b c e) :
    ang a b c < ang a c e := by
  have hG := (isNeutralGeometry_iff.mp hN).1
  have hM := hG.isPaschGeometry.isMetricGeometry; have hL := hM.isIncidenceGeometry
  obtain ⟨e', hace'⟩ := hM.exists_metricBetween_ext (ne₁₃_of_not_areCollinear hL hnc)
  have hlt := hN.ang_lt_exterior_left (fun h ↦ hnc h.perm₁₂) hace'
  obtain ⟨hl_ac_ae', hl_ce'_ae'⟩ := lineThrough_eq_of_metricBetween hL hace'
  have hnc_cbe' : ¬ AreCollinear L c b e' :=
    not_areCollinear_of_lineThrough_eq hL (fun h ↦ hnc h.perm₁₃) (metricBetween_iff.mp hace').2.1
      (hl_ce'_ae'.trans (hl_ac_ae'.symm.trans (lineThrough_comm L a c)))
  rw [hG.ang_eq_of_metricBetween_vertical hnc_cbe' hbce (hace'.symm hM.isDistanceFunction),
    hG.ang_comm e c a] at hlt
  exact hlt

/-- **Two-Angle Sum Inequality**: in any neutral geometry, the sum of any two interior angles of a
non-collinear triangle is strictly less than $\pi$. -/
theorem IsNeutralGeometry.ang_add_ang_lt_pi (hN : IsNeutralGeometry L d ang) {a b c : P}
    (hnc : ¬ AreCollinear L a b c) : ang a b c + ang a c b < Real.pi := by
  have hG := (isNeutralGeometry_iff.mp hN).1
  have hM := hG.isPaschGeometry.isMetricGeometry
  obtain ⟨e, hbce⟩ :=
    hM.exists_metricBetween_ext (ne₂₃_of_not_areCollinear hM.isIncidenceGeometry hnc)
  have hsupp := hG.ang_add_ang_eq_pi_of_metricBetween hbce (fun h ↦ hnc h.perm₁₃)
  rw [hG.ang_comm b c a] at hsupp
  linarith [hN.ang_lt_exterior_right hnc hbce]

/-- **Angle-Angle-Side (AAS) Congruence** for non-collinear triangles in a neutral geometry. -/
theorem IsNeutralGeometry.areCongruentTriangles_of_aas (hN : IsNeutralGeometry L d ang)
    {a b c a' b' c' : P} (hnc : ¬ AreCollinear L a b c) (hnc' : ¬ AreCollinear L a' b' c')
    (ha : ang b a c = ang b' a' c') (hc : ang a c b = ang a' c' b') (hdab : d a b = d a' b') :
    AreCongruentTriangles L d ang a b c a' b' c' := by
  have hG := (isNeutralGeometry_iff.mp hN).1
  have hM := hG.isPaschGeometry.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have hab := ne₁₂_of_not_areCollinear hL hnc; have hac := ne₁₃_of_not_areCollinear hL hnc
  obtain ⟨q, ⟨hq_ray, hdaq⟩, huniq⟩ := hM.existsUnique_mem_metricRay_dist_eq hac (hd.nonneg a' c')
  have hdaq_pos : 0 < d a q := hdaq ▸ hd.pos_of_ne (ne₁₃_of_not_areCollinear hL hnc')
  have haq : a ≠ q := fun heq ↦ ne_of_gt hdaq_pos (heq ▸ hd.self a)
  have hq_sdiff : q ∈ metricRay L d a c \ {a} := ⟨hq_ray, fun h ↦ haq h.symm⟩
  have hnc_abq := not_areCollinear_of_lineThrough_eq hL hnc haq
    (lineThrough_eq_of_mem_metricRay_sdiff hL hac hq_sdiff)
  have hang_baq := (hG.ang_eq_of_mem_metricRay hab hac
    (right_mem_metricRay_sdiff hab) hq_sdiff).symm.trans ha
  have hcong := hN.areCongruentTriangles_of_sas hnc_abq hnc' hdab hang_baq hdaq
  have hang_aqb_eq : ang a q b = ang a c b :=
    (areCongruentTriangles_iff.mp hcong).2.2.2.2.2.2.2.trans hc.symm
  have hnot_btw {x y : P} (hnc_aby : ¬ AreCollinear L a b y) (haxy : MetricBetween L d a x y)
      (heq_ang : ang a x b = ang a y b) : False := by
    have hyxa := haxy.symm hd
    have hnc_ybx := not_areCollinear_of_lineThrough_eq hL (fun h ↦ hnc_aby h.perm₁₃)
      (metricBetween_iff.mp hyxa).1 (lineThrough_eq_of_metricBetween hL hyxa).1
    have hlt := hN.ang_lt_exterior_right (fun h ↦ hnc_ybx h.perm₁₂) hyxa
    rw [ang_eq_of_metricBetween_mid hG (ne₁₂_of_not_areCollinear hL hnc_ybx) hyxa,
      hG.ang_comm b y a, hG.ang_comm b x a, heq_ang] at hlt
    exact lt_irrefl _ hlt
  suffices hqc : q = c from hqc ▸ hcong
  rcases lt_trichotomy (d a q) (d a c) with hlt | heq_d | hgt
  · exact False.elim (hnot_btw hnc
      (hM.metricBetween_of_mem_metricRay_of_dist_lt hac hq_ray hdaq_pos hlt) hang_aqb_eq)
  · exact (huniq c ⟨right_mem_metricRay L d a c, heq_d.symm.trans hdaq⟩).symm
  · exact False.elim (hnot_btw hnc_abq
      (hM.metricBetween_of_mem_metricRay_of_dist_gt hac hq_ray hgt) hang_aqb_eq.symm)

/-- **Scalene Inequality (Forward)**: if $d(a, c) < d(a, b)$ in a non-collinear triangle
$\triangle abc$, then $\mathrm{ang}(a, b, c) < \mathrm{ang}(a, c, b)$. -/
theorem IsNeutralGeometry.ang_lt_ang_of_dist_lt_dist (hN : IsNeutralGeometry L d ang) {a b c : P}
    (hnc : ¬ AreCollinear L a b c) (hd_lt : d a c < d a b) : ang a b c < ang a c b := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have hab := ne₁₂_of_not_areCollinear hL hnc; have hbc := ne₂₃_of_not_areCollinear hL hnc
  have hdac_pos := hd.pos_of_ne (ne₁₃_of_not_areCollinear hL hnc)
  obtain ⟨w, ⟨hw_ray, hdaw⟩, _⟩ := hM.existsUnique_mem_metricRay_dist_eq hab hdac_pos.le
  have hawb := hM.metricBetween_of_mem_metricRay_of_dist_lt hab hw_ray
    (hdaw ▸ hdac_pos) (hdaw ▸ hd_lt)
  obtain ⟨haw, hwb, _, _, _⟩ := metricBetween_iff.mp hawb
  have hnc_cab : ¬ AreCollinear L c a b := fun h ↦ hnc h.rot
  have hw_int := hP.mem_angleInterior_of_metricBetween hnc_cab hawb
  have hnc_acw := not_areCollinear_of_lineThrough_eq hL (fun h ↦ hnc h.perm₂₃) haw
    (lineThrough_eq_of_mem_metricRay_sdiff hL hab ⟨hw_ray, fun h ↦ haw h.symm⟩)
  have hiso := (hN.dist_eq_iff_ang_eq hnc_acw).mp hdaw.symm
  have hbwa := hawb.symm hd
  have hnc_bcw := not_areCollinear_of_lineThrough_eq hL (fun h ↦ hnc h.rot.rot) hwb.symm
    (lineThrough_eq_of_metricBetween hL hbwa).1
  have hlt := hN.ang_lt_exterior_right (fun h ↦ hnc_bcw h.perm₁₂) hbwa
  rw [ang_eq_of_metricBetween_mid hG hbc hbwa, hG.ang_comm c b a, hG.ang_comm c w a, ← hiso] at hlt
  linarith [(hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    c a b w hnc_cab hw_int, hG.ang_pos_of_not_areCollinear
    (hL.ne_and_not_areCollinear_of_mem_angleInterior hnc_cab hw_int).2.2]

/-- **Scalene Inequality**: in any non-collinear triangle $\triangle abc$, $d(a, c) < d(a, b)$
holds if and only if $\mathrm{ang}(a, b, c) < \mathrm{ang}(a, c, b)$. -/
theorem IsNeutralGeometry.dist_lt_dist_iff_ang_lt_ang (hN : IsNeutralGeometry L d ang) {a b c : P}
    (hnc : ¬ AreCollinear L a b c) : d a c < d a b ↔ ang a b c < ang a c b := by
  refine ⟨hN.ang_lt_ang_of_dist_lt_dist hnc, fun hang ↦ ?_⟩
  rcases lt_trichotomy (d a c) (d a b) with hlt | heq | hgt
  · exact hlt
  · exact False.elim (ne_of_lt hang ((hN.dist_eq_iff_ang_eq hnc).mp heq.symm))
  · exact False.elim (lt_asymm hang (hN.ang_lt_ang_of_dist_lt_dist (fun h ↦ hnc h.perm₂₃) hgt))

/-- **Strict Non-Collinear Triangle Inequality**: for every non-collinear triple $(a, b, c)$,
$d(a, c) < d(a, b) + d(b, c)$. -/
theorem IsNeutralGeometry.dist_lt_add_of_not_areCollinear (hN : IsNeutralGeometry L d ang)
    {a b c : P} (hnc : ¬ AreCollinear L a b c) : d a c < d a b + d b c := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  obtain ⟨e, habe, hdbe⟩ := exists_metricBetween_dist_eq hM (ne₁₂_of_not_areCollinear hL hnc)
    (hd.pos_of_ne (ne₂₃_of_not_areCollinear hL hnc))
  obtain ⟨_, hbe, hae, _, hd_sum⟩ := metricBetween_iff.mp habe
  obtain ⟨hl_ab_ae, hl_be_ae⟩ := lineThrough_eq_of_metricBetween hL habe
  have hnc_aec : ¬ AreCollinear L a e c := fun h ↦
    (not_areCollinear_of_lineThrough_eq hL (fun hc ↦ hnc hc.perm₂₃) hae hl_ab_ae.symm) h.perm₂₃
  have hnc_cae : ¬ AreCollinear L c a e := fun h ↦ hnc_aec h.rot
  have hnc_bce : ¬ AreCollinear L b c e :=
    not_areCollinear_of_lineThrough_eq hL (fun h ↦ hnc h.rot.rot) hbe
      (hl_be_ae.trans (hl_ab_ae.symm.trans (lineThrough_comm L a b)))
  have hiso := (hN.dist_eq_iff_ang_eq hnc_bce).mp hdbe.symm
  have hb_int := hP.mem_angleInterior_of_metricBetween hnc_cae habe
  have hpos_acb := hG.ang_pos_of_not_areCollinear (fun h ↦ hnc h.perm₁₃)
  rw [hG.ang_comm b c a] at hpos_acb
  have hang_aec : ang a e c = ang b c e := by
    rw [hG.ang_comm a e c, ← ang_eq_of_metricBetween_mid hG (ne₂₃_of_not_areCollinear hL hnc_aec)
      (habe.symm hd), hG.ang_comm c e b, hiso]
  have hadd := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    c a e b hnc_cae hb_int
  have hd_lt := (hN.dist_lt_dist_iff_ang_lt_ang hnc_aec).mpr (by linarith)
  linarith

/-- **Global Metric Triangle Inequality**: in any neutral geometry, $d(p, r) \le d(p, q) + d(q, r)$
for all $p, q, r \in P$. -/
theorem IsNeutralGeometry.dist_triangle (hN : IsNeutralGeometry L d ang) (p q r : P) :
    d p r ≤ d p q + d q r := by
  by_cases hcol : AreCollinear L p q r
  · rcases areCollinear_iff.mp hcol with ⟨l, hl, hp, hq, hr⟩
    obtain ⟨f, hf⟩ :=
      (isNeutralGeometry_iff.mp hN).1.isPaschGeometry.isMetricGeometry.hasRulerPostulate l hl
    rw [← hf.abs_sub_eq ⟨p, hp⟩ ⟨r, hr⟩, ← hf.abs_sub_eq ⟨p, hp⟩ ⟨q, hq⟩,
      ← hf.abs_sub_eq ⟨q, hq⟩ ⟨r, hr⟩]
    exact abs_sub_le (f ⟨p, hp⟩) (f ⟨q, hq⟩) (f ⟨r, hr⟩)
  · exact (hN.dist_lt_add_of_not_areCollinear hcol).le

/-- **Triangle Inequality Equality Criterion**: in any neutral geometry,
$d(p, r) = d(p, q) + d(q, r)$ holds if and only if $p = q$, $q = r$, or $p * q * r$. -/
theorem IsNeutralGeometry.dist_eq_add_iff (hN : IsNeutralGeometry L d ang) {p q r : P} :
    d p r = d p q + d q r ↔ p = q ∨ q = r ∨ MetricBetween L d p q r := by
  have hd := (isNeutralGeometry_iff.mp hN).1.isPaschGeometry.isMetricGeometry.isDistanceFunction
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain rfl | hpq := eq_or_ne p q
    · exact Or.inl rfl
    · obtain rfl | hqr := eq_or_ne q r
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr (metricBetween_iff.mpr ⟨hpq, hqr, ?_, ?_, heq.symm⟩))
        · intro hpr; subst hpr; linarith [hd.self p, hd.pos_of_ne hpq, hd.pos_of_ne hqr]
        · by_contra hnc; linarith [hN.dist_lt_add_of_not_areCollinear hnc]
  · rintro (rfl | rfl | hpqr)
    · rw [hd.self, zero_add]
    · rw [hd.self, add_zero]
    · exact (metricBetween_iff.mp hpqr).2.2.2.2.symm

/-- Symmetry of `BirkhoffGeometry.ArePerpendicular` in any protractor geometry. -/
theorem IsProtractorGeometry.arePerpendicular_comm (hG : IsProtractorGeometry L d ang)
    {l₁ l₂ : Set P} : ArePerpendicular L ang l₁ l₂ ↔ ArePerpendicular L ang l₂ l₁ :=
  ⟨fun h ↦ h.symm hG.ang_comm, fun h ↦ h.symm hG.ang_comm⟩

/-- Perpendicular lines in any protractor geometry are distinct. -/
theorem IsProtractorGeometry.ne_of_arePerpendicular (hG : IsProtractorGeometry L d ang)
    {l₁ l₂ : Set P} (h : ArePerpendicular L ang l₁ l₂) : l₁ ≠ l₂ :=
  (hG.arePerpendicular_comm.mp h).ne.symm

/-- Any two perpendicular lines in an incidence geometry intersect in a unique point. -/
theorem IsIncidenceGeometry.existsUnique_mem_inter_of_arePerpendicular
    (hL : IsIncidenceGeometry L) {l₁ l₂ : Set P} (h : ArePerpendicular L ang l₁ l₂) :
    ∃! a : P, a ∈ l₁ ∩ l₂ := by
  obtain ⟨hl₁, hl₂, hne, a, ha, _, _, _, _, _⟩ := arePerpendicular_iff.mp h
  exact ⟨a, ha, fun x hx ↦ subsingleton_inter_of_mem_ne hL hl₁ hl₂ hne hx ha⟩

/-- **Universal Right-Angle Property of Perpendicular Lines**: in a protractor geometry, if
$l_1 \perp l_2$ and $a \in l_1 \cap l_2$, then $\mathrm{ang}(b, a, c) = \pi / 2$ for every
$b \in l_1 \setminus \{a\}$ and every $c \in l_2 \setminus \{a\}$. -/
theorem IsProtractorGeometry.ang_eq_pi_div_two_of_arePerpendicular
    (hG : IsProtractorGeometry L d ang) {l₁ l₂ : Set P} (hperp : ArePerpendicular L ang l₁ l₂)
    {a b c : P} (ha : a ∈ l₁ ∩ l₂) (hb : b ∈ l₁ \ {a}) (hc : c ∈ l₂ \ {a}) :
    ang b a c = Real.pi / 2 := by
  have hM := hG.isPaschGeometry.isMetricGeometry; have hL := hM.isIncidenceGeometry
  obtain ⟨hl₁, hl₂, hne, a₀, ha₀, b₀, hb₀, c₀, hc₀, hang₀⟩ := arePerpendicular_iff.mp hperp
  have ha_eq : a = a₀ := subsingleton_inter_of_mem_ne hL hl₁ hl₂ hne ha ha₀
  subst ha_eq
  have hang_b_c₀ : ang b a c₀ = Real.pi / 2 := by
    rcases mem_ray_or_metricBetween_of_mem_line_sdiff hM hl₁ ha.1 hb₀ hb with hray | hbtw
    · exact (hG.ang_eq_of_mem_metricRay (fun h ↦ hb₀.2 h.symm) (fun h ↦ hc₀.2 h.symm)
        hray (right_mem_metricRay_sdiff (fun h ↦ hc₀.2 h.symm))).symm.trans hang₀
    · have hnc : ¬ AreCollinear L a b c₀ := fun hcol ↦ by
        have hab : a ≠ b := fun h ↦ hb.2 h.symm
        have hc₀_l₁ : c₀ ∈ l₁ := (eq_lineThrough_of_mem hL hab hl₁ ha.1 hb.1).symm ▸
          (areCollinear_iff_mem_lineThrough hL hab c₀).mp hcol
        exact hc₀.2 (subsingleton_inter_of_mem_ne hL hl₁ hl₂ hne ⟨hc₀_l₁, hc₀.1⟩ ha)
      have hsupp := hG.ang_add_ang_eq_pi_of_metricBetween hbtw hnc
      rw [hG.ang_comm c₀ a b₀, hang₀] at hsupp; linarith
  rcases mem_ray_or_metricBetween_of_mem_line_sdiff hM hl₂ ha.2 hc₀ hc with hray | hbtw
  · exact (hG.ang_eq_of_mem_metricRay (fun h ↦ hb.2 h.symm) (fun h ↦ hc₀.2 h.symm)
      (right_mem_metricRay_sdiff (fun h ↦ hb.2 h.symm)) hray).symm.trans hang_b_c₀
  · have hnc : ¬ AreCollinear L a c b := fun hcol ↦ by
      have hac : a ≠ c := fun h ↦ hc.2 h.symm
      have hb_l₂ : b ∈ l₂ := (eq_lineThrough_of_mem hL hac hl₂ ha.2 hc.1).symm ▸
        (areCollinear_iff_mem_lineThrough hL hac b).mp hcol
      exact hb.2 (subsingleton_inter_of_mem_ne hL hl₁ hl₂ hne ⟨hb.1, hb_l₂⟩ ha)
    have hsupp := hG.ang_add_ang_eq_pi_of_metricBetween hbtw hnc
    rw [hG.ang_comm c a b, hang_b_c₀] at hsupp; linarith

/-- **Unique Erected Perpendicular**: in any protractor geometry, for every line $l \in L$ and
every point $p \in l$, there exists a unique line $m$ containing $p$ with $l \perp m$. -/
theorem IsProtractorGeometry.existsUnique_arePerpendicular_mem
    (hG : IsProtractorGeometry L d ang) {l : Set P} (hl : l ∈ L) {p : P} (hp : p ∈ l) :
    ∃! m : Set P, p ∈ m ∧ ArePerpendicular L ang l m := by
  have hP := hG.isPaschGeometry; have hM := hP.isMetricGeometry
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain ⟨b, hb⟩ := exists_mem_line_sdiff hM hl p
  have hpb : p ≠ b := fun h ↦ hb.2 h.symm
  have hl_eq : l = lineThrough L p b := eq_lineThrough_of_mem hL hpb hl hp hb.1
  obtain ⟨h, h', hh⟩ := hP.satisfiesPlaneSeparation (lineThrough L p b) (hl_eq ▸ hl)
  obtain ⟨hex, huniq_ray⟩ :=
    (hasProtractorRayLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.1).2.2.2 p b hpb h h' hh
  obtain ⟨c, hch, hang_c⟩ := hex (Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hc_not_l : c ∉ l := hl_eq ▸ hh.notMem_line_left hch
  have hpc : p ≠ c := fun heq ↦ hc_not_l (heq ▸ hp)
  have hm_mem : lineThrough L p c ∈ L := lineThrough_mem hL hpc
  have hne_lm : l ≠ lineThrough L p c := fun heq ↦ hc_not_l (heq ▸ mem_lineThrough_right L p c)
  have hperp_c : ArePerpendicular L ang l (lineThrough L p c) :=
    arePerpendicular_iff.mpr ⟨hl, hm_mem, hne_lm, p, ⟨hp, mem_lineThrough_left L p c⟩,
      b, hb, c, ⟨mem_lineThrough_right L p c, fun h ↦ hpc h.symm⟩, hang_c⟩
  refine ⟨lineThrough L p c, ⟨mem_lineThrough_left L p c, hperp_c⟩, fun m' ⟨hpm', hperp'⟩ ↦ ?_⟩
  have hm'_mem := hperp'.mem_right
  obtain ⟨x, hx⟩ := exists_mem_line_sdiff hM hm'_mem p
  have hpx : p ≠ x := fun h ↦ hx.2 h.symm
  have hx_not_l : x ∉ l := fun hxl ↦ hx.2
    (subsingleton_inter_of_mem_ne hL hl hm'_mem hperp'.ne ⟨hxl, hx.1⟩ ⟨hp, hpm'⟩)
  have hmem_ray {y : P} (hym' : y ∈ m' \ {p}) (hyh : y ∈ h) : m' = lineThrough L p c := by
    have hpy : p ≠ y := fun h ↦ hym'.2 h.symm
    have hang_y := hG.ang_eq_pi_div_two_of_arePerpendicular hperp' ⟨hp, hpm'⟩ hb hym'
    have hy_pc : y ∈ lineThrough L p c := metricRay_subset_of_mem hL hm_mem
      (mem_lineThrough_left L p c) (mem_lineThrough_right L p c) hpc
      ((huniq_ray y hyh c hch (hang_y.trans hang_c.symm)) ▸ right_mem_metricRay L d p y)
    exact (eq_lineThrough_of_mem hL hpy hm'_mem hpm' hym'.1).trans
      (eq_lineThrough_of_mem hL hpy hm_mem (mem_lineThrough_left L p c) hy_pc).symm
  rcases ((isHalfPlanePairFor_iff.mp hh).1.symm ▸ (hl_eq ▸ hx_not_l) : x ∈ h ∪ h') with hxh | hxh'
  · exact hmem_ray hx hxh
  · obtain ⟨x', hxp_x'⟩ := hM.exists_metricBetween_ext hpx.symm
    have hpx' : p ≠ x' := (metricBetween_iff.mp hxp_x').2.1
    have hl_px' : lineThrough L p x' = m' :=
      (lineThrough_eq_of_metricBetween_mid hL hxp_x').2.symm.trans
        (eq_lineThrough_of_mem hL hpx hm'_mem hpm' hx.1).symm
    have hopp := hP.oppositeSide_of_metricBetween (hl_eq ▸ hl) (hl_eq ▸ hp)
      (hl_eq ▸ hx_not_l) hxp_x'
    have hnss := (hP.oppositeSide_iff_not_sameSide (hl_eq ▸ hl) (hl_eq ▸ hx_not_l)
      (oppositeSide_iff.mp hopp).2.1).mp hopp
    rw [hh.sameSide_iff hd] at hnss
    have hx'_h : x' ∈ h :=
      ((isHalfPlanePairFor_iff.mp hh).1.symm ▸
        (oppositeSide_iff.mp hopp).2.1 : x' ∈ h ∪ h').resolve_right
        fun hx'_h' ↦ hnss (Or.inr ⟨hxh', hx'_h'⟩)
    exact hmem_ray ⟨hl_px' ▸ mem_lineThrough_right L p x', fun h ↦ hpx' h.symm⟩ hx'_h

/-- **Unique Dropped Perpendicular**: in any neutral geometry, for every line $l \in L$ and every
external point $p \notin l$, there exists a unique line $m$ containing $p$ with $m \perp l$. -/
theorem IsNeutralGeometry.existsUnique_arePerpendicular_notMem
    (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L) {p : P} (hp : p ∉ l) :
    ∃! m : Set P, p ∈ m ∧ ArePerpendicular L ang m l := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  obtain ⟨a, ha⟩ := hL.nonempty_of_mem hl; obtain ⟨b, hb⟩ := exists_mem_line_sdiff hM hl a
  have hab : a ≠ b := fun h ↦ hb.2 h.symm
  have hl_eq : l = lineThrough L a b := eq_lineThrough_of_mem hL hab hl ha hb.1
  have hnc_abp : ¬ AreCollinear L a b p := fun hcol ↦
    hp (hl_eq ▸ (areCollinear_iff_mem_lineThrough hL hab p).mp hcol)
  have hap : a ≠ p := ne₁₃_of_not_areCollinear hL hnc_abp
  obtain ⟨h₁, h₂, hh, hph₁⟩ := choose_halfPlane_of_notMem hP (hl_eq ▸ hl) (hl_eq ▸ hp)
  have hh_symm := hh.symm hd
  obtain ⟨hex, _⟩ :=
    (hasProtractorRayLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.1).2.2.2 a b hab h₂ h₁ hh_symm
  obtain ⟨x, hxh₂, hang_x⟩ := hex (ang b a p)
    ⟨hG.ang_pos_of_not_areCollinear hnc_abp, hG.ang_lt_pi_of_not_areCollinear hnc_abp⟩
  have hx_not_l : x ∉ lineThrough L a b := hh_symm.notMem_line_left hxh₂
  have hax : a ≠ x := fun h ↦ hx_not_l (h ▸ mem_lineThrough_left L a b)
  obtain ⟨p', ⟨hp'_ray, hdap'⟩, _⟩ := hM.existsUnique_mem_metricRay_dist_eq hax (hd.nonneg a p)
  have hap' : a ≠ p' := fun h ↦ ne_of_gt (hd.pos_of_ne hap) (hdap' ▸ h ▸ hd.self a)
  have hp'_sdiff : p' ∈ metricRay L d a x \ {a} := ⟨hp'_ray, fun h ↦ hap' h.symm⟩
  have hss_xp' := hP.sameSide_of_mem_metricRay (hl_eq ▸ hl) (mem_lineThrough_left L a b)
    hx_not_l hp'_sdiff
  have hp'_h₂ : p' ∈ h₂ := mem_halfPlane_of_sameSide hh_symm hd hxh₂ hss_xp'
  have hang_bap' : ang b a p' = ang b a p :=
    (hG.ang_eq_of_mem_metricRay hab hax (right_mem_metricRay_sdiff hab) hp'_sdiff).symm.trans hang_x
  obtain ⟨q, hqp_seg, hql_ab⟩ :=
    (isHalfPlanePairFor_iff_openMetricSegment.mp hh).2.2.2.2 p hph₁ p' hp'_h₂
  have hpqp' : MetricBetween L d p q p' := mem_openMetricSegment_iff.mp hqp_seg
  have hql : q ∈ l := hl_eq.symm ▸ hql_ab
  have hpq : p ≠ q := fun h ↦ hp (h ▸ hql)
  have hm_mem : lineThrough L p q ∈ L := lineThrough_mem hL hpq
  have hne_ml : lineThrough L p q ≠ l := fun heq ↦ hp (heq ▸ mem_lineThrough_left L p q)
  have hperp_pq : ArePerpendicular L ang (lineThrough L p q) l := by
    by_cases hqa : q = a
    · subst hqa
      have hnc_qpb : ¬ AreCollinear L q p b := fun hcol ↦
        hb.2 (subsingleton_inter_of_mem_ne hL hm_mem hl hne_ml
          ⟨lineThrough_comm L p q ▸ (areCollinear_iff_mem_lineThrough hL hpq.symm b).mp hcol, hb.1⟩
          ⟨mem_lineThrough_right L p q, hql⟩)
      have hsupp := hG.ang_add_ang_eq_pi_of_metricBetween hpqp' hnc_qpb
      rw [hG.ang_comm p q b, hang_bap'] at hsupp
      exact arePerpendicular_iff.mpr ⟨hm_mem, hl, hne_ml, q, ⟨mem_lineThrough_right L p q, hql⟩,
        p, ⟨mem_lineThrough_left L p q, hpq⟩, b, hb, by rw [hG.ang_comm p q b]; linarith⟩
    · have haq : a ≠ q := Ne.symm hqa
      have hnc_aqp : ¬ AreCollinear L a q p := fun hcol ↦
        hp ((eq_lineThrough_of_mem hL haq hl ha hql).symm ▸
          (areCollinear_iff_mem_lineThrough hL haq p).mp hcol)
      have hnc_aqp' : ¬ AreCollinear L a q p' := fun hcol ↦
        hh_symm.notMem_line_left hp'_h₂ (hl_eq ▸
          (eq_lineThrough_of_mem hL haq hl ha hql).symm ▸
            (areCollinear_iff_mem_lineThrough hL haq p').mp hcol)
      have hang_qap : ang q a p = ang q a p' := by
        rcases mem_ray_or_metricBetween_of_mem_line_sdiff hM hl ha hb ⟨hql, hqa⟩ with hray | hbtw
        · rw [← hG.ang_eq_of_mem_metricRay hab hap hray (right_mem_metricRay_sdiff hap),
            ← hG.ang_eq_of_mem_metricRay hab hap' hray (right_mem_metricRay_sdiff hap'), hang_bap']
        · have hs₁ := hG.ang_add_ang_eq_pi_of_metricBetween hbtw hnc_aqp
          have hs₂ := hG.ang_add_ang_eq_pi_of_metricBetween hbtw hnc_aqp'
          rw [hG.ang_comm p a b] at hs₁; rw [hG.ang_comm p' a b, hang_bap'] at hs₂; linarith
      have hcong := hN.areCongruentTriangles_of_sas hnc_aqp hnc_aqp' rfl hang_qap hdap'.symm
      have hang_aqp_eq := (areCongruentTriangles_iff.mp hcong).2.2.2.2.2.2.1
      have hsupp := hG.ang_add_ang_eq_pi_of_metricBetween hpqp' (fun h ↦ hnc_aqp h.rot.rot)
      rw [hG.ang_comm p q a, hang_aqp_eq] at hsupp
      exact arePerpendicular_iff.mpr ⟨hm_mem, hl, hne_ml, q, ⟨mem_lineThrough_right L p q, hql⟩,
        p, ⟨mem_lineThrough_left L p q, hpq⟩, a, ⟨ha, haq⟩,
        by rw [hG.ang_comm p q a]; linarith⟩
  refine ⟨lineThrough L p q, ⟨mem_lineThrough_left L p q, hperp_pq⟩, fun m' ⟨hpm', hperp'⟩ ↦ ?_⟩
  obtain ⟨q', ⟨hq'_m', hq'_l⟩, _⟩ := hL.existsUnique_mem_inter_of_arePerpendicular hperp'
  have hpq' : p ≠ q' := fun h ↦ hp (h ▸ hq'_l)
  have hm'_eq : m' = lineThrough L p q' := eq_lineThrough_of_mem hL hpq' hperp'.mem_left hpm' hq'_m'
  by_cases hqq' : q' = q
  · exact hm'_eq.trans (hqq' ▸ rfl)
  · exfalso
    have hnc_pqq' : ¬ AreCollinear L p q' q := fun hcol ↦
      hp ((eq_lineThrough_of_mem hL hqq' hl hq'_l hql).symm ▸
        (areCollinear_iff_mem_lineThrough hL hqq' p).mp hcol.rot)
    linarith [hN.ang_add_ang_lt_pi hnc_pqq',
      hG.ang_eq_pi_div_two_of_arePerpendicular hperp' ⟨hq'_m', hq'_l⟩ ⟨hpm', hpq'⟩
        ⟨hql, Ne.symm hqq'⟩,
      hG.ang_eq_pi_div_two_of_arePerpendicular hperp_pq ⟨mem_lineThrough_right L p q, hql⟩
        ⟨mem_lineThrough_left L p q, hpq⟩ ⟨hq'_l, hqq'⟩]

/-- **Existence and Uniqueness of Orthogonal Foot**: in any neutral geometry, every point $p \in P$
admits a unique orthogonal foot $q$ on any line $l \in L$. -/
theorem IsNeutralGeometry.existsUnique_isPerpFoot (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) (p : P) : ∃! q : P, IsPerpFoot L ang p l q := by
  have hL := (isNeutralGeometry_iff.mp hN).1.isPaschGeometry.isMetricGeometry.isIncidenceGeometry
  by_cases hp : p ∈ l
  · refine ⟨p, isPerpFoot_iff.mpr ⟨hl, hp, Or.inl rfl⟩, fun q hq ↦ ?_⟩
    rcases (isPerpFoot_iff.mp hq).2 with ⟨hql, rfl | ⟨hpq, hperp⟩⟩
    · rfl
    · exact False.elim (hperp.ne (eq_lineThrough_of_mem hL hpq hl hp hql).symm)
  · obtain ⟨m, ⟨hpm, hperp⟩, huniq_m⟩ := hN.existsUnique_arePerpendicular_notMem hl hp
    obtain ⟨q, ⟨hqm, hql⟩, huniq_q⟩ := hL.existsUnique_mem_inter_of_arePerpendicular hperp
    have hpq : p ≠ q := fun h ↦ hp (h ▸ hql)
    have hm_eq : m = lineThrough L p q := eq_lineThrough_of_mem hL hpq hperp.mem_left hpm hqm
    refine ⟨q, isPerpFoot_iff.mpr ⟨hl, hql, Or.inr ⟨hpq, hm_eq ▸ hperp⟩⟩, fun q' hq' ↦ ?_⟩
    rcases (isPerpFoot_iff.mp hq').2 with ⟨hq'l, rfl | ⟨_, hperp'⟩⟩
    · exact False.elim (hp hq'l)
    · have hm'_eq := huniq_m (lineThrough L p q') ⟨mem_lineThrough_left L p q', hperp'⟩
      exact huniq_q q' ⟨hm'_eq ▸ mem_lineThrough_right L p q', hq'l⟩

/-- The canonical orthogonal foot of $p \in P$ on $l \in L$ in a neutral geometry. -/
noncomputable def IsNeutralGeometry.perpFoot (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) (p : P) : P :=
  (hN.existsUnique_isPerpFoot hl p).choose

/-- Definitional unfolding of `BirkhoffGeometry.IsNeutralGeometry.perpFoot`. -/
lemma IsNeutralGeometry.perpFoot_def (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L)
    (p : P) : hN.perpFoot hl p = (hN.existsUnique_isPerpFoot hl p).choose := rfl

/-- `hN.perpFoot hl p` satisfies `BirkhoffGeometry.IsPerpFoot`. -/
theorem IsNeutralGeometry.perpFoot_spec (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L)
    (p : P) : IsPerpFoot L ang p l (hN.perpFoot hl p) :=
  (hN.existsUnique_isPerpFoot hl p).choose_spec.1

/-- Uniqueness of `hN.perpFoot hl p`: any orthogonal foot of $p$ on $l$ equals
`hN.perpFoot hl p`. -/
theorem IsNeutralGeometry.perpFoot_unique (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L)
    {p q : P} (hq : IsPerpFoot L ang p l q) : q = hN.perpFoot hl p :=
  (hN.existsUnique_isPerpFoot hl p).choose_spec.2 q hq

/-- The orthogonal foot `hN.perpFoot hl p` always belongs to $l$. -/
@[simp] theorem IsNeutralGeometry.perpFoot_mem (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) (p : P) : hN.perpFoot hl p ∈ l :=
  (hN.perpFoot_spec hl p).mem

/-- The orthogonal foot `hN.perpFoot hl p` equals $p$ if and only if $p \in l$. -/
@[simp] theorem IsNeutralGeometry.perpFoot_eq_self_iff (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) {p : P} : hN.perpFoot hl p = p ↔ p ∈ l :=
  ⟨fun h ↦ h ▸ hN.perpFoot_mem hl p,
    fun hp ↦ (hN.perpFoot_unique hl (isPerpFoot_iff.mpr ⟨hl, hp, Or.inl rfl⟩)).symm⟩

/-- For $p \notin l$, the line joining $p$ to `hN.perpFoot hl p` is perpendicular to $l$. -/
theorem IsNeutralGeometry.arePerpendicular_lineThrough_perpFoot (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) {p : P} (hp : p ∉ l) :
    ArePerpendicular L ang (lineThrough L p (hN.perpFoot hl p)) l := by
  rcases (isPerpFoot_iff.mp (hN.perpFoot_spec hl p)).2.2 with heq | ⟨_, hperp⟩
  · exact False.elim (hp (heq ▸ hN.perpFoot_mem hl p))
  · exact hperp

/-- **Orthogonal Foot Distance Minimization**: if $p \notin l$ and $\overleftrightarrow{pq} \perp l$
at $q \in l$, then $d(p, q) < d(p, x)$ for every $x \in l \setminus \{q\}$. -/
theorem IsNeutralGeometry.dist_lt_of_arePerpendicular (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) {p q x : P} (hp : p ∉ l) (hq : q ∈ l) (hx : x ∈ l) (hqx : q ≠ x)
    (hperp : ArePerpendicular L ang (lineThrough L p q) l) : d p q < d p x := by
  have hG := (isNeutralGeometry_iff.mp hN).1
  have hL := hG.isPaschGeometry.isMetricGeometry.isIncidenceGeometry
  have hpq : p ≠ q := fun h ↦ hp (h ▸ hq)
  have hnc_pqx : ¬ AreCollinear L p q x := fun hcol ↦
    hp ((eq_lineThrough_of_mem hL hqx hl hq hx).symm ▸
      (areCollinear_iff_mem_lineThrough hL hqx p).mp hcol.rot)
  have hr := hG.ang_eq_pi_div_two_of_arePerpendicular hperp
    ⟨mem_lineThrough_right L p q, hq⟩ ⟨mem_lineThrough_left L p q, hpq⟩ ⟨hx, hqx.symm⟩
  exact (hN.dist_lt_dist_iff_ang_lt_ang (fun h ↦ hnc_pqx h.perm₂₃)).mpr
    (by linarith [hN.ang_add_ang_lt_pi hnc_pqx])

/-- For $p \notin l$, `hN.perpFoot hl p` strictly minimizes distance from $p$ to points of $l$. -/
theorem IsNeutralGeometry.dist_perpFoot_lt (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) {p x : P} (hp : p ∉ l) (hx : x ∈ l) (hne : hN.perpFoot hl p ≠ x) :
    d p (hN.perpFoot hl p) < d p x :=
  hN.dist_lt_of_arePerpendicular hl hp (hN.perpFoot_mem hl p) hx hne
    (hN.arePerpendicular_lineThrough_perpFoot hl hp)

/-- **Hypotenuse-Leg (HL) Congruence**: in any neutral geometry, non-collinear right triangles
$\triangle abc$ and $\triangle a'b'c'$ with right angles at $b$ and $b'$, equal hypotenuses
$d(a, c) = d(a', c')$, and equal legs $d(a, b) = d(a', b')$ are congruent. -/
theorem IsNeutralGeometry.areCongruentTriangles_of_hl (hN : IsNeutralGeometry L d ang)
    {a b c a' b' c' : P} (hnc : ¬ AreCollinear L a b c) (hnc' : ¬ AreCollinear L a' b' c')
    (hb : ang a b c = Real.pi / 2) (hb' : ang a' b' c' = Real.pi / 2)
    (hdac : d a c = d a' c') (hdab : d a b = d a' b') :
    AreCongruentTriangles L d ang a b c a' b' c' := by
  have hG := (isNeutralGeometry_iff.mp hN).1
  have hM := hG.isPaschGeometry.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have hbc := ne₂₃_of_not_areCollinear hL hnc
  obtain ⟨c'', hcbc'', hdbc''⟩ := exists_metricBetween_dist_eq hM hbc.symm
    (hd.pos_of_ne (ne₂₃_of_not_areCollinear hL hnc'))
  obtain ⟨_, hbc'', hcc'', _, _⟩ := metricBetween_iff.mp hcbc''
  obtain ⟨hl_cb_cc'', hl_bc''_cc''⟩ := lineThrough_eq_of_metricBetween hL hcbc''
  have hnc_bac'' := not_areCollinear_of_lineThrough_eq hL (fun h ↦ hnc h.perm₁₂) hbc''
    (hl_bc''_cc''.trans (hl_cb_cc''.symm.trans (lineThrough_comm L c b)))
  have hsupp := hG.ang_add_ang_eq_pi_of_metricBetween hcbc'' (fun h ↦ hnc h.rot.rot)
  have hang_abc'' : ang a b c'' = ang a' b' c' := by
    rw [hG.ang_comm c b a, hb] at hsupp; linarith
  have hcong₁ := hN.areCongruentTriangles_of_sas hnc_bac'' (fun h ↦ hnc' h.perm₁₂)
    (by rw [hd.comm b a, hd.comm b' a', hdab]) hang_abc'' hdbc''
  have hnc_acc'' : ¬ AreCollinear L a c c'' := fun hcol ↦
    hnc ((areCollinear_iff_mem_lineThrough hL hbc a).mpr
      (lineThrough_comm L c b ▸ hl_cb_cc''.symm ▸
        (areCollinear_iff_mem_lineThrough hL hcc'' a).mp hcol.rot)).rot.rot
  have hiso := (hN.dist_eq_iff_ang_eq hnc_acc'').mp
    ((areCongruentTriangles_iff.mp hcong₁).2.2.2.1.trans hdac.symm).symm
  have hang_acb : ang a c b = ang a' c' b' := by
    rw [ang_eq_of_metricBetween_mid hG (ne₁₃_of_not_areCollinear hL hnc).symm hcbc'', hiso,
      ← ang_eq_of_metricBetween_mid hG (ne₁₃_of_not_areCollinear hL hnc_acc'').symm
        (hcbc''.symm hd), hG.ang_comm a c'' b,
      (areCongruentTriangles_iff.mp hcong₁).2.2.2.2.2.2.2, hG.ang_comm b' c' a']
  exact (hN.areCongruentTriangles_of_aas (fun h ↦ hnc h.perm₁₂) (fun h ↦ hnc' h.perm₁₂)
    (hb.trans hb'.symm) (by rw [hG.ang_comm b c a, hang_acb, hG.ang_comm a' c' b'])
    (by rw [hd.comm b a, hd.comm b' a', hdab])).perm₁₂ hd hG.ang_comm

/-- **Alternate Interior Angles Theorem**: if $l_1, l_2 \in L$, $p \in l_1$, $q \in l_2$ with
$p \neq q$, and $a \in l_1 \setminus \{p\}$, $b \in l_2 \setminus \{q\}$ lie on opposite sides of
$\overleftrightarrow{pq}$ with $\mathrm{ang}(a, p, q) = \mathrm{ang}(b, q, p)$, then $l_1$ and
$l_2$ are disjointly parallel. -/
theorem IsNeutralGeometry.areDisjointParallel_of_alternateInterior_eq
    (hN : IsNeutralGeometry L d ang) {l₁ l₂ : Set P} (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L)
    {p q a b : P} (hp : p ∈ l₁) (hq : q ∈ l₂) (hpq : p ≠ q)
    (ha : a ∈ l₁ \ {p}) (hb : b ∈ l₂ \ {q})
    (hopp : OppositeSide L d (lineThrough L p q) a b) (hang : ang a p q = ang b q p) :
    AreDisjointParallel L l₁ l₂ := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  obtain ⟨ha_not_pq, hb_not_pq, _⟩ := oppositeSide_iff.mp hopp
  have hlt : lineThrough L p q ∈ L := lineThrough_mem hL hpq
  have hne_l₁t : l₁ ≠ lineThrough L p q := fun heq ↦ ha_not_pq (heq ▸ ha.1)
  have hne_l₂t : l₂ ≠ lineThrough L p q := fun heq ↦ hb_not_pq (heq ▸ hb.1)
  have hne : l₁ ≠ l₂ := fun heq ↦
    ha_not_pq ((eq_lineThrough_of_mem hL hpq hl₁ hp (heq ▸ hq)) ▸ ha.1)
  refine areDisjointParallel_iff.mpr ⟨hl₁, hl₂, hne, Set.disjoint_left.mpr fun r hr₁ hr₂ ↦ ?_⟩
  have hrp : r ≠ p := fun h ↦ hpq (subsingleton_inter_of_mem_ne hL hl₂ hlt hne_l₂t
    ⟨h ▸ hr₂, mem_lineThrough_left L p q⟩ ⟨hq, mem_lineThrough_right L p q⟩)
  have hrq : r ≠ q := fun h ↦ hpq (subsingleton_inter_of_mem_ne hL hl₁ hlt hne_l₁t
    ⟨hp, mem_lineThrough_left L p q⟩ ⟨h ▸ hr₁, mem_lineThrough_right L p q⟩)
  have hr_not_pq : r ∉ lineThrough L p q := fun hr_pq ↦
    hrp (subsingleton_inter_of_mem_ne hL hl₁ hlt hne_l₁t ⟨hr₁, hr_pq⟩
      ⟨hp, mem_lineThrough_left L p q⟩)
  have hnc_rpq : ¬ AreCollinear L r p q := fun hcol ↦
    hr_not_pq ((areCollinear_iff_mem_lineThrough hL hpq r).mp hcol.rot)
  rcases mem_ray_or_metricBetween_of_mem_line_sdiff hM hl₁ hp ha ⟨hr₁, hrp⟩ with hray₁ | hbtw₁
  · have hss_ar := hP.sameSide_of_mem_metricRay hlt (mem_lineThrough_left L p q) ha_not_pq hray₁
    rcases mem_ray_or_metricBetween_of_mem_line_sdiff hM hl₂ hq hb ⟨hr₂, hrq⟩ with hray₂ | hbtw₂
    · have hss_br := hP.sameSide_of_mem_metricRay hlt (mem_lineThrough_right L p q) hb_not_pq hray₂
      exact (hP.oppositeSide_iff_not_sameSide hlt ha_not_pq hb_not_pq).mp hopp
        (hP.sameSide_trans hlt hss_ar (hss_br.symm hd))
    · have hang_rpq : ang r p q = ang a p q :=
        (hG.ang_eq_of_mem_metricRay (fun h ↦ ha.2 h.symm) hpq hray₁
          (right_mem_metricRay_sdiff hpq)).symm
      have hlt_ext := hN.ang_lt_exterior_left (fun h ↦ hnc_rpq h.perm₁₂) hbtw₂
      rw [hG.ang_comm p q b, ← hang, ← hang_rpq] at hlt_ext
      exact lt_irrefl _ hlt_ext
  · have hopp_ar := (hP.oppositeSide_of_metricBetween hlt (mem_lineThrough_left L p q)
      ha_not_pq (hbtw₁.symm hd))
    rcases mem_ray_or_metricBetween_of_mem_line_sdiff hM hl₂ hq hb ⟨hr₂, hrq⟩ with hray₂ | hbtw₂
    · have hang_rqp : ang r q p = ang b q p :=
        (hG.ang_eq_of_mem_metricRay (fun h ↦ hb.2 h.symm) hpq.symm hray₂
          (right_mem_metricRay_sdiff hpq.symm)).symm
      have hlt_ext := hN.ang_lt_exterior_left (fun h ↦ hnc_rpq h.rot) hbtw₁
      rw [hG.ang_comm q p a, hang, ← hang_rqp] at hlt_ext
      exact lt_irrefl _ hlt_ext
    · have hopp_br := hP.oppositeSide_of_metricBetween hlt (mem_lineThrough_right L p q)
        hb_not_pq (hbtw₂.symm hd)
      exact (hP.oppositeSide_iff_not_sameSide hlt ha_not_pq hb_not_pq).mp hopp
        (hP.sameSide_of_oppositeSide_of_oppositeSide hlt hopp_ar (hopp_br.symm hd))

/-- **Common Perpendiculars Theorem**: in any neutral geometry, any two distinct lines
$l_1 \neq l_2$ both perpendicular to a common line $t$ are disjointly parallel. -/
theorem IsNeutralGeometry.areDisjointParallel_of_arePerpendicular
    (hN : IsNeutralGeometry L d ang) {l₁ l₂ t : Set P} (hne : l₁ ≠ l₂)
    (h₁ : ArePerpendicular L ang l₁ t) (h₂ : ArePerpendicular L ang l₂ t) :
    AreDisjointParallel L l₁ l₂ := by
  have hG := (isNeutralGeometry_iff.mp hN).1
  refine areDisjointParallel_iff.mpr
    ⟨h₁.mem_left, h₂.mem_left, hne, Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_⟩
  by_cases hpt : p ∈ t
  · exact (hG.existsUnique_arePerpendicular_mem h₁.mem_right hpt).unique
      ⟨hp₁, h₁.symm hG.ang_comm⟩ ⟨hp₂, h₂.symm hG.ang_comm⟩
  · exact (hN.existsUnique_arePerpendicular_notMem h₁.mem_right hpt).unique ⟨hp₁, h₁⟩ ⟨hp₂, h₂⟩

/-- **Universal Existence of Disjoint Parallels**: in any neutral geometry, for every line
$l \in L$ and every external point $p \notin l$, there exists a line $m$ containing $p$ that is
disjointly parallel to $l$. -/
theorem IsNeutralGeometry.exists_areDisjointParallel_mem (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) {p : P} (hp : p ∉ l) :
    ∃ m : Set P, p ∈ m ∧ AreDisjointParallel L l m := by
  have hG := (isNeutralGeometry_iff.mp hN).1
  have hperp_tl := hN.arePerpendicular_lineThrough_perpFoot hl hp
  obtain ⟨m, ⟨hpm, hperp_tm⟩, _⟩ := hG.existsUnique_arePerpendicular_mem hperp_tl.mem_left
    (mem_lineThrough_left L p (hN.perpFoot hl p))
  exact ⟨m, hpm, hN.areDisjointParallel_of_arePerpendicular (fun heq ↦ hp (heq ▸ hpm))
    (hperp_tl.symm hG.ang_comm) (hperp_tm.symm hG.ang_comm)⟩
end CoreTheorems

section EuclideanWitnesses
private lemma yAxis_mem_euclideanPlaneLines : {p : ℝ × ℝ | p.1 = 0} ∈ euclideanPlaneLines := by
  refine ⟨(0, 0), (0, 1), by simp, Set.ext fun ⟨x, y⟩ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk,
    zero_add, Prod.mk.injEq]
  exact ⟨fun hx ↦ ⟨y, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩

/-- Orthogonal vectors $(p - a)$ and $(q - a)$ in $\mathbb{R}^2$ form a Euclidean angle of
$\pi / 2$ at $a$. -/
lemma euclideanPlaneAngle_eq_pi_div_two_of_inner_zero (p a q : ℝ × ℝ)
    (h : (p.1 - a.1) * (q.1 - a.1) + (p.2 - a.2) * (q.2 - a.2) = 0) :
    euclideanPlaneAngle p a q = Real.pi / 2 := by
  rw [euclideanPlaneAngle_apply, EuclideanGeometry.angle,
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp]
  simp only [vsub_eq_sub, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
    RCLike.inner_apply, conj_trivial]; linarith

/-- Positive witness for `BirkhoffGeometry.ArePerpendicular` on the Euclidean plane: the $x$-axis
and $y$-axis are perpendicular. -/
theorem arePerpendicular_euclideanPlane_witness :
    ArePerpendicular euclideanPlaneLines euclideanPlaneAngle
      {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.1 = 0} := by
  refine arePerpendicular_iff.mpr ⟨xAxis_mem_euclideanPlaneLines, yAxis_mem_euclideanPlaneLines,
    fun heq ↦ ?_, (0, 0), ⟨rfl, rfl⟩, (1, 0), ⟨rfl, by simp⟩, (0, 1), ⟨rfl, by simp⟩,
    euclideanPlaneAngle_eq_pi_div_two_of_inner_zero _ _ _ (by norm_num)⟩
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 = 0} := heq ▸ rfl
  norm_num [Set.mem_ofPred_eq] at hmem

/-- Negative witness for `BirkhoffGeometry.ArePerpendicular` on the Euclidean plane: two disjoint
horizontal lines are not perpendicular. -/
theorem not_arePerpendicular_euclideanPlane_witness :
    ¬ ArePerpendicular euclideanPlaneLines euclideanPlaneAngle
      {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.2 = 1} := by
  rintro ⟨_, _, _, a, ⟨ha₀, ha₁⟩, _, _, _, _, _⟩
  simp only [Set.mem_ofPred_eq] at ha₀ ha₁; linarith

/-- Positive witness for `BirkhoffGeometry.IsPerpFoot` on the Euclidean plane: the origin $(0, 0)$
is the orthogonal foot of $(0, 1)$ on the $x$-axis. -/
theorem isPerpFoot_euclideanPlane_witness :
    IsPerpFoot euclideanPlaneLines euclideanPlaneAngle (0, 1) {p : ℝ × ℝ | p.2 = 0} (0, 0) := by
  have hy_eq : lineThrough euclideanPlaneLines (0, 1) (0, 0) = {p : ℝ × ℝ | p.1 = 0} :=
    (eq_lineThrough_of_mem isIncidenceGeometry_euclideanPlaneLines (by simp)
      yAxis_mem_euclideanPlaneLines rfl rfl).symm
  exact isPerpFoot_iff.mpr ⟨xAxis_mem_euclideanPlaneLines, rfl,
    Or.inr ⟨by simp, hy_eq ▸ (arePerpendicular_euclideanPlane_witness.symm
      isProtractorGeometry_euclideanPlane.ang_comm)⟩⟩

/-- Negative witness for `BirkhoffGeometry.IsPerpFoot` on the Euclidean plane: $(1, 0)$ is not an
orthogonal foot of $(0, 1)$ on the $x$-axis. -/
theorem not_isPerpFoot_euclideanPlane_witness :
    ¬ IsPerpFoot euclideanPlaneLines euclideanPlaneAngle (0, 1) {p : ℝ × ℝ | p.2 = 0} (1, 0) := by
  intro hfoot
  have heq := (isNeutralGeometry_euclideanPlane.existsUnique_isPerpFoot
    xAxis_mem_euclideanPlaneLines (0, 1)).unique hfoot isPerpFoot_euclideanPlane_witness
  have h1 := congrArg Prod.fst heq; norm_num at h1
end EuclideanWitnesses

end BirkhoffGeometry
