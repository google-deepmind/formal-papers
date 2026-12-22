module

public import PaperLib.Geometry.Incidence.NeutralGeometry.Defs

/-!
# Plane Separation, Pasch's Axiom, and Angle Interiors in Metric Geometries

This module develops the Plane Separation Axiom (PSA), Pasch geometries, Pasch's Axiom, same-side
relations, and angle interiors on top of `PaperLib.Geometry.Incidence.NeutralGeometry.Defs`,
proves the unconditional equivalence between PSA and Pasch's Axiom in any metric geometry,
establishes bijective pullback invariance, and provides Euclidean plane witnesses and separating
counterexamples.

## Main declarations

- `BirkhoffGeometry.IsHalfPlanePairFor`, `BirkhoffGeometry.SatisfiesPlaneSeparation`,
  `BirkhoffGeometry.IsPaschGeometry`, `BirkhoffGeometry.SatisfiesPaschAxiom`,
  `BirkhoffGeometry.SameSide`, `BirkhoffGeometry.angleInterior`: half-plane pairs, Plane Separation
  Axiom, Pasch geometry, Pasch's Axiom, same-side relation, and angle interiors.
- `BirkhoffGeometry.IsHalfPlanePairFor.nonempty_left`,
  `BirkhoffGeometry.IsHalfPlanePairFor.nonempty_right`,
  `BirkhoffGeometry.IsHalfPlanePairFor.pair_eq`,
  `BirkhoffGeometry.SatisfiesPlaneSeparation.satisfiesPaschAxiom`,
  `BirkhoffGeometry.IsMetricGeometry.satisfiesPlaneSeparation_iff_satisfiesPaschAxiom`,
  `BirkhoffGeometry.IsPaschGeometry.pasch_metricSegment`: half-plane nonemptiness and uniqueness,
  the implication and equivalence between PSA and Pasch's Axiom, and closed-segment Pasch.
- `BirkhoffGeometry.isHalfPlanePairFor_comap`,
  `BirkhoffGeometry.satisfiesPlaneSeparation_comapLines`,
  `BirkhoffGeometry.isPaschGeometry_comapLines`, `BirkhoffGeometry.satisfiesPaschAxiom_comapLines`,
  `BirkhoffGeometry.sameSide_comap`, `BirkhoffGeometry.angleInterior_comap`: bijective pullback
  invariance of half-planes, Pasch geometries, Pasch's Axiom, same-side relations, and angle
  interiors.
- `BirkhoffGeometry.planeCross`, `BirkhoffGeometry.isPaschGeometry_euclideanPlane`,
  `BirkhoffGeometry.not_satisfiesPaschAxiom_boundedEuclideanPlaneDist`: Euclidean half-plane and
  Pasch witnesses together with bounded-metric counterexamples.
-/

@[expose] public section

namespace BirkhoffGeometry

section HalfPlaneAxioms

variable {P : Type*}

/-- In a metric geometry, any pair of distinct points $a \neq b$ can be extended to a point $c$
with $b$ metrically between $a$ and $c$. -/
lemma IsMetricGeometry.exists_metricBetween_ext {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) {a b : P} (hab : a ≠ b) : ∃ c : P, MetricBetween L d a b c := by
  have hl := lineThrough_mem hM.isIncidenceGeometry hab
  have ha := mem_lineThrough_left L a b; have hb := mem_lineThrough_right L a b
  obtain ⟨f, hf⟩ := hM.hasRulerPostulate _ hl
  obtain ⟨c, hc⟩ := hf.surjective (2 * f ⟨b, hb⟩ - f ⟨a, ha⟩)
  have hfab : f ⟨a, ha⟩ ≠ f ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val (hf.injective h))
  refine ⟨c.val, (metricBetween_iff_ruler hl ha hb c.property hf).mpr ?_⟩
  exact (lt_or_gt_of_ne hfab).imp (fun hlt ↦ ⟨hlt, by linarith⟩) fun hgt ↦ ⟨by linarith, hgt⟩

/-- In a metric geometry, if $b$ lies metrically between $a$ and $c$, then the open segment
$(a, b)$ is contained in $(a, c)$. -/
lemma IsMetricGeometry.openMetricSegment_subset_left {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) {a b c : P} (hb : MetricBetween L d a b c) :
    openMetricSegment L d a b ⊆ openMetricSegment L d a c := by
  have hl := lineThrough_mem hM.isIncidenceGeometry hb.2.2.1
  have ha := mem_lineThrough_left L a c; have hc := mem_lineThrough_right L a c
  have hbl : b ∈ lineThrough L a c :=
    (areCollinear_iff_mem_lineThrough hM.isIncidenceGeometry hb.2.2.1 b).mp hb.2.2.2.1.perm₂₃
  obtain ⟨f, hf⟩ := hM.hasRulerPostulate _ hl
  have hbord := (metricBetween_iff_ruler hl ha hbl hc hf).mp hb
  intro p hp
  have hpl : p ∈ lineThrough L a c := metricSegment_subset_of_mem hM.isIncidenceGeometry hl ha hbl
    (openMetricSegment_subset_metricSegment a b hp)
  have hpord := (metricBetween_iff_ruler hl ha hpl hbl hf).mp hp
  apply (metricBetween_iff_ruler hl ha hpl hc hf).mpr
  rcases hbord with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> rcases hpord with ⟨h3, h4⟩ | ⟨h4, h3⟩
  · exact Or.inl ⟨h3, h4.trans h2⟩
  · linarith
  · linarith
  · exact Or.inr ⟨h2.trans h4, h3⟩

/-- Subsets $h_1, h_2 \subseteq P$ form a *half-plane pair* determined by $l \subseteq P$ with
respect to $(L, d)$ if $h_1 \cup h_2 = P \setminus l$, $h_1$ and $h_2$ are disjoint and metrically
convex, and every closed segment joining $a \in h_1$ to $b \in h_2$ meets $l$. -/
def IsHalfPlanePairFor (L : Set (Set P)) (d : P → P → ℝ) (l h₁ h₂ : Set P) : Prop :=
  h₁ ∪ h₂ = lᶜ ∧ Disjoint h₁ h₂ ∧ IsMetricConvex L d h₁ ∧ IsMetricConvex L d h₂ ∧
    ∀ a ∈ h₁, ∀ b ∈ h₂, (metricSegment L d a b ∩ l).Nonempty

lemma isHalfPlanePairFor_def (L : Set (Set P)) (d : P → P → ℝ) (l h₁ h₂ : Set P) :
    IsHalfPlanePairFor L d l h₁ h₂ =
      (h₁ ∪ h₂ = lᶜ ∧ Disjoint h₁ h₂ ∧ IsMetricConvex L d h₁ ∧ IsMetricConvex L d h₂ ∧
        ∀ a ∈ h₁, ∀ b ∈ h₂, (metricSegment L d a b ∩ l).Nonempty) := rfl

/-- Characterization of `BirkhoffGeometry.IsHalfPlanePairFor`. -/
@[grind =] lemma isHalfPlanePairFor_iff {L : Set (Set P)} {d : P → P → ℝ} {l h₁ h₂ : Set P} :
    IsHalfPlanePairFor L d l h₁ h₂ ↔
      h₁ ∪ h₂ = lᶜ ∧ Disjoint h₁ h₂ ∧ IsMetricConvex L d h₁ ∧ IsMetricConvex L d h₂ ∧
        ∀ a ∈ h₁, ∀ b ∈ h₂, (metricSegment L d a b ∩ l).Nonempty := Iff.rfl

/-- Points of the first half-plane in a half-plane pair for $l$ do not lie on $l$. -/
lemma IsHalfPlanePairFor.notMem_line_left {L : Set (Set P)} {d : P → P → ℝ} {l h₁ h₂ : Set P}
    (hh : IsHalfPlanePairFor L d l h₁ h₂) {a : P} (ha : a ∈ h₁) : a ∉ l := by
  have hmem : a ∈ h₁ ∪ h₂ := Or.inl ha; rwa [hh.1, Set.mem_compl_iff] at hmem

/-- Points of the second half-plane in a half-plane pair for $l$ do not lie on $l$. -/
lemma IsHalfPlanePairFor.notMem_line_right {L : Set (Set P)} {d : P → P → ℝ} {l h₁ h₂ : Set P}
    (hh : IsHalfPlanePairFor L d l h₁ h₂) {b : P} (hb : b ∈ h₂) : b ∉ l := by
  have hmem : b ∈ h₁ ∪ h₂ := Or.inr hb; rwa [hh.1, Set.mem_compl_iff] at hmem

/-- Swapping the two half-planes in `BirkhoffGeometry.IsHalfPlanePairFor` preserves the predicate
whenever $d$ is a distance function. -/
theorem IsHalfPlanePairFor.symm {L : Set (Set P)} {d : P → P → ℝ} (hd : IsDistanceFunction d)
    {l h₁ h₂ : Set P} (hh : IsHalfPlanePairFor L d l h₁ h₂) : IsHalfPlanePairFor L d l h₂ h₁ := by
  refine ⟨Set.union_comm h₂ h₁ ▸ hh.1, hh.2.1.symm, hh.2.2.2.1, hh.2.2.1, fun a ha b hb ↦ ?_⟩
  rw [metricSegment_comm hd]; exact hh.2.2.2.2 b hb a ha

/-- Because points of $h_1 \cup h_2 = l^c$ never lie on $l$, replacing closed segments by open
segments in the separation clause of `BirkhoffGeometry.IsHalfPlanePairFor` yields an equivalent
condition. -/
theorem isHalfPlanePairFor_iff_openMetricSegment {L : Set (Set P)} {d : P → P → ℝ}
    {l h₁ h₂ : Set P} :
    IsHalfPlanePairFor L d l h₁ h₂ ↔
      h₁ ∪ h₂ = lᶜ ∧ Disjoint h₁ h₂ ∧ IsMetricConvex L d h₁ ∧ IsMetricConvex L d h₂ ∧
        ∀ a ∈ h₁, ∀ b ∈ h₂, (openMetricSegment L d a b ∩ l).Nonempty := by
  refine ⟨fun hh ↦ ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, fun a ha b hb ↦ ?_⟩,
    fun hh ↦ ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, fun a ha b hb ↦ ?_⟩⟩
  · obtain ⟨x, hxseg, hxl⟩ := hh.2.2.2.2 a ha b hb
    rcases hxseg with rfl | rfl | hx
    · exact absurd hxl (hh.notMem_line_left ha)
    · exact absurd hxl (hh.notMem_line_right hb)
    · exact ⟨x, hx, hxl⟩
  · obtain ⟨x, hx, hxl⟩ := hh.2.2.2.2 a ha b hb
    exact ⟨x, openMetricSegment_subset_metricSegment a b hx, hxl⟩

/-- A pair $(L, d)$ satisfies the *Plane Separation Axiom* (PSA) if every line $l \in L$ determines
a half-plane pair $(h_1, h_2)$ in $P$. -/
def SatisfiesPlaneSeparation (L : Set (Set P)) (d : P → P → ℝ) : Prop :=
  ∀ l ∈ L, ∃ h₁ h₂ : Set P, IsHalfPlanePairFor L d l h₁ h₂

lemma satisfiesPlaneSeparation_def (L : Set (Set P)) (d : P → P → ℝ) :
    SatisfiesPlaneSeparation L d = (∀ l ∈ L, ∃ h₁ h₂ : Set P, IsHalfPlanePairFor L d l h₁ h₂) := rfl

/-- Characterization of `BirkhoffGeometry.SatisfiesPlaneSeparation`. -/
@[grind =] lemma satisfiesPlaneSeparation_iff {L : Set (Set P)} {d : P → P → ℝ} :
    SatisfiesPlaneSeparation L d ↔ ∀ l ∈ L, ∃ h₁ h₂ : Set P, IsHalfPlanePairFor L d l h₁ h₂ :=
  Iff.rfl

/-- A pair $(L, d)$ is a *Pasch geometry* if it is a metric geometry satisfying the Plane
Separation Axiom. -/
def IsPaschGeometry (L : Set (Set P)) (d : P → P → ℝ) : Prop :=
  IsMetricGeometry L d ∧ SatisfiesPlaneSeparation L d

lemma isPaschGeometry_def (L : Set (Set P)) (d : P → P → ℝ) :
    IsPaschGeometry L d = (IsMetricGeometry L d ∧ SatisfiesPlaneSeparation L d) := rfl

/-- Characterization of `BirkhoffGeometry.IsPaschGeometry`. -/
@[grind =] lemma isPaschGeometry_iff {L : Set (Set P)} {d : P → P → ℝ} :
    IsPaschGeometry L d ↔ IsMetricGeometry L d ∧ SatisfiesPlaneSeparation L d := Iff.rfl

/-- A Pasch geometry has an underlying metric geometry. -/
lemma IsPaschGeometry.isMetricGeometry {L : Set (Set P)} {d : P → P → ℝ}
    (hP : IsPaschGeometry L d) : IsMetricGeometry L d := hP.1

/-- A Pasch geometry satisfies the Plane Separation Axiom. -/
lemma IsPaschGeometry.satisfiesPlaneSeparation {L : Set (Set P)} {d : P → P → ℝ}
    (hP : IsPaschGeometry L d) : SatisfiesPlaneSeparation L d := hP.2

/-- A pair $(L, d)$ satisfies *Pasch's Axiom* if whenever $a, b, c \in P$ are non-collinear and a
line $l \in L$ avoiding $a, b, c$ meets the open side $(a, b)$, then $l$ meets $(a, c)$ or
$(b, c)$. -/
def SatisfiesPaschAxiom (L : Set (Set P)) (d : P → P → ℝ) : Prop :=
  ∀ a b c : P, ¬ AreCollinear L a b c → ∀ l ∈ L, a ∉ l → b ∉ l → c ∉ l →
    (openMetricSegment L d a b ∩ l).Nonempty →
      (openMetricSegment L d a c ∩ l).Nonempty ∨ (openMetricSegment L d b c ∩ l).Nonempty

lemma satisfiesPaschAxiom_def (L : Set (Set P)) (d : P → P → ℝ) :
    SatisfiesPaschAxiom L d =
      (∀ a b c : P, ¬ AreCollinear L a b c → ∀ l ∈ L, a ∉ l → b ∉ l → c ∉ l →
        (openMetricSegment L d a b ∩ l).Nonempty →
          (openMetricSegment L d a c ∩ l).Nonempty ∨ (openMetricSegment L d b c ∩ l).Nonempty) :=
  rfl

/-- Characterization of `BirkhoffGeometry.SatisfiesPaschAxiom`. -/
@[grind =] lemma satisfiesPaschAxiom_iff {L : Set (Set P)} {d : P → P → ℝ} :
    SatisfiesPaschAxiom L d ↔
      ∀ a b c : P, ¬ AreCollinear L a b c → ∀ l ∈ L, a ∉ l → b ∉ l → c ∉ l →
        (openMetricSegment L d a b ∩ l).Nonempty →
          (openMetricSegment L d a c ∩ l).Nonempty ∨ (openMetricSegment L d b c ∩ l).Nonempty :=
  Iff.rfl

end HalfPlaneAxioms

section SameSideHalfPlaneUniqueness

variable {P : Type*}

/-- Points $p, q \in P$ lie on the *same side* of $l \subseteq P$ with respect to $(L, d)$ if
neither lies on $l$ and either $p = q$ or the closed segment $[p, q]$ is disjoint from $l$. -/
def SameSide (L : Set (Set P)) (d : P → P → ℝ) (l : Set P) (p q : P) : Prop :=
  p ∉ l ∧ q ∉ l ∧ (p = q ∨ metricSegment L d p q ∩ l = ∅)

lemma sameSide_def (L : Set (Set P)) (d : P → P → ℝ) (l : Set P) (p q : P) :
    SameSide L d l p q = (p ∉ l ∧ q ∉ l ∧ (p = q ∨ metricSegment L d p q ∩ l = ∅)) := rfl

/-- Characterization of `BirkhoffGeometry.SameSide`. -/
@[grind =] lemma sameSide_iff {L : Set (Set P)} {d : P → P → ℝ} {l : Set P} {p q : P} :
    SameSide L d l p q ↔ p ∉ l ∧ q ∉ l ∧ (p = q ∨ metricSegment L d p q ∩ l = ∅) := Iff.rfl

/-- Two points lie on the same side of $l$ iff neither lies on $l$ and the open segment between
them is disjoint from $l$. -/
lemma sameSide_iff_openMetricSegment {L : Set (Set P)} {d : P → P → ℝ} {l : Set P} {p q : P} :
    SameSide L d l p q ↔ p ∉ l ∧ q ∉ l ∧ openMetricSegment L d p q ∩ l = ∅ := by
  refine ⟨fun ⟨hp, hq, h⟩ ↦ ⟨hp, hq, ?_⟩, fun ⟨hp, hq, h⟩ ↦ ⟨hp, hq, Or.inr ?_⟩⟩
  · rcases h with rfl | hdisj; · simp
    exact Set.eq_empty_of_subset
      (Set.inter_subset_inter_left l (openMetricSegment_subset_metricSegment p q)) hdisj
  · ext x
    simp only [Set.mem_inter_iff, mem_metricSegment_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro (rfl | rfl | hx) hxl
    · exact hp hxl
    · exact hq hxl
    · have hmem : x ∈ openMetricSegment L d p q ∩ l := ⟨hx, hxl⟩; rw [h] at hmem; exact hmem

/-- The same-side relation is symmetric whenever $d$ is a distance function. -/
lemma SameSide.symm {L : Set (Set P)} {d : P → P → ℝ} (hd : IsDistanceFunction d) {l : Set P}
    {p q : P} (h : SameSide L d l p q) : SameSide L d l q p := by
  rw [sameSide_iff_openMetricSegment] at h ⊢
  rw [openMetricSegment_comm hd]; exact ⟨h.2.1, h.1, h.2.2⟩

/-- Relative to any half-plane pair $(h_1, h_2)$ for $l$, two points lie on the same side of $l$
if and only if both belong to $h_1$ or both belong to $h_2$. -/
theorem IsHalfPlanePairFor.sameSide_iff {L : Set (Set P)} {d : P → P → ℝ}
    (hd : IsDistanceFunction d) {l h₁ h₂ : Set P} (hh : IsHalfPlanePairFor L d l h₁ h₂)
    {p q : P} : SameSide L d l p q ↔ (p ∈ h₁ ∧ q ∈ h₁) ∨ (p ∈ h₂ ∧ q ∈ h₂) := by
  have same_of_convex {s : Set P} (hc : IsMetricConvex L d s) (hnot : ∀ x ∈ s, x ∉ l)
      (hp : p ∈ s) (hq : q ∈ s) : SameSide L d l p q := by
    refine ⟨hnot p hp, hnot q hq, (eq_or_ne p q).imp id fun hpq ↦ Set.eq_empty_of_forall_notMem ?_⟩
    exact fun x ⟨hx, hxl⟩ ↦ hnot x (hc p hp q hq hpq hx) hxl
  refine ⟨fun ⟨hp, hq, hseg⟩ ↦ ?_, fun h ↦ h.elim
    (fun ⟨hp₁, hq₁⟩ ↦ same_of_convex hh.2.2.1 (fun _ ↦ hh.notMem_line_left) hp₁ hq₁)
    (fun ⟨hp₂, hq₂⟩ ↦ same_of_convex hh.2.2.2.1 (fun _ ↦ hh.notMem_line_right) hp₂ hq₂)⟩
  rcases (hh.1.symm ▸ hp : p ∈ h₁ ∪ h₂) with hp₁ | hp₂ <;>
    rcases (hh.1.symm ▸ hq : q ∈ h₁ ∪ h₂) with hq₁ | hq₂
  · exact Or.inl ⟨hp₁, hq₁⟩
  · rcases hseg with rfl | hemp
    · exact False.elim (Set.disjoint_left.mp hh.2.1 hp₁ hq₂)
    · obtain ⟨x, hx⟩ := hh.2.2.2.2 p hp₁ q hq₂; rw [hemp] at hx; exact False.elim hx
  · rcases hseg with rfl | hemp
    · exact False.elim (Set.disjoint_left.mp hh.2.1 hq₁ hp₂)
    · obtain ⟨x, hx⟩ := hh.2.2.2.2 q hq₁ p hp₂
      rw [metricSegment_comm hd, hemp] at hx; exact False.elim hx
  · exact Or.inr ⟨hp₂, hq₂⟩

/-- In a metric geometry, both half-planes in any half-plane pair for a line $l \in L$ are
nonempty: first component. -/
theorem IsHalfPlanePairFor.nonempty_left {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) {l h₁ h₂ : Set P} (hl : l ∈ L)
    (hh : IsHalfPlanePairFor L d l h₁ h₂) : h₁.Nonempty := by
  obtain ⟨q, hq⟩ := hM.isIncidenceGeometry.nonempty_of_mem hl
  obtain ⟨p, hp⟩ := hM.isIncidenceGeometry.exists_notMem_of_mem hl
  rcases (hh.1.symm ▸ hp : p ∈ h₁ ∪ h₂) with hp₁ | hp₂
  · exact ⟨p, hp₁⟩
  have hpq : p ≠ q := fun heq ↦ hp (heq ▸ hq)
  obtain ⟨r, hr⟩ := hM.exists_metricBetween_ext hpq
  have hrl : r ∉ l := fun hrl' ↦ hp <|
    ((eq_lineThrough_of_mem hM.isIncidenceGeometry hr.2.1
        (lineThrough_mem hM.isIncidenceGeometry hpq) (mem_lineThrough_right L p q)
        ((areCollinear_iff_mem_lineThrough hM.isIncidenceGeometry hpq r).mp hr.2.2.2.1)).trans
      (eq_lineThrough_of_mem hM.isIncidenceGeometry hr.2.1 hl hq hrl').symm) ▸
      mem_lineThrough_left L p q
  rcases (hh.1.symm ▸ hrl : r ∈ h₁ ∪ h₂) with hr₁ | hr₂
  · exact ⟨r, hr₁⟩
  exact False.elim (hh.notMem_line_right
    (hh.2.2.2.1 p hp₂ r hr₂ hr.2.2.1 (Or.inr (Or.inr hr))) hq)

/-- In a metric geometry, both half-planes in any half-plane pair for a line $l \in L$ are
nonempty: second component. -/
theorem IsHalfPlanePairFor.nonempty_right {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) {l h₁ h₂ : Set P} (hl : l ∈ L)
    (hh : IsHalfPlanePairFor L d l h₁ h₂) : h₂.Nonempty :=
  (hh.symm hM.isDistanceFunction).nonempty_left hM hl

/-- In a metric geometry, the unordered pair $\{h_1, h_2\}$ of half-planes determined by a line
$l \in L$ is unique. -/
theorem IsHalfPlanePairFor.pair_eq {L : Set (Set P)} {d : P → P → ℝ} (hM : IsMetricGeometry L d)
    {l h₁ h₂ k₁ k₂ : Set P} (hl : l ∈ L) (hh : IsHalfPlanePairFor L d l h₁ h₂)
    (hk : IsHalfPlanePairFor L d l k₁ k₂) : ({h₁, h₂} : Set (Set P)) = {k₁, k₂} := by
  have hd := hM.isDistanceFunction
  obtain ⟨p₀, hp₀⟩ := hh.nonempty_left hM hl
  have hchar {a b : Set P} (hab : IsHalfPlanePairFor L d l a b) (hp : p₀ ∈ a) :
      a = {x | SameSide L d l p₀ x} := by
    ext x; change x ∈ a ↔ SameSide L d l p₀ x; rw [hab.sameSide_iff hd]
    exact ⟨fun hx ↦ Or.inl ⟨hp, hx⟩,
      fun h ↦ h.elim And.right fun ⟨hp', _⟩ ↦ False.elim (Set.disjoint_left.mp hab.2.1 hp hp')⟩
  have hcompl {a b : Set P} (hu : a ∪ b = lᶜ) (hdisj : Disjoint a b) : b = lᶜ \ a := by
    ext x; rw [Set.mem_sdiff, ← hu, Set.mem_union]
    exact ⟨fun hx ↦ ⟨Or.inr hx, fun hxa ↦ Set.disjoint_left.mp hdisj hxa hx⟩,
      fun ⟨hxu, hxa⟩ ↦ hxu.resolve_left hxa⟩
  rcases (hk.1.symm ▸ hh.notMem_line_left hp₀ : p₀ ∈ k₁ ∪ k₂) with hk₁ | hk₂
  · have heq₁ : k₁ = h₁ := (hchar hk hk₁).trans (hchar hh hp₀).symm
    have heq₂ : k₂ = h₂ := by rw [hcompl hk.1 hk.2.1, hcompl hh.1 hh.2.1, heq₁]
    rw [heq₁, heq₂]
  · have hk' := hk.symm hd
    have heq₂ : k₂ = h₁ := (hchar hk' hk₂).trans (hchar hh hp₀).symm
    have heq₁ : k₁ = h₂ := by rw [hcompl hk'.1 hk'.2.1, hcompl hh.1 hh.2.1, heq₂]
    rw [heq₁, heq₂, Set.pair_comm]

/-- The *interior of angle* $\angle bac$, consisting of all points $p$ lying on the same side of
`BirkhoffGeometry.lineThrough` $L$ $a$ $b$ as $c$ and on the same side of
`BirkhoffGeometry.lineThrough` $L$ $a$ $c$ as $b$. -/
def angleInterior (L : Set (Set P)) (d : P → P → ℝ) (a b c : P) : Set P :=
  {p | SameSide L d (lineThrough L a b) p c ∧ SameSide L d (lineThrough L a c) p b}

lemma angleInterior_def (L : Set (Set P)) (d : P → P → ℝ) (a b c : P) :
    angleInterior L d a b c =
      {p | SameSide L d (lineThrough L a b) p c ∧ SameSide L d (lineThrough L a c) p b} := rfl

/-- Characterization of membership in `BirkhoffGeometry.angleInterior`. -/
@[grind =] lemma mem_angleInterior_iff {L : Set (Set P)} {d : P → P → ℝ} {a b c p : P} :
    p ∈ angleInterior L d a b c ↔
      SameSide L d (lineThrough L a b) p c ∧ SameSide L d (lineThrough L a c) p b := Iff.rfl

end SameSideHalfPlaneUniqueness

section PaschEquivalence

variable {P : Type*}

/-- In any point–line structure equipped with a distance function $d$, the Plane Separation Axiom
implies Pasch's Axiom. -/
theorem SatisfiesPlaneSeparation.satisfiesPaschAxiom {L : Set (Set P)} {d : P → P → ℝ}
    (hd : IsDistanceFunction d) (hPSA : SatisfiesPlaneSeparation L d) :
    SatisfiesPaschAxiom L d := by
  intro a b c _ l hl ha hb hc ⟨w, hwab, hwl⟩
  obtain ⟨h₁, h₂, hh⟩ := hPSA l hl
  have hh' := (isHalfPlanePairFor_iff_openMetricSegment.mp hh).2.2.2.2
  have hnot₁ : ¬ (a ∈ h₁ ∧ b ∈ h₁) := fun ⟨ha₁, hb₁⟩ ↦
    hh.notMem_line_left (hh.2.2.1 a ha₁ b hb₁ hwab.2.2.1 (Or.inr (Or.inr hwab))) hwl
  have hnot₂ : ¬ (a ∈ h₂ ∧ b ∈ h₂) := fun ⟨ha₂, hb₂⟩ ↦
    hh.notMem_line_right (hh.2.2.2.1 a ha₂ b hb₂ hwab.2.2.1 (Or.inr (Or.inr hwab))) hwl
  rcases (hh.1.symm ▸ ha : a ∈ h₁ ∪ h₂) with ha₁ | ha₂ <;>
    rcases (hh.1.symm ▸ hb : b ∈ h₁ ∪ h₂) with hb₁ | hb₂
  · exact False.elim (hnot₁ ⟨ha₁, hb₁⟩)
  · exact (hh.1.symm ▸ hc : c ∈ h₁ ∪ h₂).elim
      (fun hc₁ ↦ Or.inr (openMetricSegment_comm hd b c ▸ hh' c hc₁ b hb₂))
      (fun hc₂ ↦ Or.inl (hh' a ha₁ c hc₂))
  · exact (hh.1.symm ▸ hc : c ∈ h₁ ∪ h₂).elim
      (fun hc₁ ↦ Or.inl (openMetricSegment_comm hd a c ▸ hh' c hc₁ a ha₂))
      (fun hc₂ ↦ Or.inr (hh' b hb₁ c hc₂))
  · exact False.elim (hnot₂ ⟨ha₂, hb₂⟩)

private lemma pasch_not_three_inter_step {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) (hPasch : SatisfiesPaschAxiom L d) {a b c u v w : P}
    (hnc : ¬ AreCollinear L a b c) (hu : MetricBetween L d a u b) (hw : MetricBetween L d b w c)
    (hv : MetricBetween L d a v c) (huvw : MetricBetween L d u v w) : False := by
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  have hab := ne₁₂_of_not_areCollinear hL hnc
  have hbc := ne₂₃_of_not_areCollinear hL hnc
  have hac := ne₁₃_of_not_areCollinear hL hnc
  have hm_mem := lineThrough_mem hL hac
  have hbm : b ∉ lineThrough L a c := fun hbm ↦
    hnc ((areCollinear_iff_mem_lineThrough hL hac b).mpr hbm).perm₂₃
  have hlu : lineThrough L u b = lineThrough L a b :=
    (eq_lineThrough_of_mem hL hu.2.1 (lineThrough_mem hL hab)
      ((areCollinear_iff_mem_lineThrough hL hab u).mp hu.2.2.2.1.perm₂₃)
      (mem_lineThrough_right L a b)).symm
  have hlw : lineThrough L b w = lineThrough L b c :=
    (eq_lineThrough_of_mem hL hw.1 (lineThrough_mem hL hbc) (mem_lineThrough_left L b c)
      ((areCollinear_iff_mem_lineThrough hL hbc w).mp hw.2.2.2.1.perm₂₃)).symm
  have hum : u ∉ lineThrough L a c := fun hum ↦ hbm <|
    (eq_lineThrough_of_mem hL hu.1 hm_mem (mem_lineThrough_left L a c) hum).symm ▸
    eq_lineThrough_of_mem hL hu.1 (lineThrough_mem hL hab) (mem_lineThrough_left L a b)
      ((areCollinear_iff_mem_lineThrough hL hab u).mp hu.2.2.2.1.perm₂₃) ▸
      mem_lineThrough_right L a b
  have hwm : w ∉ lineThrough L a c := fun hwm ↦ hbm <|
    (eq_lineThrough_of_mem hL hw.2.1 hm_mem hwm (mem_lineThrough_right L a c)).symm ▸
    eq_lineThrough_of_mem hL hw.2.1 (lineThrough_mem hL hbc)
      ((areCollinear_iff_mem_lineThrough hL hbc w).mp hw.2.2.2.1.perm₂₃)
      (mem_lineThrough_right L b c) ▸ mem_lineThrough_left L b c
  have hnc_uwb : ¬ AreCollinear L u w b := fun hcol ↦ by
    have hwb : w ∈ lineThrough L a b :=
      hlu ▸ (areCollinear_iff_mem_lineThrough hL hu.2.1 w).mp hcol.perm₂₃
    have heq := eq_lineThrough_of_mem hL hw.1 (lineThrough_mem hL hab)
      (mem_lineThrough_right L a b) hwb
    exact hnc ((areCollinear_iff_mem_lineThrough hL hab c).mpr
      (heq ▸ hlw ▸ mem_lineThrough_right L b c))
  have hvm : v ∈ openMetricSegment L d u w ∩ lineThrough L a c :=
    ⟨huvw, (areCollinear_iff_mem_lineThrough hL hac v).mp hv.2.2.2.1.perm₂₃⟩
  rcases hPasch u w b hnc_uwb (lineThrough L a c) hm_mem hum hwm hbm ⟨v, hvm⟩ with
      ⟨p, hp, hpm⟩ | ⟨p, hp, hpm⟩
  · have hsub : lineThrough L a b ≠ lineThrough L a c := fun heq ↦
      hbm (heq ▸ mem_lineThrough_right L a b)
    have hpl : p ∈ lineThrough L a b := hlu ▸ metricSegment_subset_of_mem hL
      (lineThrough_mem hL hu.2.1) (mem_lineThrough_left L u b) (mem_lineThrough_right L u b)
      (openMetricSegment_subset_metricSegment u b hp)
    have hpa : p = a := subsingleton_inter_of_mem_ne hL (lineThrough_mem hL hab) hm_mem hsub
      ⟨hpl, hpm⟩ ⟨mem_lineThrough_left L a b, mem_lineThrough_left L a c⟩
    exact hu.not_left hd (hpa ▸ hp)
  · have hsub : lineThrough L b c ≠ lineThrough L a c := fun heq ↦
      hbm (heq ▸ mem_lineThrough_left L b c)
    have hpl : p ∈ lineThrough L b c := hlw ▸ lineThrough_comm L b w ▸
      metricSegment_subset_of_mem hL (lineThrough_mem hL hw.1.symm)
        (mem_lineThrough_left L w b) (mem_lineThrough_right L w b)
        (openMetricSegment_subset_metricSegment w b hp)
    have hpc : p = c := subsingleton_inter_of_mem_ne hL (lineThrough_mem hL hbc) hm_mem hsub
      ⟨hpl, hpm⟩ ⟨mem_lineThrough_right L b c, mem_lineThrough_right L a c⟩
    exact (hw.symm hd).not_left hd (hpc ▸ hp)

private lemma sameSide_trans_of_pasch {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) (hPasch : SatisfiesPaschAxiom L d) {l : Set P} (hl : l ∈ L)
    {x y z : P} (hxy : SameSide L d l x y) (hyz : SameSide L d l y z) : SameSide L d l x z := by
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  rw [sameSide_iff_openMetricSegment] at hxy hyz ⊢
  refine ⟨hxy.1, hyz.2.1, ?_⟩
  by_contra hne; obtain ⟨w, hwxz, hwl⟩ := Set.ne_empty_iff_nonempty.mp hne
  by_cases hcol : AreCollinear L x y z
  · have hxz := hwxz.2.2.1; have hm := lineThrough_mem hL hxz
    have hxm := mem_lineThrough_left L x z; have hzm := mem_lineThrough_right L x z
    have hym : y ∈ lineThrough L x z := (areCollinear_iff_mem_lineThrough hL hxz y).mp hcol.perm₂₃
    have hwm : w ∈ lineThrough L x z :=
      (areCollinear_iff_mem_lineThrough hL hxz w).mp hwxz.2.2.2.1.perm₂₃
    obtain ⟨f, hf⟩ := hM.hasRulerPostulate _ hm
    have hwy : w ≠ y := fun heq ↦ hyz.1 (heq ▸ hwl)
    have hfwy : f ⟨w, hwm⟩ ≠ f ⟨y, hym⟩ := fun h ↦ hwy (congrArg Subtype.val (hf.injective h))
    rcases (metricBetween_iff_ruler hm hxm hwm hzm hf).mp hwxz with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
      rcases lt_or_gt_of_ne hfwy with h3 | h3
    · exact Set.notMem_empty w (hxy.2.2 ▸
        ⟨(metricBetween_iff_ruler hm hxm hwm hym hf).mpr (Or.inl ⟨h1, h3⟩), hwl⟩)
    · exact Set.notMem_empty w (hyz.2.2 ▸
        ⟨(metricBetween_iff_ruler hm hym hwm hzm hf).mpr (Or.inl ⟨h3, h2⟩), hwl⟩)
    · exact Set.notMem_empty w (hyz.2.2 ▸
        ⟨(metricBetween_iff_ruler hm hym hwm hzm hf).mpr (Or.inr ⟨h2, h3⟩), hwl⟩)
    · exact Set.notMem_empty w (hxy.2.2 ▸
        ⟨(metricBetween_iff_ruler hm hxm hwm hym hf).mpr (Or.inr ⟨h3, h1⟩), hwl⟩)
  · rcases hPasch x z y (fun h ↦ hcol h.perm₂₃) l hl hxy.1 hyz.2.1 hxy.2.1 ⟨w, hwxz, hwl⟩ with
        ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hxy.2.2] at hu; exact hu
    · rw [openMetricSegment_comm hd, hyz.2.2] at hu; exact hu

/-- **Plane Separation vs. Pasch's Axiom**: in any metric geometry $(L, d)$, the Plane Separation
Axiom holds if and only if Pasch's Axiom holds. -/
theorem IsMetricGeometry.satisfiesPlaneSeparation_iff_satisfiesPaschAxiom
    {L : Set (Set P)} {d : P → P → ℝ} (hM : IsMetricGeometry L d) :
    SatisfiesPlaneSeparation L d ↔ SatisfiesPaschAxiom L d := by
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  refine ⟨fun hPSA ↦ hPSA.satisfiesPaschAxiom hd, fun hPasch l hl ↦ ?_⟩
  obtain ⟨p₀, hp₀⟩ := hL.exists_notMem_of_mem hl
  set h₁ : Set P := {x | SameSide L d l p₀ x}
  set h₂ : Set P := {x | x ∉ l ∧ ¬ SameSide L d l p₀ x}
  have hopp_same {x y : P} (hx : x ∈ h₂) (hy : y ∈ h₂) : SameSide L d l x y := by
    rcases hx with ⟨hxl, hxopp⟩; rcases hy with ⟨hyl, hyopp⟩
    rw [sameSide_iff_openMetricSegment]; refine ⟨hxl, hyl, ?_⟩
    by_contra hne; obtain ⟨w, hwxy, hwl⟩ := Set.ne_empty_iff_nonempty.mp hne
    have hne_pt {z : P} (hzl : z ∉ l) (hzopp : ¬ SameSide L d l p₀ z) :
        (openMetricSegment L d p₀ z ∩ l).Nonempty := by
      by_contra hemp
      exact hzopp (sameSide_iff_openMetricSegment.mpr
        ⟨hp₀, hzl, Set.not_nonempty_iff_eq_empty.mp hemp⟩)
    obtain ⟨u, hupx, hul⟩ := hne_pt hxl hxopp
    obtain ⟨v, hupy, hvl⟩ := hne_pt hyl hyopp
    by_cases hcol : AreCollinear L p₀ x y
    · have hxy := hwxy.2.2.1; have hm := lineThrough_mem hL hxy
      have hxm := mem_lineThrough_left L x y; have hym := mem_lineThrough_right L x y
      have hpm : p₀ ∈ lineThrough L x y := (areCollinear_iff_mem_lineThrough hL hxy p₀).mp hcol.rot
      have hum := metricSegment_subset_of_mem hL hm hpm hxm
        (openMetricSegment_subset_metricSegment _ _ hupx)
      have hvm := metricSegment_subset_of_mem hL hm hpm hym
        (openMetricSegment_subset_metricSegment _ _ hupy)
      have hwm := metricSegment_subset_of_mem hL hm hxm hym
        (openMetricSegment_subset_metricSegment _ _ hwxy)
      have hml : lineThrough L x y ≠ l := fun heq ↦ hxl (heq ▸ hxm)
      have huv : u = v := subsingleton_inter_of_mem_ne hL hm hl hml ⟨hum, hul⟩ ⟨hvm, hvl⟩
      have huw : u = w := subsingleton_inter_of_mem_ne hL hm hl hml ⟨hum, hul⟩ ⟨hwm, hwl⟩
      subst huv huw; obtain ⟨f, hf⟩ := hM.hasRulerPostulate _ hm
      rcases (metricBetween_iff_ruler hm hpm hum hxm hf).mp hupx with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases (metricBetween_iff_ruler hm hpm hum hym hf).mp hupy with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases (metricBetween_iff_ruler hm hxm hum hym hf).mp hwxy with ⟨_, _⟩ | ⟨_, _⟩ <;>
        linarith
    · have hp₀x := ne₁₂_of_not_areCollinear hL hcol
      have hxy := ne₂₃_of_not_areCollinear hL hcol
      have hp₀y := ne₁₃_of_not_areCollinear hL hcol
      have huv : u ≠ v := fun heq ↦ hp₀ <| by
        subst heq
        have hsub : lineThrough L p₀ x ≠ lineThrough L p₀ y := fun h' ↦ hcol
          ((areCollinear_iff_mem_lineThrough hL hp₀x y).mpr (h' ▸ mem_lineThrough_right L p₀ y))
        exact subsingleton_inter_of_mem_ne hL (lineThrough_mem hL hp₀x) (lineThrough_mem hL hp₀y)
          hsub ⟨(areCollinear_iff_mem_lineThrough hL hp₀x u).mp hupx.2.2.2.1.perm₂₃,
            (areCollinear_iff_mem_lineThrough hL hp₀y u).mp hupy.2.2.2.1.perm₂₃⟩
          ⟨mem_lineThrough_left L p₀ x, mem_lineThrough_left L p₀ y⟩ ▸ hul
      have huw : u ≠ w := fun heq ↦ hxl <| by
        subst heq
        have hsub : lineThrough L p₀ x ≠ lineThrough L x y := fun h' ↦
          hcol ((areCollinear_iff_mem_lineThrough hL hp₀x y).mpr
            (h'.symm ▸ mem_lineThrough_right L x y))
        exact subsingleton_inter_of_mem_ne hL (lineThrough_mem hL hp₀x) (lineThrough_mem hL hxy)
          hsub ⟨(areCollinear_iff_mem_lineThrough hL hp₀x u).mp hupx.2.2.2.1.perm₂₃,
            (areCollinear_iff_mem_lineThrough hL hxy u).mp hwxy.2.2.2.1.perm₂₃⟩
          ⟨mem_lineThrough_right L p₀ x, mem_lineThrough_left L x y⟩ ▸ hul
      have hvw : v ≠ w := fun heq ↦ hyl <| by
        subst heq
        have hsub : lineThrough L p₀ y ≠ lineThrough L x y := fun h' ↦
          hcol ((areCollinear_iff_mem_lineThrough hL hp₀y x).mpr
            (h'.symm ▸ mem_lineThrough_left L x y)).perm₂₃
        exact subsingleton_inter_of_mem_ne hL (lineThrough_mem hL hp₀y) (lineThrough_mem hL hxy)
          hsub ⟨(areCollinear_iff_mem_lineThrough hL hp₀y v).mp hupy.2.2.2.1.perm₂₃,
            (areCollinear_iff_mem_lineThrough hL hxy v).mp hwxy.2.2.2.1.perm₂₃⟩
          ⟨mem_lineThrough_right L p₀ y, mem_lineThrough_right L x y⟩ ▸ hvl
      rcases hM.metricBetween_trichotomy huv hvw huw ⟨l, hl, hul, hvl, hwl⟩ with
          ⟨hm, _, _⟩ | ⟨hm, _, _⟩ | ⟨hm, _, _⟩
      · exact pasch_not_three_inter_step hM hPasch hcol hupx hwxy hupy hm
      · exact pasch_not_three_inter_step hM hPasch (fun h ↦ hcol h.perm₂₃) hupy
          (hwxy.symm hd) hupx hm
      · exact pasch_not_three_inter_step hM hPasch (fun h ↦ hcol h.perm₁₂)
          (hupx.symm hd) hupy hwxy hm
  have hsub_ss {x y z : P} (hxy : SameSide L d l x y) (hz : MetricBetween L d x z y) :
      SameSide L d l x z := by
    have hxy' := sameSide_iff_openMetricSegment.mp hxy
    have hzl : z ∉ l := fun hzl ↦ Set.notMem_empty z (hxy'.2.2 ▸ ⟨hz, hzl⟩)
    exact sameSide_iff_openMetricSegment.mpr ⟨hxy'.1, hzl, Set.eq_empty_of_subset
      (Set.inter_subset_inter_left l (hM.openMetricSegment_subset_left hz)) hxy'.2.2⟩
  refine ⟨h₁, h₂, ?_, Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁, ?_, ?_, ?_⟩
  · ext x; simp only [Set.mem_union, Set.mem_compl_iff, h₁, h₂, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (fun hx ↦ hx.2.1) And.left,
      fun hxl ↦ (em (SameSide L d l p₀ x)).imp id fun hn ↦ ⟨hxl, hn⟩⟩
  · rintro x hx y hy _ z (rfl | rfl | hz')
    · exact hx
    · exact hy
    · exact sameSide_trans_of_pasch hM hPasch hl hx
        (hsub_ss (sameSide_trans_of_pasch hM hPasch hl (hx.symm hd) hy) hz')
  · rintro x hx y hy _ z (rfl | rfl | hz')
    · exact hx
    · exact hy
    · have hxz := hsub_ss (hopp_same hx hy) hz'
      exact ⟨hxz.2.1, fun hpz ↦ hx.2 (sameSide_trans_of_pasch hM hPasch hl hpz (hxz.symm hd))⟩
  · intro a ha b hb; by_contra hemp
    exact hb.2 (sameSide_trans_of_pasch hM hPasch hl ha
      ⟨ha.2.1, hb.1, Or.inr (Set.not_nonempty_iff_eq_empty.mp hemp)⟩)

/-- **Closed-segment Pasch Theorem**: in a Pasch geometry, any line $l \in L$ intersecting one
closed side $[a, b]$ of a non-collinear triangle $\triangle abc$ must intersect $[a, c]$ or
$[b, c]$ (without assuming $l$ avoids the vertices). -/
theorem IsPaschGeometry.pasch_metricSegment {L : Set (Set P)} {d : P → P → ℝ}
    (hP : IsPaschGeometry L d) {a b c : P} (hnc : ¬ AreCollinear L a b c)
    {l : Set P} (hl : l ∈ L) (hab : (metricSegment L d a b ∩ l).Nonempty) :
    (metricSegment L d a c ∩ l).Nonempty ∨ (metricSegment L d b c ∩ l).Nonempty := by
  by_cases ha : a ∈ l; · exact Or.inl ⟨a, left_mem_metricSegment a c, ha⟩
  by_cases hb : b ∈ l; · exact Or.inr ⟨b, left_mem_metricSegment b c, hb⟩
  by_cases hc : c ∈ l; · exact Or.inl ⟨c, right_mem_metricSegment a c, hc⟩
  have hPasch :=
    (hP.isMetricGeometry.satisfiesPlaneSeparation_iff_satisfiesPaschAxiom).mp
      hP.satisfiesPlaneSeparation
  obtain ⟨x, hxseg, hxl⟩ := hab
  have hxopen : x ∈ openMetricSegment L d a b :=
    hxseg.elim (fun h ↦ False.elim (ha (h ▸ hxl)))
      fun h ↦ h.elim (fun h' ↦ False.elim (hb (h' ▸ hxl))) id
  exact (hPasch a b c hnc l hl ha hb hc ⟨x, hxopen, hxl⟩).imp
    (fun ⟨y, hy, hyl⟩ ↦ ⟨y, openMetricSegment_subset_metricSegment a c hy, hyl⟩)
    (fun ⟨y, hy, hyl⟩ ↦ ⟨y, openMetricSegment_subset_metricSegment b c hy, hyl⟩)

end PaschEquivalence

section PaschPullback

variable {P₁ P₂ : Type*}

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.IsHalfPlanePairFor`. -/
theorem isHalfPlanePairFor_comap (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ)
    (l h₁ h₂ : Set P₁) :
    IsHalfPlanePairFor (comapLines e L₂) (comapDist e d₂) l h₁ h₂ ↔
      IsHalfPlanePairFor L₂ d₂ (e.symm ⁻¹' l) (e.symm ⁻¹' h₁) (e.symm ⁻¹' h₂) := by
  refine ⟨fun ⟨hu, hdisj, hc₁, hc₂, hsep⟩ ↦
    ⟨?_, Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ Set.disjoint_left.mp hdisj hy₁ hy₂,
      (isMetricConvex_comap e L₂ d₂ h₁).mp hc₁, (isMetricConvex_comap e L₂ d₂ h₂).mp hc₂,
      fun a ha b hb ↦ ?_⟩,
    fun ⟨hu, hdisj, hc₁, hc₂, hsep⟩ ↦
    ⟨?_, Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ Set.disjoint_left.mp hdisj
      (by simpa using hx₁ : e x ∈ e.symm ⁻¹' h₁) (by simpa using hx₂ : e x ∈ e.symm ⁻¹' h₂),
      (isMetricConvex_comap e L₂ d₂ h₁).mpr hc₁, (isMetricConvex_comap e L₂ d₂ h₂).mpr hc₂,
      fun a ha b hb ↦ ?_⟩⟩
  · ext y; simpa using congrArg (fun s : Set P₁ ↦ e.symm y ∈ s) hu
  · obtain ⟨x, hxseg, hxl⟩ := hsep (e.symm a) ha (e.symm b) hb
    rw [metricSegment_comap] at hxseg; exact ⟨e x, by simpa using hxseg, by simpa using hxl⟩
  · ext x; simpa using congrArg (fun s : Set P₂ ↦ e x ∈ s) hu
  · obtain ⟨y, hyseg, hyl⟩ := hsep (e a) (by simpa using ha) (e b) (by simpa using hb)
    refine ⟨e.symm y, ?_, by simpa using hyl⟩; rw [metricSegment_comap]; simpa using hyseg

/-- Pullback along a bijection preserves and reflects
`BirkhoffGeometry.SatisfiesPlaneSeparation`. -/
theorem satisfiesPlaneSeparation_comapLines (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ) :
    SatisfiesPlaneSeparation (comapLines e L₂) (comapDist e d₂) ↔
      SatisfiesPlaneSeparation L₂ d₂ := by
  refine ⟨fun hPSA l₂ hl₂ ↦ ?_, fun hPSA l₁ hl₁ ↦ ?_⟩
  · obtain ⟨h₁, h₂, hh⟩ := hPSA (e ⁻¹' l₂) (preimage_mem_comapLines_iff.mpr hl₂)
    exact ⟨e.symm ⁻¹' h₁, e.symm ⁻¹' h₂,
      by simpa using (isHalfPlanePairFor_comap e L₂ d₂ (e ⁻¹' l₂) h₁ h₂).mp hh⟩
  · obtain ⟨h₁, h₂, hh⟩ := hPSA (e.symm ⁻¹' l₁) (mem_comapLines_iff.mp hl₁)
    exact ⟨e ⁻¹' h₁, e ⁻¹' h₂,
      (isHalfPlanePairFor_comap e L₂ d₂ l₁ (e ⁻¹' h₁) (e ⁻¹' h₂)).mpr (by simpa using hh)⟩

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.IsPaschGeometry`. -/
theorem isPaschGeometry_comapLines (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ) :
    IsPaschGeometry (comapLines e L₂) (comapDist e d₂) ↔ IsPaschGeometry L₂ d₂ := by
  simp only [isPaschGeometry_iff, isMetricGeometry_comapLines, satisfiesPlaneSeparation_comapLines]

/-- Pullback of a geometry satisfying Pasch's Axiom along a bijection satisfies Pasch's Axiom. -/
lemma SatisfiesPaschAxiom.comap (e : P₁ ≃ P₂) {L₂ : Set (Set P₂)} {d₂ : P₂ → P₂ → ℝ}
    (hP : SatisfiesPaschAxiom L₂ d₂) : SatisfiesPaschAxiom (comapLines e L₂) (comapDist e d₂) := by
  intro a b c hnc l₁ hl₁ ha hb hc ⟨w, hw, hwl⟩
  rw [openMetricSegment_comap] at hw
  have hnc' : ¬ AreCollinear L₂ (e a) (e b) (e c) := fun h ↦ hnc (areCollinear_comapLines.mpr h)
  exact (hP (e a) (e b) (e c) hnc' (e.symm ⁻¹' l₁) (mem_comapLines_iff.mp hl₁)
      (by simpa using ha) (by simpa using hb) (by simpa using hc)
      ⟨e w, hw, by simpa using hwl⟩).imp
    (fun ⟨u, hu, hul⟩ ↦ ⟨e.symm u, by rw [openMetricSegment_comap]; simpa using hu,
      by simpa using hul⟩)
    (fun ⟨u, hu, hul⟩ ↦ ⟨e.symm u, by rw [openMetricSegment_comap]; simpa using hu,
      by simpa using hul⟩)

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.SatisfiesPaschAxiom`. -/
theorem satisfiesPaschAxiom_comapLines (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ) :
    SatisfiesPaschAxiom (comapLines e L₂) (comapDist e d₂) ↔ SatisfiesPaschAxiom L₂ d₂ :=
  ⟨fun h ↦ comapLines_symm e L₂ ▸ comapDist_symm e d₂ ▸ h.comap e.symm, fun h ↦ h.comap e⟩

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.SameSide`. -/
theorem sameSide_comap (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ)
    (l : Set P₁) (p q : P₁) :
    SameSide (comapLines e L₂) (comapDist e d₂) l p q ↔
      SameSide L₂ d₂ (e.symm ⁻¹' l) (e p) (e q) := by
  rw [sameSide_iff_openMetricSegment, sameSide_iff_openMetricSegment, openMetricSegment_comap]
  refine ⟨fun ⟨hp, hq, hemp⟩ ↦ ⟨by simpa using hp, by simpa using hq, ?_⟩,
    fun ⟨hp, hq, hemp⟩ ↦ ⟨by simpa using hp, by simpa using hq, ?_⟩⟩
  · ext y; simpa using congrArg (fun s : Set P₁ ↦ e.symm y ∈ s) hemp
  · ext x; simpa using congrArg (fun s : Set P₂ ↦ e x ∈ s) hemp

/-- Pullback of `BirkhoffGeometry.angleInterior` along a bijection equals the preimage of the target
angle interior. -/
theorem angleInterior_comap (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ) (a b c : P₁) :
    angleInterior (comapLines e L₂) (comapDist e d₂) a b c =
      e ⁻¹' angleInterior L₂ d₂ (e a) (e b) (e c) := by
  ext p; simp only [mem_angleInterior_iff, Set.mem_preimage, lineThrough_comapLines, sameSide_comap]
  have hpre (s : Set P₂) : e.symm ⁻¹' (e ⁻¹' s) = s := by ext; simp
  rw [hpre, hpre]

end PaschPullback

section EuclideanHalfPlanes

/-- Two-dimensional cross product $(b_1 - a_1)(c_2 - a_2) - (b_2 - a_2)(c_1 - a_1)$ on
$\mathbb{R} \times \mathbb{R}$, whose sign distinguishes the two open half-planes of
$\overleftrightarrow{ab}$. -/
def planeCross (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

lemma planeCross_def :
    planeCross = fun a b c : ℝ × ℝ ↦ (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := rfl

@[simp, grind =] lemma planeCross_apply (a b c : ℝ × ℝ) :
    planeCross a b c = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := rfl

/-- Positive witness for `BirkhoffGeometry.IsHalfPlanePairFor`: the two strict sign half-planes of
`BirkhoffGeometry.planeCross` form a half-plane pair for every parameterized Euclidean line. -/
theorem isHalfPlanePairFor_paramLine (p₀ : ℝ × ℝ) {v : ℝ × ℝ} (hv : v ≠ 0) :
    IsHalfPlanePairFor euclideanPlaneLines euclideanPlaneDist
      {p | ∃ t : ℝ, p = p₀ + t • v}
      {p | 0 < planeCross p₀ (p₀ + v) p}
      {p | planeCross p₀ (p₀ + v) p < 0} := by
  have hφ (p : ℝ × ℝ) : planeCross p₀ (p₀ + v) p = v.1 * (p.2 - p₀.2) - v.2 * (p.1 - p₀.1) := by
    simp only [planeCross_apply, Prod.fst_add, Prod.snd_add]; ring
  have hline : {p | ∃ t : ℝ, p = p₀ + t • v} = {p | planeCross p₀ (p₀ + v) p = 0} := by
    ext p; simp only [Set.mem_ofPred_eq, hφ]; refine ⟨?_, fun h0 ↦ ?_⟩
    · rintro ⟨t, rfl⟩; simp; ring
    · by_cases hv1 : v.1 = 0
      · have hv2 : v.2 ≠ 0 := fun hv2 ↦ hv (Prod.ext hv1 hv2)
        have hp1 : p.1 = p₀.1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp (by rw [hv1] at h0; linarith)).resolve_left hv2)
        exact ⟨(p.2 - p₀.2) / v.2, by ext <;> simp [hp1, hv1, div_mul_cancel₀ _ hv2]⟩
      · refine ⟨(p.1 - p₀.1) / v.1, ?_⟩
        have hp2 : p.2 - p₀.2 = (p.1 - p₀.1) / v.1 * v.2 := by field_simp; linarith
        ext <;> [simp [div_mul_cancel₀ _ hv1]; (simp; linarith)]
  have haff (a b : ℝ × ℝ) (t : ℝ) : planeCross p₀ (p₀ + v) (a + t • (b - a)) =
      (1 - t) * planeCross p₀ (p₀ + v) a + t * planeCross p₀ (p₀ + v) b := by
    simp only [hφ, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub,
      Prod.snd_add, Prod.smul_snd, Prod.snd_sub]; ring
  refine ⟨?_, Set.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2; linarith, ?_, ?_, ?_⟩
  · rw [hline]; ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  · intro a ha b hb _ p hp
    rcases (metricSegment_euclideanPlane_eq a b ▸ hp) with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [haff]
    rcases eq_or_lt_of_le ht0 with rfl | ht0' <;> [linarith; nlinarith]
  · intro a ha b hb _ p hp
    rcases (metricSegment_euclideanPlane_eq a b ▸ hp) with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [haff]
    rcases eq_or_lt_of_le ht0 with rfl | ht0' <;> [linarith; nlinarith]
  · intro a ha b hb; rw [hline]; simp only [Set.mem_ofPred_eq] at ha hb
    have hden : 0 < planeCross p₀ (p₀ + v) a - planeCross p₀ (p₀ + v) b := by linarith
    set t := planeCross p₀ (p₀ + v) a / (planeCross p₀ (p₀ + v) a - planeCross p₀ (p₀ + v) b)
    refine ⟨a + t • (b - a), ?_, ?_⟩
    · rw [metricSegment_euclideanPlane_eq]
      exact ⟨t, ⟨div_nonneg ha.le hden.le, (div_le_one hden).mpr (by linarith)⟩, rfl⟩
    · simp only [Set.mem_ofPred_eq, haff, t]
      have hne := hden.ne'; field_simp; ring

/-- Negative witness for `BirkhoffGeometry.IsHalfPlanePairFor`: setting both sides equal to the
entire complement of the $x$-axis violates disjointness and separation. -/
theorem not_isHalfPlanePairFor_compl_self :
    ¬ IsHalfPlanePairFor euclideanPlaneLines euclideanPlaneDist
      {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.2 ≠ 0} {p : ℝ × ℝ | p.2 ≠ 0} := by
  intro hh; have h1 : ((0 : ℝ), (1 : ℝ)) ∈ {p : ℝ × ℝ | p.2 ≠ 0} := by norm_num
  exact Set.disjoint_left.mp hh.2.1 h1 h1

/-- Positive witness for `BirkhoffGeometry.SatisfiesPlaneSeparation` on the Euclidean plane. -/
theorem satisfiesPlaneSeparation_euclideanPlane :
    SatisfiesPlaneSeparation euclideanPlaneLines euclideanPlaneDist := by
  intro l hl; rcases mem_euclideanPlaneLines_iff.mp hl with ⟨p₀, v, hv, rfl⟩
  exact ⟨_, _, isHalfPlanePairFor_paramLine p₀ hv⟩

/-- Positive witness for `BirkhoffGeometry.IsPaschGeometry` on the Euclidean plane. -/
theorem isPaschGeometry_euclideanPlane :
    IsPaschGeometry euclideanPlaneLines euclideanPlaneDist :=
  ⟨isMetricGeometry_euclideanPlane, satisfiesPlaneSeparation_euclideanPlane⟩

/-- Positive witness for `BirkhoffGeometry.SatisfiesPaschAxiom` on the Euclidean plane. -/
theorem satisfiesPaschAxiom_euclideanPlane :
    SatisfiesPaschAxiom euclideanPlaneLines euclideanPlaneDist :=
  (isMetricGeometry_euclideanPlane.satisfiesPlaneSeparation_iff_satisfiesPaschAxiom).mp
    satisfiesPlaneSeparation_euclideanPlane

/-- In the Euclidean plane, the strict sign sets of `BirkhoffGeometry.planeCross` $a$ $b$ form a
half-plane pair for `BirkhoffGeometry.lineThrough` through $a \neq b$. -/
lemma isHalfPlanePairFor_lineThrough_euclideanPlane {a b : ℝ × ℝ} (hab : a ≠ b) :
    IsHalfPlanePairFor euclideanPlaneLines euclideanPlaneDist
      (lineThrough euclideanPlaneLines a b)
      {p | 0 < planeCross a b p} {p | planeCross a b p < 0} := by
  have hp (p : ℝ × ℝ) : planeCross a (a + (b - a)) p = planeCross a b p := by
    simp only [planeCross_apply, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub]; ring
  have hh := isHalfPlanePairFor_paramLine a (sub_ne_zero.mpr hab.symm)
  rw [← lineThrough_euclideanPlaneLines_eq hab] at hh
  simpa only [hp] using hh

/-- In the Euclidean plane, $p$ and $q$ lie on the same side of the line through $a \neq b$ iff
the product of their `BirkhoffGeometry.planeCross` values is strictly positive. -/
lemma sameSide_lineThrough_iff_planeCross_mul_pos {a b p q : ℝ × ℝ} (hab : a ≠ b) :
    SameSide euclideanPlaneLines euclideanPlaneDist (lineThrough euclideanPlaneLines a b) p q ↔
      0 < planeCross a b p * planeCross a b q := by
  rw [(isHalfPlanePairFor_lineThrough_euclideanPlane hab).sameSide_iff
    isDistanceFunction_euclideanPlaneDist]
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ mul_pos h1 h2) (fun ⟨h1, h2⟩ ↦ mul_pos_of_neg_of_neg h1 h2),
    fun h ↦ (mul_pos_iff.mp h).imp id id⟩

/-- Positive witness for `BirkhoffGeometry.SameSide` on the Euclidean plane. -/
theorem sameSide_euclideanPlane_witness :
    SameSide euclideanPlaneLines euclideanPlaneDist
      (lineThrough euclideanPlaneLines (0, 0) (1, 0)) (0, 1) (1, 2) := by
  rw [sameSide_lineThrough_iff_planeCross_mul_pos (by norm_num)]; norm_num [planeCross_apply]

/-- Negative witness for `BirkhoffGeometry.SameSide` on the Euclidean plane. -/
theorem not_sameSide_euclideanPlane_witness :
    ¬ SameSide euclideanPlaneLines euclideanPlaneDist
      (lineThrough euclideanPlaneLines (0, 0) (1, 0)) (0, 1) (0, -1) := by
  rw [sameSide_lineThrough_iff_planeCross_mul_pos (by norm_num)]; norm_num [planeCross_apply]

/-- Positive witness for `BirkhoffGeometry.angleInterior` membership on the Euclidean plane. -/
theorem mem_angleInterior_euclideanPlane_witness :
    ((1 : ℝ), (1 : ℝ)) ∈
      angleInterior euclideanPlaneLines euclideanPlaneDist (0, 0) (1, 0) (0, 1) := by
  rw [mem_angleInterior_iff, sameSide_lineThrough_iff_planeCross_mul_pos (by norm_num),
    sameSide_lineThrough_iff_planeCross_mul_pos (by norm_num)]
  norm_num [planeCross_apply]

/-- Negative witness for `BirkhoffGeometry.angleInterior` membership on the Euclidean plane. -/
theorem notMem_angleInterior_euclideanPlane_witness :
    ((-1 : ℝ), (1 : ℝ)) ∉
      angleInterior euclideanPlaneLines euclideanPlaneDist (0, 0) (1, 0) (0, 1) := by
  rw [mem_angleInterior_iff, sameSide_lineThrough_iff_planeCross_mul_pos (by norm_num),
    sameSide_lineThrough_iff_planeCross_mul_pos (by norm_num)]
  norm_num [planeCross_apply]

private lemma not_metricBetween_bounded_xAxis {a w : ℝ × ℝ} (ha : a = (0, -1 / 2) ∨ a = (0, 1 / 2))
    (hw : MetricBetween euclideanPlaneLines boundedEuclideanPlaneDist a w (3, 1))
    (hwl : w.2 = 0) : False := by
  have hne : a ≠ (3, 1) := by rcases ha with rfl | rfl <;> norm_num
  have hwm := (areCollinear_iff_mem_lineThrough isIncidenceGeometry_euclideanPlaneLines hne w).mp
    hw.2.2.2.1.perm₂₃
  rw [lineThrough_euclideanPlaneLines_eq hne] at hwm
  rcases hwm with ⟨t, ht⟩
  have hx := congrArg Prod.fst ht; have hy := congrArg Prod.snd ht
  have hd_ge_one {p q : ℝ × ℝ} (h : 1 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) :
      boundedEuclideanPlaneDist p q = 1 := by
    rw [boundedEuclideanPlaneDist_apply, min_eq_left]
    rw [euclideanPlaneDist_apply]; exact Real.le_sqrt_of_sq_le (by linarith)
  rcases ha with rfl | rfl
  · have htval : t = 1 / 3 := by norm_num [hwl] at hy; linarith
    have hwval : w = (1, 0) := Prod.ext (by norm_num [htval] at hx; linarith) hwl
    subst hwval; have hsum := hw.2.2.2.2
    rw [hd_ge_one (by norm_num), hd_ge_one (by norm_num), hd_ge_one (by norm_num)] at hsum
    linarith
  · have htval : t = -1 := by norm_num [hwl] at hy; linarith
    have hwval : w = (-3, 0) := Prod.ext (by norm_num [htval] at hx; linarith) hwl
    subst hwval; have hsum := hw.2.2.2.2
    rw [hd_ge_one (by norm_num), hd_ge_one (by norm_num), hd_ge_one (by norm_num)] at hsum
    linarith

/-- Negative witness for `BirkhoffGeometry.SatisfiesPaschAxiom`: the bounded metric
$\min(1, d_{\mathrm{Euc}})$ on Euclidean lines fails Pasch's Axiom because segments of length
exceeding $1$ have empty open metric interior. -/
theorem not_satisfiesPaschAxiom_boundedEuclideanPlaneDist :
    ¬ SatisfiesPaschAxiom euclideanPlaneLines boundedEuclideanPlaneDist := by
  intro hPasch
  have hnc : ¬ AreCollinear euclideanPlaneLines (0, -1 / 2) (0, 1 / 2) (3, 1) :=
    fun hcol ↦ by have h0 := planeCross_eq_zero_iff_areCollinear.mpr hcol; norm_num at h0
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ openMetricSegment euclideanPlaneLines boundedEuclideanPlaneDist
      (0, -1 / 2) (0, 1 / 2) ∩ {p | p.2 = 0} := by
    refine ⟨metricBetween_iff.mpr ⟨by norm_num, by norm_num, by norm_num,
      ⟨{p | ∃ t : ℝ, p = (0, -1 / 2) + t • (0, 1)},
        paramLine_mem_euclideanPlaneLines (0, -1 / 2) (by norm_num), ⟨0, by ext <;> norm_num⟩,
        ⟨1 / 2, by ext <;> norm_num⟩, ⟨1, by ext <;> norm_num⟩⟩, ?_⟩, rfl⟩
    have hd1 : euclideanPlaneDist (0, -1 / 2) (0, 0) = 1 / 2 := by
      rw [euclideanPlaneDist_apply, show ((0 : ℝ) - 0) ^ 2 + (-1 / 2 - 0) ^ 2 = (1 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
    have hd2 : euclideanPlaneDist (0, 0) (0, 1 / 2) = 1 / 2 := by
      rw [euclideanPlaneDist_apply, show ((0 : ℝ) - 0) ^ 2 + (0 - 1 / 2) ^ 2 = (1 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
    have hd3 : euclideanPlaneDist (0, -1 / 2) (0, 1 / 2) = 1 := by
      rw [euclideanPlaneDist_apply, show ((0 : ℝ) - 0) ^ 2 + (-1 / 2 - 1 / 2) ^ 2 = 1 ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
    simp only [boundedEuclideanPlaneDist_apply, hd1, hd2, hd3]; norm_num
  rcases hPasch (0, -1 / 2) (0, 1 / 2) (3, 1) hnc {p | p.2 = 0} xAxis_mem_euclideanPlaneLines
      (by norm_num [Set.mem_ofPred_eq]) (by norm_num [Set.mem_ofPred_eq])
      (by norm_num [Set.mem_ofPred_eq]) ⟨(0, 0), h0⟩ with ⟨w, hw, hwl⟩ | ⟨w, hw, hwl⟩
  · exact not_metricBetween_bounded_xAxis (Or.inl rfl) (mem_openMetricSegment_iff.mp hw) hwl
  · exact not_metricBetween_bounded_xAxis (Or.inr rfl) (mem_openMetricSegment_iff.mp hw) hwl

/-- Negative witness for `BirkhoffGeometry.SatisfiesPlaneSeparation`: the bounded metric
$\min(1, d_{\mathrm{Euc}})$ on Euclidean lines fails the Plane Separation Axiom. -/
theorem not_satisfiesPlaneSeparation_boundedEuclideanPlaneDist :
    ¬ SatisfiesPlaneSeparation euclideanPlaneLines boundedEuclideanPlaneDist :=
  fun hPSA ↦ not_satisfiesPaschAxiom_boundedEuclideanPlaneDist
    (hPSA.satisfiesPaschAxiom isDistanceFunction_boundedEuclideanPlaneDist)

/-- Negative witness for `BirkhoffGeometry.IsPaschGeometry` on $\mathbb{R} \times \mathbb{R}$. -/
theorem not_isPaschGeometry_boundedEuclideanPlaneDist :
    ¬ IsPaschGeometry euclideanPlaneLines boundedEuclideanPlaneDist :=
  fun hP ↦ not_satisfiesPlaneSeparation_boundedEuclideanPlaneDist hP.satisfiesPlaneSeparation

end EuclideanHalfPlanes

end BirkhoffGeometry
