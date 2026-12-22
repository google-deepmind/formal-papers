module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.MetricSpace.Length

/-!
# Metric Projections, Unit-Speed Geodesics, and Thin Metric Spaces

This module develops nearest-point metric projections, unit-speed metric segments, rays, lines,
and divergent rays, together with $(R, D)$-thin metric spaces ($R \ge 20 D > 0$) following
Kapovitch–Wilking and Cucinotta–Mondino:
- Nearest-point projections `Metric.metricProj`, subset projections `Metric.metricProjImage`, and
  projection fibers `Metric.metricProjPreimage`, with closedness, proper-space nonemptiness, subset
  restriction identities, and boundedness of projected bounded sets.
- Unit-speed `Metric.IsMetricSegment`, `Metric.IsMetricRay`, `Metric.IsMetricLine`, and
  `Metric.AreDivergentRays`, bridged to `TauCeti.IsGeodesicSegment` / `TauCeti.IsGeodesicSpace`
  (`Metric.exists_isMetricSegment_endpoints`) and `AddCircle` arcs.
- $(R, D)$-thin spaces `Metric.IsThinSpace`, monotonicity, ray interior bounds, and global
  $D$-neighborhood bounds around metric lines and large isometric `AddCircle`s.
- Closedness of `{x | (metricProj C₂ x ∩ C₁).Nonempty}`
  (`Metric.isClosed_setOf_nonempty_metricProj_inter`) and all three parts of the $3D$-net continuity
  lemma for projections onto segments and rays, plus positive and negative thinness witnesses on
  $\mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Metric.metricProj`, `Metric.metricProjImage`, `Metric.metricProjPreimage`
- `Metric.IsMetricSegment`, `Metric.IsMetricRay`, `Metric.IsMetricLine`, `Metric.AreDivergentRays`,
  `Metric.exists_isMetricSegment_endpoints`
- `Metric.IsThinSpace`, `Metric.IsThinSpace.infDist_range_lt_of_isMetricLine`,
  `Metric.IsThinSpace.infDist_range_lt_of_isometry_addCircle`
- `Metric.isClosed_setOf_nonempty_metricProj_inter`
- `Metric.IsThinSpace.metricProjImage_net_segment_of_boundary`,
  `Metric.IsThinSpace.metricProjImage_net_segment_of_interior`,
  `Metric.IsThinSpace.metricProjImage_net_ray`
- `Metric.isThinSpace_real`, `Metric.not_isThinSpace_euclideanFinTwo`

## References

* Alessandro Cucinotta, Andrea Mondino, *On manifolds with almost non-negative Ricci curvature
  and integrally-positive $k^{th}$-scalar curvature*, arXiv:2504.06865 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Metric

/-! ### Metric projections, image projections, and projection fibers -/

section MetricProjPseudo

variable {X : Type*} [PseudoMetricSpace X]

/-- The nearest-point metric projection $\pi_K(x) = \{y \in K \mid d(x, y) = d(x, K)\}$ onto `K`. -/
def metricProj (K : Set X) (x : X) : Set X := {y ∈ K | dist x y = Metric.infDist x K}

/-- Definitional unfolding of `Metric.metricProj`. -/
theorem metricProj_def (K : Set X) (x : X) :
    metricProj K x = {y ∈ K | dist x y = Metric.infDist x K} := by rfl

/-- Membership characterization for `Metric.metricProj`. -/
@[simp, grind =]
theorem mem_metricProj_iff {K : Set X} {x y : X} :
    y ∈ metricProj K x ↔ y ∈ K ∧ dist x y = Metric.infDist x K := by rfl

/-- Every point of $\pi_K(x)$ belongs to $K$. -/
theorem metricProj_subset (K : Set X) (x : X) : metricProj K x ⊆ K := fun _ hy ↦ hy.1

/-- The metric projection onto the empty set is empty. -/
@[simp]
theorem metricProj_empty (x : X) : metricProj (∅ : Set X) x = ∅ := by ext; simp

/-- Any point $y \in \pi_K(x)$ realizes the infimal distance $d(x, K)$. -/
theorem dist_eq_infDist_of_mem_metricProj {K : Set X} {x y : X} (hy : y ∈ metricProj K x) :
    dist x y = Metric.infDist x K := hy.2

/-- The infimal distance $d(x, K)$ is bounded above by $d(x, y)$ for $y \in \pi_K(x)$. -/
theorem infDist_le_dist_of_mem_metricProj {K : Set X} {x y : X} (hy : y ∈ metricProj K x) :
    Metric.infDist x K ≤ dist x y := infDist_le_dist_of_mem hy.1

/-- Any $y \in \pi_K(x)$ minimizes distance from $x$ among all points of $K$. -/
theorem dist_le_of_mem_metricProj {K : Set X} {x y z : X} (hy : y ∈ metricProj K x)
    (hz : z ∈ K) : dist x y ≤ dist x z := hy.2 ▸ infDist_le_dist_of_mem hz

/-- A point $y \in K$ minimizing $z \mapsto d(x, z)$ over $K$ belongs to $\pi_K(x)$. -/
theorem mem_metricProj_of_forall_dist_le {K : Set X} {x y : X} (hy : y ∈ K)
    (hmin : ∀ z ∈ K, dist x y ≤ dist x z) : y ∈ metricProj K x :=
  ⟨hy, le_antisymm ((le_infDist ⟨y, hy⟩).2 hmin) (infDist_le_dist_of_mem hy)⟩

/-- If $K$ is closed, then $\pi_K(x)$ is closed for every $x \in X$. -/
theorem isClosed_metricProj {K : Set X} (hK : IsClosed K) (x : X) : IsClosed (metricProj K x) :=
  hK.inter (isClosed_eq (by fun_prop) continuous_const)

/-- If $K$ is compact and nonempty, then $\pi_K(x)$ is nonempty for every $x \in X$. -/
theorem nonempty_metricProj_of_isCompact {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    (x : X) : (metricProj K x).Nonempty :=
  let ⟨y, hyK, hyd⟩ := hK.exists_infDist_eq_dist hne x; ⟨y, hyK, hyd.symm⟩

/-- In a proper space, if $K$ is closed and nonempty, then $\pi_K(x)$ is nonempty for every $x$. -/
theorem nonempty_metricProj_of_isClosed [ProperSpace X] {K : Set X} (hK : IsClosed K)
    (hne : K.Nonempty) (x : X) : (metricProj K x).Nonempty :=
  let ⟨y, hyK, hyd⟩ := hK.exists_infDist_eq_dist hne x; ⟨y, hyK, hyd.symm⟩

/-- Every point $x \in K$ belongs to its own metric projection $\pi_K(x)$. -/
theorem mem_metricProj_self {K : Set X} {x : X} (hx : x ∈ K) : x ∈ metricProj K x :=
  ⟨hx, by rw [dist_self, infDist_zero_of_mem hx]⟩

/-- If $K_1 \subseteq K_2$, any projection onto $K_2$ lying in $K_1$ also projects onto $K_1$. -/
theorem metricProj_inter_subset {K₁ K₂ : Set X} (hsub : K₁ ⊆ K₂) (x : X) :
    metricProj K₂ x ∩ K₁ ⊆ metricProj K₁ x := fun _ ⟨hy₂, hy₁⟩ ↦
  mem_metricProj_of_forall_dist_le hy₁ fun _ hz ↦ dist_le_of_mem_metricProj hy₂ (hsub hz)

/-- If $K_1 \subseteq K_2$ and $\pi_{K_2}(x)$ meets $K_1$, then $d(x, K_1) = d(x, K_2)$. -/
theorem infDist_eq_of_nonempty_metricProj_inter {K₁ K₂ : Set X} (hsub : K₁ ⊆ K₂) {x : X}
    (hne : (metricProj K₂ x ∩ K₁).Nonempty) : Metric.infDist x K₁ = Metric.infDist x K₂ := by
  obtain ⟨y, hy₂, hy₁⟩ := hne
  exact le_antisymm (hy₂.2 ▸ infDist_le_dist_of_mem hy₁)
    (infDist_le_infDist_of_subset hsub ⟨y, hy₁⟩)

/-- If $K_1 \subseteq K_2$ and $\emptyset \neq \pi_{K_2}(x) \subseteq K_1$, then
$\pi_{K_1}(x) = \pi_{K_2}(x)$. -/
theorem metricProj_eq_of_subset {K₁ K₂ : Set X} (hsub : K₁ ⊆ K₂) {x : X}
    (hne : (metricProj K₂ x).Nonempty) (hproj : metricProj K₂ x ⊆ K₁) :
    metricProj K₁ x = metricProj K₂ x := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hd := infDist_eq_of_nonempty_metricProj_inter hsub ⟨y₀, hy₀, hproj hy₀⟩
  ext y; exact ⟨fun hy ↦ ⟨hsub hy.1, hy.2.trans hd⟩, fun hy ↦ ⟨hproj hy, hy.2.trans hd.symm⟩⟩

/-- The metric projection $\pi_K(A) = \bigcup_{x \in A} \pi_K(x)$ of a subset `A` onto `K`. -/
def metricProjImage (K A : Set X) : Set X := ⋃ x ∈ A, metricProj K x

/-- Definitional unfolding of `Metric.metricProjImage`. -/
theorem metricProjImage_def (K A : Set X) :
    metricProjImage K A = ⋃ x ∈ A, metricProj K x := by rfl

/-- Membership characterization for `Metric.metricProjImage`. -/
@[simp, grind =]
theorem mem_metricProjImage_iff {K A : Set X} {y : X} :
    y ∈ metricProjImage K A ↔ ∃ x ∈ A, y ∈ metricProj K x := by
  simp only [metricProjImage, mem_iUnion, exists_prop]

/-- Every projected point in $\pi_K(A)$ lies in $K$. -/
theorem metricProjImage_subset (K A : Set X) : metricProjImage K A ⊆ K :=
  iUnion₂_subset fun x _ ↦ metricProj_subset K x

/-- Monotonicity of $\pi_K(A)$ in the projected set $A$. -/
theorem metricProjImage_mono_right {K A B : Set X} (h : A ⊆ B) :
    metricProjImage K A ⊆ metricProjImage K B := biUnion_subset_biUnion_left h

/-- The metric projection $\pi_K(A)$ of any bounded subset $A$ onto any subset $K$ is bounded. -/
theorem isBounded_metricProjImage (K : Set X) {A : Set X} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (metricProjImage K A) := by
  rcases (metricProjImage K A).eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
  · exact hemp ▸ Bornology.isBounded_empty
  obtain ⟨x₀, -, hy₀_proj⟩ := mem_metricProjImage_iff.1 hy₀
  obtain ⟨M, hM⟩ := hA.subset_closedBall x₀
  refine (isBounded_closedBall (x := x₀) (r := 2 * M + dist x₀ y₀)).subset fun y hy ↦ ?_
  obtain ⟨x, hxA, hy_proj⟩ := mem_metricProjImage_iff.1 hy
  have hx_le : dist x x₀ ≤ M := mem_closedBall.1 (hM hxA)
  have hxy : dist x y ≤ M + dist x₀ y₀ :=
    (dist_le_of_mem_metricProj hy_proj hy₀_proj.1).trans
      ((dist_triangle x x₀ y₀).trans (by linarith))
  rw [mem_closedBall]; linarith [dist_triangle y x x₀, dist_comm y x]

/-- The metric projection fiber $\pi_K^{-1}(y) = \{x \in X \mid y \in \pi_K(x)\}$. -/
def metricProjPreimage (K : Set X) (y : X) : Set X := {x : X | y ∈ metricProj K x}

/-- Definitional unfolding of `Metric.metricProjPreimage`. -/
theorem metricProjPreimage_def (K : Set X) (y : X) :
    metricProjPreimage K y = {x : X | y ∈ metricProj K x} := by rfl

/-- Membership characterization for `Metric.metricProjPreimage`. -/
@[simp, grind =]
theorem mem_metricProjPreimage_iff {K : Set X} {y x : X} :
    x ∈ metricProjPreimage K y ↔ y ∈ metricProj K x := by rfl

/-- Every $y \in K$ belongs to its own projection fiber $\pi_K^{-1}(y)$. -/
theorem self_mem_metricProjPreimage {K : Set X} {y : X} (hy : y ∈ K) :
    y ∈ metricProjPreimage K y := mem_metricProj_self hy

/-- For any subset $K \subseteq X$ and any $y \in X$, $\pi_K^{-1}(y)$ is closed in $X$. -/
theorem isClosed_metricProjPreimage (K : Set X) (y : X) : IsClosed (metricProjPreimage K y) := by
  by_cases hy : y ∈ K
  · have h_eq : metricProjPreimage K y = {x : X | dist x y = Metric.infDist x K} := by
      ext x; simp [hy]
    exact h_eq ▸ isClosed_eq (by fun_prop) (continuous_infDist_pt K)
  · have h_eq : metricProjPreimage K y = ∅ := by ext; simp [hy]
    exact h_eq ▸ isClosed_empty

end MetricProjPseudo

section MetricProjMetric

variable {X : Type*} [MetricSpace X]

/-- In a metric space, the metric projection of any $x \in K$ onto $K$ is $\{x\}$. -/
theorem metricProj_eq_singleton_of_mem {K : Set X} {x : X} (hx : x ∈ K) :
    metricProj K x = {x} := by
  ext y; simp only [mem_metricProj_iff, mem_singleton_iff, infDist_zero_of_mem hx, dist_eq_zero]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ hx, h.symm⟩⟩

end MetricProjMetric

/-! ### Unit-speed metric segments, rays, lines, and divergent rays -/

section GeodesicsPseudo

variable {X : Type*} [PseudoMetricSpace X]

/-- `IsMetricSegment r L` states that $L \ge 0$ and $d(r(s), r(t)) = |s - t|$ for all
$s, t \in [0, L]$. -/
def IsMetricSegment (r : ℝ → X) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, dist (r s) (r t) = |s - t|

/-- Definitional unfolding of `Metric.IsMetricSegment`. -/
theorem isMetricSegment_def (r : ℝ → X) (L : ℝ) :
    IsMetricSegment r L =
      (0 ≤ L ∧ ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, dist (r s) (r t) = |s - t|) := by rfl

/-- Characterization of `Metric.IsMetricSegment`. -/
@[grind =]
theorem isMetricSegment_iff {r : ℝ → X} {L : ℝ} :
    IsMetricSegment r L ↔
      0 ≤ L ∧ ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, dist (r s) (r t) = |s - t| := by rfl

/-- The length parameter $L$ of a metric segment is nonnegative. -/
theorem IsMetricSegment.nonneg {r : ℝ → X} {L : ℝ} (h : IsMetricSegment r L) : 0 ≤ L := h.1

/-- Distance identity along a metric segment on $[0, L]$. -/
theorem IsMetricSegment.dist_eq {r : ℝ → X} {L : ℝ} (h : IsMetricSegment r L) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 L) (ht : t ∈ Set.Icc 0 L) : dist (r s) (r t) = |s - t| := h.2 s hs t ht

/-- The distance between the endpoints $r(0)$ and $r(L)$ of a metric segment equals $L$. -/
theorem IsMetricSegment.dist_endpoints {r : ℝ → X} {L : ℝ} (h : IsMetricSegment r L) :
    dist (r 0) (r L) = L := by
  rw [h.dist_eq ⟨le_rfl, h.nonneg⟩ ⟨h.nonneg, le_rfl⟩, zero_sub, abs_neg, abs_of_nonneg h.nonneg]

/-- A metric segment is continuous on $[0, L]$. -/
theorem IsMetricSegment.continuousOn {r : ℝ → X} {L : ℝ} (h : IsMetricSegment r L) :
    ContinuousOn r (Set.Icc 0 L) :=
  (LipschitzOnWith.of_dist_le_mul (K := 1) fun _ hs _ ht ↦ by
    rw [h.dist_eq hs ht, NNReal.coe_one, one_mul, Real.dist_eq]).continuousOn

/-- The image $r([0, L])$ of a metric segment is compact. -/
theorem IsMetricSegment.isCompact_image {r : ℝ → X} {L : ℝ} (h : IsMetricSegment r L) :
    IsCompact (r '' Set.Icc 0 L) := isCompact_Icc.image_of_continuousOn h.continuousOn

/-- The metric projection onto the image of any metric segment is nonempty at every point. -/
theorem IsMetricSegment.nonempty_metricProj {r : ℝ → X} {L : ℝ} (h : IsMetricSegment r L)
    (x : X) : (metricProj (r '' Set.Icc 0 L) x).Nonempty :=
  nonempty_metricProj_of_isCompact h.isCompact_image ⟨r 0, 0, ⟨le_rfl, h.nonneg⟩, rfl⟩ x

/-- Reversing a metric segment via $t \mapsto r(L - t)$ yields a metric segment of length $L$. -/
theorem IsMetricSegment.reverse {r : ℝ → X} {L : ℝ} (h : IsMetricSegment r L) :
    IsMetricSegment (fun t ↦ r (L - t)) L :=
  ⟨h.nonneg, fun _ hs _ ht ↦ by
    rw [h.dist_eq ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_sub_cancel_left, abs_sub_comm]⟩

/-- Restricting and shifting a metric segment to $[a, b] \subseteq [0, L]$ gives a metric segment
$t \mapsto r(a + t)$ of length $b - a$. -/
theorem IsMetricSegment.subsegment {r : ℝ → X} {L a b : ℝ} (h : IsMetricSegment r L)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    IsMetricSegment (fun t ↦ r (a + t)) (b - a) :=
  ⟨sub_nonneg.2 hab, fun _ hs _ ht ↦ by
    rw [h.dist_eq ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_add_left_eq_sub]⟩

/-- Post-composing a metric segment with an isometry preserves `IsMetricSegment`. -/
theorem IsMetricSegment.comp_isometry {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    {r : ℝ → X} {L : ℝ} (h : IsMetricSegment r L) (hf : Isometry f) :
    IsMetricSegment (f ∘ r) L :=
  ⟨h.nonneg, fun _ hs _ ht ↦ (hf.dist_eq _ _).trans (h.dist_eq hs ht)⟩

/-- `IsMetricRay r` states that $d(r(s), r(t)) = |s - t|$ for all $s \ge 0$ and $t \ge 0$. -/
def IsMetricRay (r : ℝ → X) : Prop := ∀ s ≥ 0, ∀ t ≥ 0, dist (r s) (r t) = |s - t|

/-- Definitional unfolding of `Metric.IsMetricRay`. -/
theorem isMetricRay_def (r : ℝ → X) :
    IsMetricRay r = (∀ s ≥ 0, ∀ t ≥ 0, dist (r s) (r t) = |s - t|) := by rfl

/-- Characterization of `Metric.IsMetricRay`. -/
@[grind =]
theorem isMetricRay_iff {r : ℝ → X} :
    IsMetricRay r ↔ ∀ s ≥ 0, ∀ t ≥ 0, dist (r s) (r t) = |s - t| := by rfl

/-- Distance identity along a metric ray for nonnegative parameters. -/
theorem IsMetricRay.dist_eq {r : ℝ → X} (hr : IsMetricRay r) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (r s) (r t) = |s - t| := hr s hs t ht

/-- A metric ray is continuous on $[0, \infty)$. -/
theorem IsMetricRay.continuousOn {r : ℝ → X} (hr : IsMetricRay r) :
    ContinuousOn r (Set.Ici 0) :=
  (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht ↦ by
    rw [hr s hs t ht, NNReal.coe_one, one_mul, Real.dist_eq]).continuousOn

/-- Truncating a metric ray to $[0, L]$ ($L \ge 0$) produces a metric segment of length $L$. -/
theorem IsMetricRay.isMetricSegment_of_nonneg {r : ℝ → X} (hr : IsMetricRay r) {L : ℝ}
    (hL : 0 ≤ L) : IsMetricSegment r L := ⟨hL, fun s hs t ht ↦ hr s hs.1 t ht.1⟩

/-- Shifting a metric ray forward by $a \ge 0$ produces another metric ray. -/
theorem IsMetricRay.shift {r : ℝ → X} (hr : IsMetricRay r) {a : ℝ} (ha : 0 ≤ a) :
    IsMetricRay (fun t ↦ r (a + t)) := fun s hs t ht ↦ by
  rw [hr (a + s) (add_nonneg ha hs) (a + t) (add_nonneg ha ht), add_sub_add_left_eq_sub]

/-- Every projection of $x$ onto a metric ray $r$ lies in $r([0, 2 d(x, r(0))])$. -/
theorem IsMetricRay.metricProj_subset_image_Icc {r : ℝ → X} (hr : IsMetricRay r) (x : X) :
    metricProj (r '' Set.Ici 0) x ⊆ r '' Set.Icc 0 (2 * dist x (r 0)) := by
  rintro _ ⟨⟨s, hs, rfl⟩, hdist⟩
  have hrs : r s ∈ metricProj (r '' Set.Ici 0) x := ⟨⟨s, hs, rfl⟩, hdist⟩
  have hd_le : dist x (r s) ≤ dist x (r 0) := dist_le_of_mem_metricProj hrs ⟨0, le_rfl, rfl⟩
  have h0s : s = dist (r 0) (r s) := by rw [hr 0 le_rfl s hs, zero_sub, abs_neg, abs_of_nonneg hs]
  exact ⟨s, ⟨hs, by linarith [dist_triangle (r 0) x (r s), dist_comm (r 0) x]⟩, rfl⟩

/-- The metric projection onto the image of any metric ray is nonempty at every point. -/
theorem IsMetricRay.nonempty_metricProj {r : ℝ → X} (hr : IsMetricRay r) (x : X) :
    (metricProj (r '' Set.Ici 0) x).Nonempty := by
  set M : ℝ := 2 * dist x (r 0)
  have hM : 0 ≤ M := by positivity
  obtain ⟨y, hy_seg⟩ := (hr.isMetricSegment_of_nonneg hM).nonempty_metricProj x
  refine ⟨y, mem_metricProj_of_forall_dist_le ?_ fun z hz ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := hy_seg.1; exact ⟨s, hs.1, rfl⟩
  · obtain ⟨s, hs, rfl⟩ := hz
    rcases le_or_gt s M with hsM | hsM
    · exact dist_le_of_mem_metricProj hy_seg ⟨s, ⟨hs, hsM⟩, rfl⟩
    · have hy0 : dist x y ≤ dist x (r 0) :=
        dist_le_of_mem_metricProj hy_seg ⟨0, ⟨le_rfl, hM⟩, rfl⟩
      have h0s : s = dist (r 0) (r s) := by
        rw [hr 0 le_rfl s hs, zero_sub, abs_neg, abs_of_nonneg hs]
      linarith [dist_triangle (r 0) x (r s), dist_comm (r 0) x]

/-- `IsMetricLine r` states that $d(r(s), r(t)) = |s - t|$ for all $s, t \in \mathbb{R}$. -/
def IsMetricLine (r : ℝ → X) : Prop := ∀ s t : ℝ, dist (r s) (r t) = |s - t|

/-- Definitional unfolding of `Metric.IsMetricLine`. -/
theorem isMetricLine_def (r : ℝ → X) :
    IsMetricLine r = (∀ s t : ℝ, dist (r s) (r t) = |s - t|) := by rfl

/-- Characterization of `Metric.IsMetricLine`. -/
@[grind =]
theorem isMetricLine_iff {r : ℝ → X} :
    IsMetricLine r ↔ ∀ s t : ℝ, dist (r s) (r t) = |s - t| := by rfl

/-- A map $r : \mathbb{R} \to X$ is a metric line if and only if it is an isometry. -/
@[simp, grind =]
theorem isMetricLine_iff_isometry {r : ℝ → X} : IsMetricLine r ↔ Isometry r := by
  simp only [IsMetricLine, isometry_iff_dist_eq, Real.dist_eq]

/-- Every metric line is an isometric embedding $\mathbb{R} \to X$. -/
theorem IsMetricLine.isometry {r : ℝ → X} (hr : IsMetricLine r) : Isometry r :=
  isMetricLine_iff_isometry.1 hr

/-- Every metric line restricts to a metric ray on $[0, \infty)$. -/
theorem IsMetricLine.isMetricRay {r : ℝ → X} (hr : IsMetricLine r) : IsMetricRay r :=
  fun s _ t _ ↦ hr s t

/-- Reversing the orientation $t \mapsto r(-t)$ of a metric line yields a metric line. -/
theorem IsMetricLine.reverse {r : ℝ → X} (hr : IsMetricLine r) :
    IsMetricLine (fun t ↦ r (-t)) := fun s t ↦ by rw [hr (-s) (-t), neg_sub_neg, abs_sub_comm]

/-- Shifting a metric line by $a \in \mathbb{R}$ yields a metric line. -/
theorem IsMetricLine.shift {r : ℝ → X} (hr : IsMetricLine r) (a : ℝ) :
    IsMetricLine (fun t ↦ r (a + t)) :=
  fun s t ↦ by rw [hr (a + s) (a + t), add_sub_add_left_eq_sub]

/-- Shifting a metric line by $a$ and restricting to $[0, L]$ ($L \ge 0$) gives a metric segment. -/
theorem IsMetricLine.isMetricSegment_shift {r : ℝ → X} (hr : IsMetricLine r) (a : ℝ) {L : ℝ}
    (hL : 0 ≤ L) : IsMetricSegment (fun t ↦ r (a + t)) L :=
  (hr.shift a).isMetricRay.isMetricSegment_of_nonneg hL

/-- The metric projection onto the range of any metric line is nonempty at every point. -/
theorem IsMetricLine.nonempty_metricProj {r : ℝ → X} (hr : IsMetricLine r) (x : X) :
    (metricProj (Set.range r) x).Nonempty := by
  set M : ℝ := 2 * dist x (r 0)
  have hM : 0 ≤ 2 * M := by positivity
  obtain ⟨y, hy_seg⟩ := (hr.isMetricSegment_shift (-M) hM).nonempty_metricProj x
  refine ⟨y, mem_metricProj_of_forall_dist_le ?_ fun z hz ↦ ?_⟩
  · obtain ⟨s, -, rfl⟩ := hy_seg.1; exact ⟨-M + s, rfl⟩
  · obtain ⟨t, rfl⟩ := hz
    rcases le_or_gt |t| M with htM | htM
    · obtain ⟨ht_lo, ht_hi⟩ := abs_le.1 htM
      refine dist_le_of_mem_metricProj hy_seg ⟨t + M, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp; ring_nf
    · have hy0 : dist x y ≤ dist x (r 0) := by
        refine dist_le_of_mem_metricProj hy_seg ⟨M, ⟨by positivity, by linarith⟩, ?_⟩
        dsimp; ring_nf
      have h0t : |t| = dist (r 0) (r t) := by rw [hr 0 t, zero_sub, abs_neg]
      linarith [dist_triangle (r 0) x (r t), dist_comm (r 0) x]

/-- Two metric rays $r_1, r_2$ are *divergent* if
$\limsup_{t \to +\infty} d(r_1(t), r_2(t)) = +\infty$, formulated via unboundedness of
$t \mapsto d(r_1(t), r_2(t))$ along `Filter.atTop`. -/
def AreDivergentRays (r₁ r₂ : ℝ → X) : Prop :=
  IsMetricRay r₁ ∧ IsMetricRay r₂ ∧
    ¬ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℝ ↦ dist (r₁ t) (r₂ t))

/-- Definitional unfolding of `Metric.AreDivergentRays`. -/
theorem areDivergentRays_def (r₁ r₂ : ℝ → X) :
    AreDivergentRays r₁ r₂ =
      (IsMetricRay r₁ ∧ IsMetricRay r₂ ∧
        ¬ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℝ ↦ dist (r₁ t) (r₂ t))) := by rfl

/-- Characterization of `Metric.AreDivergentRays`. -/
@[grind =]
theorem areDivergentRays_iff {r₁ r₂ : ℝ → X} :
    AreDivergentRays r₁ r₂ ↔
      IsMetricRay r₁ ∧ IsMetricRay r₂ ∧
        ¬ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℝ ↦ dist (r₁ t) (r₂ t)) := by rfl

/-- Symmetry of `Metric.AreDivergentRays`. -/
theorem AreDivergentRays.symm {r₁ r₂ : ℝ → X} (h : AreDivergentRays r₁ r₂) :
    AreDivergentRays r₂ r₁ :=
  ⟨h.2.1, h.1, fun hb ↦ h.2.2 (by simpa only [dist_comm] using hb)⟩

/-- Quantifier characterization of `Metric.AreDivergentRays`: for every $C, T \in \mathbb{R}$
there exists $t \ge T$ with $C < d(r_1(t), r_2(t))$. -/
theorem areDivergentRays_iff_forall_exists_gt {r₁ r₂ : ℝ → X} :
    AreDivergentRays r₁ r₂ ↔
      IsMetricRay r₁ ∧ IsMetricRay r₂ ∧ ∀ C T : ℝ, ∃ t ≥ T, C < dist (r₁ t) (r₂ t) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [IsBoundedUnder, IsBounded, eventually_map, eventually_atTop]; push Not; rfl

/-- Equivalence of `Metric.AreDivergentRays` with the extended-real upper limit
$\limsup_{t \to +\infty} d(r_1(t), r_2(t)) = +\infty$. -/
theorem areDivergentRays_iff_limsup_ereal_eq_top {r₁ r₂ : ℝ → X} :
    AreDivergentRays r₁ r₂ ↔
      IsMetricRay r₁ ∧ IsMetricRay r₂ ∧
        Filter.limsup (fun t : ℝ ↦ (dist (r₁ t) (r₂ t) : EReal)) Filter.atTop = ⊤ := by
  rw [areDivergentRays_iff_forall_exists_gt]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [limsup_eq, sInf_eq_top]
  simp only [eventually_atTop, Set.mem_ofPred_eq]
  refine ⟨fun h a ⟨T, hT⟩ ↦ ?_, fun h C T ↦ ?_⟩
  · induction a with
    | bot => exact absurd (hT T le_rfl) (not_le_of_gt (EReal.bot_lt_coe _))
    | coe c =>
      obtain ⟨t, htT, hct⟩ := h c T
      exact absurd (EReal.coe_le_coe_iff.1 (hT t htT)) (not_le_of_gt hct)
    | top => rfl
  · by_contra! hle
    exact EReal.coe_ne_top C (h (C : EReal) ⟨T, fun t ht ↦ EReal.coe_le_coe_iff.2 (hle t ht)⟩)

/-- Divergent rays admit a strictly increasing sequence $0 \le u_n \to +\infty$ along which
$d(r_1(u_n), r_2(u_n)) \to +\infty$. -/
theorem AreDivergentRays.exists_strictMono_tendsto {r₁ r₂ : ℝ → X}
    (h : AreDivergentRays r₁ r₂) :
    ∃ u : ℕ → ℝ, (∀ n, 0 ≤ u n) ∧ StrictMono u ∧
      Tendsto u atTop atTop ∧
      Tendsto (fun n ↦ dist (r₁ (u n)) (r₂ (u n))) atTop atTop := by
  classical
  have hunb := (areDivergentRays_iff_forall_exists_gt.1 h).2.2
  let step : ℕ → ℝ → ℝ := fun n prev ↦ Classical.choose (hunb n (max 0 (prev + 1)))
  have hstep : ∀ n prev, max 0 (prev + 1) ≤ step n prev ∧
      (n : ℝ) < dist (r₁ (step n prev)) (r₂ (step n prev)) :=
    fun n prev ↦ Classical.choose_spec (hunb n (max 0 (prev + 1)))
  let u : ℕ → ℝ := fun n ↦ Nat.rec (step 0 0) (fun k acc ↦ step (k + 1) acc) n
  have hu_ge : ∀ n, 0 ≤ u n := fun n ↦ by
    cases n with
    | zero => exact (le_max_left (0 : ℝ) (0 + 1)).trans (hstep 0 0).1
    | succ k => exact (le_max_left (0 : ℝ) (u k + 1)).trans (hstep (k + 1) (u k)).1
  have hu_succ : ∀ n, u n + 1 ≤ u (n + 1) :=
    fun n ↦ (le_max_right 0 (u n + 1)).trans (hstep (n + 1) (u n)).1
  have hu_nat : ∀ n : ℕ, (n : ℝ) ≤ u n := fun n ↦ by
    induction n with
    | zero => simpa using hu_ge 0
    | succ k ih => push_cast; linarith [hu_succ k]
  have hu_dist : ∀ n : ℕ, (n : ℝ) < dist (r₁ (u n)) (r₂ (u n)) := fun n ↦ by
    cases n with
    | zero => exact (hstep 0 0).2
    | succ k => exact (hstep (k + 1) (u k)).2
  exact ⟨u, hu_ge, strictMono_nat_of_lt_succ fun n ↦ by linarith [hu_succ n],
    tendsto_atTop_mono hu_nat tendsto_natCast_atTop_atTop,
    tendsto_atTop_mono (fun n ↦ (hu_dist n).le) tendsto_natCast_atTop_atTop⟩

end GeodesicsPseudo

section GeodesicsMetric

variable {X : Type*} [MetricSpace X]

/-- In a metric space, the image $r([0, L])$ of any metric segment is closed. -/
theorem IsMetricSegment.isClosed_image {r : ℝ → X} {L : ℝ} (h : IsMetricSegment r L) :
    IsClosed (r '' Set.Icc 0 L) := h.isCompact_image.isClosed

/-- In any metric space, the image $r([0, \infty))$ of a metric ray is closed. -/
theorem IsMetricRay.isClosed_image {r : ℝ → X} (hr : IsMetricRay r) :
    IsClosed (r '' Set.Ici 0) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hy
  choose s hs hrs using hu
  have hcauchy_s : CauchySeq s := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hy.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq, ← hr (s m) (hs m) (s n) (hs n), hrs m, hrs n]
    exact hN m hm n hn
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete hcauchy_s
  have ht0 : 0 ≤ t := ge_of_tendsto' ht hs
  have hrt : Tendsto (fun n ↦ r (s n)) atTop (𝓝 (r t)) :=
    (hr.continuousOn.continuousWithinAt ht0).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall hs))
  exact ⟨t, ht0, (tendsto_nhds_unique hy (hrt.congr hrs)).symm⟩

/-- In any metric space, the range of a metric line is closed. -/
theorem IsMetricLine.isClosed_range {r : ℝ → X} (hr : IsMetricLine r) :
    IsClosed (Set.range r) := hr.isometry.isClosedEmbedding.isClosed_range

/-- Reparametrizing a `TauCeti.IsGeodesicSegment` from $x$ to $y$ by arc length produces a
`Metric.IsMetricSegment` of length $d(x, y)$ joining $x$ to $y$ with identical image. -/
theorem _root_.TauCeti.IsGeodesicSegment.exists_isMetricSegment {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) :
    ∃ r : ℝ → X, IsMetricSegment r (dist x y) ∧ r 0 = x ∧ r (dist x y) = y ∧
      r '' Set.Icc 0 (dist x y) = γ '' Set.Icc 0 1 := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
  · obtain rfl : x = y := dist_eq_zero.1 hd0.symm
    refine ⟨fun _ ↦ x, ⟨dist_nonneg, fun s hs t ht ↦ ?_⟩, rfl, rfl, ?_⟩
    · rw [dist_self] at hs ht
      rw [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1]; simp
    · rw [dist_self, Icc_self, image_singleton]
      ext z; simp only [mem_singleton_iff, mem_image]
      refine ⟨fun hz ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hz ▸ hγ.source⟩, fun ⟨u, hu, hzu⟩ ↦ ?_⟩
      have hd := hγ.dist_source_apply hu
      rw [dist_self, mul_zero, dist_comm, dist_eq_zero] at hd
      exact hzu.symm.trans hd
  · refine ⟨fun t ↦ γ (t / dist x y), ⟨dist_nonneg, fun s hs t ht ↦ ?_⟩,
      by simp [hγ.source], by dsimp only; rw [div_self hdpos.ne', hγ.target], ?_⟩
    · have hs' : s / dist x y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 hdpos.le, (div_le_one hdpos).2 hs.2⟩
      have ht' : t / dist x y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 hdpos.le, (div_le_one hdpos).2 ht.2⟩
      rw [hγ.dist_eq _ hs' _ ht', ← sub_div, abs_div, abs_of_pos hdpos,
        div_mul_cancel₀ _ hdpos.ne']
    · ext z
      exact ⟨fun ⟨t, ht, hz⟩ ↦
          ⟨t / dist x y, ⟨div_nonneg ht.1 hdpos.le, (div_le_one hdpos).2 ht.2⟩, hz⟩,
        fun ⟨u, hu, hz⟩ ↦ ⟨u * dist x y,
          ⟨mul_nonneg hu.1 hdpos.le, mul_le_of_le_one_left hdpos.le hu.2⟩,
          by dsimp only; rwa [mul_div_cancel_right₀ _ hdpos.ne']⟩⟩

/-- In a `TauCeti.IsGeodesicSpace`, any two points $x, y \in X$ are joined by a unit-speed metric
segment of length $d(x, y)$. -/
theorem exists_isMetricSegment_endpoints [TauCeti.IsGeodesicSpace X] (x y : X) :
    ∃ r : ℝ → X, IsMetricSegment r (dist x y) ∧ r 0 = x ∧ r (dist x y) = y := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  obtain ⟨r, hr, hr0, hrL, -⟩ := hγ.exists_isMetricSegment
  exact ⟨r, hr, hr0, hrL⟩

end GeodesicsMetric

section AddCircleSegment

/-- On `AddCircle p` ($p > 0$), any arc $s \mapsto (a + s \bmod p)$ of length $0 \le L \le p / 2$
is a metric segment of length $L$. -/
theorem isMetricSegment_coe_addCircle {p a L : ℝ} (hp : 0 < p) (hL0 : 0 ≤ L) (hLp : L ≤ p / 2) :
    IsMetricSegment (fun s : ℝ ↦ ((a + s : ℝ) : AddCircle p)) L := by
  refine ⟨hL0, fun s hs t ht ↦ ?_⟩
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, show a + s - (a + t) = s - t by ring,
    (AddCircle.norm_coe_eq_abs_iff p hp.ne').2]
  rw [abs_of_pos hp, abs_le]
  exact ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩

end AddCircleSegment

/-! ### Closedness of metric projection intersections -/

section ProjClosed

variable {X : Type*} [MetricSpace X]

/-- If $C_1 \subseteq C_2 \subseteq X$ and $C_1$ is compact, then
$\{x \in X \mid \pi_{C_2}(x) \cap C_1 \neq \emptyset\}$ is closed in $X$. -/
theorem isClosed_setOf_nonempty_metricProj_inter_of_isCompact {C₁ C₂ : Set X}
    (hC₁ : IsCompact C₁) (hsub : C₁ ⊆ C₂) :
    IsClosed {x : X | (metricProj C₂ x ∩ C₁).Nonempty} := by
  rw [← isSeqClosed_iff_isClosed]
  intro xseq x hxseq hx
  choose yseq hy₂ hy₁ using hxseq
  obtain ⟨y, hyC₁, φ, hφ_mono, hy_tendsto⟩ := hC₁.tendsto_subseq hy₁
  have hdist : Tendsto (fun k ↦ dist (xseq (φ k)) (yseq (φ k))) atTop (𝓝 (dist x y)) :=
    (hx.comp hφ_mono.tendsto_atTop).dist hy_tendsto
  have hinf : Tendsto (fun k ↦ Metric.infDist (xseq (φ k)) C₂) atTop (𝓝 (Metric.infDist x C₂)) :=
    (continuous_infDist_pt C₂).continuousAt.tendsto.comp (hx.comp hφ_mono.tendsto_atTop)
  exact ⟨y, ⟨hsub hyC₁, tendsto_nhds_unique hdist (hinf.congr fun k ↦ (hy₂ (φ k)).2.symm)⟩, hyC₁⟩

/-- In a proper metric space, if $C_1$ is closed and $C_1 \subseteq C_2$, then
$\{x \in X \mid \pi_{C_2}(x) \cap C_1 \neq \emptyset\}$ is closed. -/
theorem isClosed_setOf_nonempty_metricProj_inter_of_subset [ProperSpace X] {C₁ C₂ : Set X}
    (hC₁ : IsClosed C₁) (hsub : C₁ ⊆ C₂) :
    IsClosed {x : X | (metricProj C₂ x ∩ C₁).Nonempty} := by
  rw [← isSeqClosed_iff_isClosed]
  intro xseq x hxseq hx
  choose yseq hy₂ hy₁ using hxseq
  obtain ⟨M, hM⟩ := hx.cauchySeq.isBounded_range.subset_closedBall x
  set R₀ : ℝ := Metric.infDist x C₂ + 2 * M
  have hy_ball : ∀ n, yseq n ∈ closedBall x R₀ := fun n ↦ by
    have hxn : dist (xseq n) x ≤ M := mem_closedBall.1 (hM ⟨n, rfl⟩)
    have hinf : Metric.infDist (xseq n) C₂ ≤ Metric.infDist x C₂ + dist (xseq n) x :=
      infDist_le_infDist_add_dist
    rw [mem_closedBall]
    calc dist (yseq n) x ≤ dist (yseq n) (xseq n) + dist (xseq n) x := dist_triangle _ _ _
      _ = Metric.infDist (xseq n) C₂ + dist (xseq n) x := by rw [dist_comm (yseq n), (hy₂ n).2]
      _ ≤ R₀ := by dsimp [R₀]; linarith
  have hclosed := isClosed_setOf_nonempty_metricProj_inter_of_isCompact
    ((isCompact_closedBall x R₀).inter_right hC₁) (inter_subset_right.trans hsub)
  obtain ⟨y, hy₂', -, hyC₁⟩ :=
    hclosed.mem_of_tendsto hx (Eventually.of_forall fun n ↦ ⟨yseq n, hy₂ n, hy_ball n, hy₁ n⟩)
  exact ⟨y, hy₂', hyC₁⟩

/-- In a proper metric space, for any closed sets $C_1, C_2 \subseteq X$, the locus
$\{x \in X \mid \pi_{C_2}(x) \cap C_1 \neq \emptyset\}$ is closed in $X$. -/
theorem isClosed_setOf_nonempty_metricProj_inter [ProperSpace X] {C₁ C₂ : Set X}
    (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) :
    IsClosed {x : X | (metricProj C₂ x ∩ C₁).Nonempty} := by
  have h_eq : {x : X | (metricProj C₂ x ∩ C₁).Nonempty} =
      {x : X | (metricProj C₂ x ∩ (C₁ ∩ C₂)).Nonempty} := by
    ext x; exact ⟨fun ⟨y, hy₂, hy₁⟩ ↦ ⟨y, hy₂, hy₁, hy₂.1⟩,
      fun ⟨y, hy₂, hy₁₂⟩ ↦ ⟨y, hy₂, hy₁₂.1⟩⟩
  rw [h_eq]
  exact isClosed_setOf_nonempty_metricProj_inter_of_subset (hC₁.inter hC₂) inter_subset_right

/-- In a proper metric space, for closed sets $C_1, C_2 \subseteq X$ and any continuous curve
$\alpha$ on $[a, b]$, $\{s \in [a, b] \mid \pi_{C_2}(\alpha(s)) \cap C_1 \neq \emptyset\}$ is
closed. -/
theorem isClosed_Icc_inter_setOf_nonempty_metricProj_inter [ProperSpace X] {C₁ C₂ : Set X}
    (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) {α : ℝ → X} {a b : ℝ}
    (hα : ContinuousOn α (Set.Icc a b)) :
    IsClosed {s ∈ Set.Icc a b | (metricProj C₂ (α s) ∩ C₁).Nonempty} :=
  hα.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_setOf_nonempty_metricProj_inter hC₁ hC₂)

end ProjClosed

/-! ### $(R, D)$-thin metric spaces and global $D$-neighborhood consequences -/

section ThinSpace

/-- A metric space $X$ is *$(R, D)$-thin* if $0 < D$, $20 D \le R$, and for every metric segment
$r$ of length $L > 2R$, every interior parameter $t \in (R, L - R)$, and every point
$x \in \pi_{r([0, L])}^{-1}(r(t))$, one has $d(x, r([0, L])) < D$. -/
def IsThinSpace (R D : ℝ) (X : Type*) [MetricSpace X] : Prop :=
  0 < D ∧ 20 * D ≤ R ∧
    ∀ (r : ℝ → X) (L : ℝ), IsMetricSegment r L → 2 * R < L →
      ∀ t ∈ Set.Ioo R (L - R),
        ∀ x ∈ metricProjPreimage (r '' Set.Icc 0 L) (r t),
          Metric.infDist x (r '' Set.Icc 0 L) < D

/-- Definitional unfolding of `Metric.IsThinSpace`. -/
theorem isThinSpace_def (R D : ℝ) (X : Type*) [MetricSpace X] :
    IsThinSpace R D X =
      (0 < D ∧ 20 * D ≤ R ∧
        ∀ (r : ℝ → X) (L : ℝ), IsMetricSegment r L → 2 * R < L →
          ∀ t ∈ Set.Ioo R (L - R),
            ∀ x ∈ metricProjPreimage (r '' Set.Icc 0 L) (r t),
              Metric.infDist x (r '' Set.Icc 0 L) < D) := by rfl

variable {X : Type*} [MetricSpace X]

/-- Characterization of `Metric.IsThinSpace`. -/
@[grind =]
theorem isThinSpace_iff {R D : ℝ} :
    IsThinSpace R D X ↔
      0 < D ∧ 20 * D ≤ R ∧
        ∀ (r : ℝ → X) (L : ℝ), IsMetricSegment r L → 2 * R < L →
          ∀ t ∈ Set.Ioo R (L - R),
            ∀ x ∈ metricProjPreimage (r '' Set.Icc 0 L) (r t),
              Metric.infDist x (r '' Set.Icc 0 L) < D := by rfl

/-- Positivity of the width parameter $D > 0$ in an $(R, D)$-thin metric space. -/
theorem IsThinSpace.D_pos {R D : ℝ} (h : IsThinSpace R D X) : 0 < D := h.1

/-- The scale ratio inequality $20 D \le R$ in an $(R, D)$-thin metric space. -/
theorem IsThinSpace.twenty_mul_le {R D : ℝ} (h : IsThinSpace R D X) : 20 * D ≤ R := h.2.1

/-- Positivity of the length scale $R > 0$ in an $(R, D)$-thin metric space. -/
theorem IsThinSpace.R_pos {R D : ℝ} (h : IsThinSpace R D X) : 0 < R :=
  lt_of_lt_of_le (by linarith [h.D_pos]) h.twenty_mul_le

/-- Defining interior fiber estimate $d(x, r([0, L])) < D$ for an $(R, D)$-thin space. -/
theorem IsThinSpace.infDist_lt_of_mem_metricProjPreimage {R D : ℝ} (h : IsThinSpace R D X)
    {r : ℝ → X} {L : ℝ} (hr : IsMetricSegment r L) (hL : 2 * R < L) {t : ℝ}
    (ht : t ∈ Set.Ioo R (L - R)) {x : X}
    (hx : x ∈ metricProjPreimage (r '' Set.Icc 0 L) (r t)) :
    Metric.infDist x (r '' Set.Icc 0 L) < D := h.2.2 r L hr hL t ht x hx

/-- If $r(t) \in \pi_{r([0, L])}(x)$ for $t \in (R, L - R)$ on a segment of length $L > 2R$ in an
$(R, D)$-thin space, then $d(x, r(t)) < D$. -/
theorem IsThinSpace.dist_lt_of_mem_metricProj_segment {R D : ℝ} (h : IsThinSpace R D X)
    {r : ℝ → X} {L : ℝ} (hr : IsMetricSegment r L) (hL : 2 * R < L) {t : ℝ}
    (ht : t ∈ Set.Ioo R (L - R)) {x : X} (hx : r t ∈ metricProj (r '' Set.Icc 0 L) x) :
    dist x (r t) < D := hx.2 ▸ h.infDist_lt_of_mem_metricProjPreimage hr hL ht hx

/-- Contrapositive collar localization on segments: if $d(x, r([0, L])) \ge D$ ($L > 2R$), then
$\pi_{r([0, L])}(x) \subseteq r([0, R]) \cup r([L - R, L])$. -/
theorem IsThinSpace.metricProj_segment_subset_of_le_infDist {R D : ℝ} (h : IsThinSpace R D X)
    {r : ℝ → X} {L : ℝ} (hr : IsMetricSegment r L) (hL : 2 * R < L) {x : X}
    (hx : D ≤ Metric.infDist x (r '' Set.Icc 0 L)) :
    metricProj (r '' Set.Icc 0 L) x ⊆ r '' Set.Icc 0 R ∪ r '' Set.Icc (L - R) L := by
  rintro _ ⟨⟨t, ht, rfl⟩, hdist⟩
  rcases le_or_gt t R with htR | htR
  · exact Or.inl ⟨t, ⟨ht.1, htR⟩, rfl⟩
  rcases le_or_gt (L - R) t with htLR | htLR
  · exact Or.inr ⟨t, ⟨htLR, ht.2⟩, rfl⟩
  exact absurd (h.infDist_lt_of_mem_metricProjPreimage hr hL ⟨htR, htLR⟩ ⟨⟨t, ht, rfl⟩, hdist⟩)
    (not_lt.2 hx)

/-- Monotonicity of `Metric.IsThinSpace` under increasing $(R, D)$ to $(R', D')$ with
$20 D' \le R'$. -/
theorem IsThinSpace.mono {R D R' D' : ℝ} (h : IsThinSpace R D X) (hR : R ≤ R') (hD : D ≤ D')
    (h20 : 20 * D' ≤ R') : IsThinSpace R' D' X :=
  ⟨lt_of_lt_of_le h.D_pos hD, h20, fun _ _ hr hL _ ht _ hx ↦
    lt_of_lt_of_le (h.infDist_lt_of_mem_metricProjPreimage hr (by linarith)
      ⟨lt_of_le_of_lt hR ht.1, lt_of_lt_of_le ht.2 (by linarith)⟩ hx) hD⟩

/-- Ray interior thinness: if $r$ is a metric ray in an $(R, D)$-thin space and
$r(t) \in \pi_{r([0, \infty))}(x)$ for some $t > R$, then $d(x, r([0, \infty))) < D$. -/
theorem IsThinSpace.infDist_ray_lt_of_mem_metricProj {R D : ℝ} (h : IsThinSpace R D X)
    {r : ℝ → X} (hr : IsMetricRay r) {t : ℝ} (ht : R < t) {x : X}
    (hx : r t ∈ metricProj (r '' Set.Ici 0) x) :
    Metric.infDist x (r '' Set.Ici 0) < D := by
  have hR : 0 < R := h.R_pos
  set T : ℝ := t + R + 1
  have hsub : r '' Set.Icc 0 T ⊆ r '' Set.Ici 0 := image_mono fun _ hs ↦ hs.1
  have hrt_mem : r t ∈ r '' Set.Icc 0 T := ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
  rw [← infDist_eq_of_nonempty_metricProj_inter hsub ⟨r t, hx, hrt_mem⟩]
  exact h.infDist_lt_of_mem_metricProjPreimage (hr.isMetricSegment_of_nonneg (by linarith))
    (by linarith) ⟨ht, by linarith⟩ (metricProj_inter_subset hsub x ⟨hx, hrt_mem⟩)

/-- Contrapositive collar localization on rays: if $d(x, r([0, \infty))) \ge D$, then
$\pi_{r([0, \infty))}(x) \subseteq r([0, R])$. -/
theorem IsThinSpace.metricProj_ray_subset_of_le_infDist {R D : ℝ} (h : IsThinSpace R D X)
    {r : ℝ → X} (hr : IsMetricRay r) {x : X} (hx : D ≤ Metric.infDist x (r '' Set.Ici 0)) :
    metricProj (r '' Set.Ici 0) x ⊆ r '' Set.Icc 0 R := by
  rintro _ ⟨⟨t, ht0, rfl⟩, hdist⟩
  rcases le_or_gt t R with htR | htR
  · exact ⟨t, ⟨ht0, htR⟩, rfl⟩
  · exact absurd (h.infDist_ray_lt_of_mem_metricProj hr htR ⟨⟨t, ht0, rfl⟩, hdist⟩) (not_lt.2 hx)

/-- **Line neighborhood theorem**: if an $(R, D)$-thin metric space $X$ contains a metric line $l$,
then $d(x, l(\mathbb{R})) < D$ for all $x \in X$. -/
theorem IsThinSpace.infDist_range_lt_of_isMetricLine {R D : ℝ} (h : IsThinSpace R D X)
    {l : ℝ → X} (hl : IsMetricLine l) (x : X) :
    Metric.infDist x (Set.range l) < D := by
  have hR : 0 < R := h.R_pos
  obtain ⟨y, hy⟩ := hl.nonempty_metricProj x
  obtain ⟨t₀, rfl⟩ := hy.1
  set r : ℝ → X := fun s ↦ l ((t₀ - R - 1) + s)
  set L : ℝ := 2 * R + 2
  have hseg : IsMetricSegment r L := hl.isMetricSegment_shift (t₀ - R - 1) (by positivity)
  have hsub : r '' Set.Icc 0 L ⊆ Set.range l := by rintro _ ⟨s, -, rfl⟩; exact ⟨t₀ - R - 1 + s, rfl⟩
  have hr_center : r (R + 1) = l t₀ := by dsimp [r]; ring_nf
  have ht₀_mem : l t₀ ∈ r '' Set.Icc 0 L :=
    ⟨R + 1, ⟨by positivity, by dsimp [L]; linarith⟩, hr_center⟩
  have hproj_seg : r (R + 1) ∈ metricProj (r '' Set.Icc 0 L) x :=
    hr_center.symm ▸ metricProj_inter_subset hsub x ⟨hy, ht₀_mem⟩
  rw [← infDist_eq_of_nonempty_metricProj_inter hsub ⟨l t₀, hy, ht₀_mem⟩]
  exact h.infDist_lt_of_mem_metricProjPreimage hseg (by dsimp [L]; linarith)
    ⟨by linarith, by dsimp [L]; linarith⟩ hproj_seg

/-- **Circle neighborhood theorem**: if an $(R, D)$-thin metric space $X$ admits an isometric
embedding $\varphi : \mathrm{AddCircle}(p) \to X$ of perimeter $p > 4R$, then
$d(x, \varphi(\mathrm{AddCircle}(p))) < D$ for every $x \in X$. -/
theorem IsThinSpace.infDist_range_lt_of_isometry_addCircle {R D p : ℝ} (h : IsThinSpace R D X)
    (hp : 4 * R < p) {φ : AddCircle p → X} (hφ : Isometry φ) (x : X) :
    Metric.infDist x (Set.range φ) < D := by
  have hR : 0 < R := h.R_pos
  have hp_pos : 0 < p := by linarith
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  obtain ⟨y, hy⟩ :=
    nonempty_metricProj_of_isCompact (isCompact_range hφ.continuous) (Set.range_nonempty φ) x
  obtain ⟨z, rfl⟩ := hy.1
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective z
  set r : ℝ → X := fun s ↦ φ ((t₀ - p / 4 + s : ℝ) : AddCircle p)
  set L : ℝ := p / 2
  have hseg : IsMetricSegment r L :=
    (isMetricSegment_coe_addCircle hp_pos (half_pos hp_pos).le le_rfl).comp_isometry hφ
  have hsub : r '' Set.Icc 0 L ⊆ Set.range φ := by
    rintro _ ⟨s, -, rfl⟩; exact ⟨((t₀ - p / 4 + s : ℝ) : AddCircle p), rfl⟩
  have hr_center : r (p / 4) = φ (t₀ : AddCircle p) := by
    simp only [r, show t₀ - p / 4 + p / 4 = t₀ by ring]
  have ht₀_mem : φ (t₀ : AddCircle p) ∈ r '' Set.Icc 0 L :=
    ⟨p / 4, ⟨by positivity, by dsimp [L]; linarith⟩, hr_center⟩
  have hproj_seg : r (p / 4) ∈ metricProj (r '' Set.Icc 0 L) x :=
    hr_center.symm ▸ metricProj_inter_subset hsub x ⟨hy, ht₀_mem⟩
  rw [← infDist_eq_of_nonempty_metricProj_inter hsub ⟨φ (t₀ : AddCircle p), hy, ht₀_mem⟩]
  exact h.infDist_lt_of_mem_metricProjPreimage hseg (by dsimp [L]; linarith)
    ⟨by linarith, by dsimp [L]; linarith⟩ hproj_seg

end ThinSpace

/-! ### Projection net continuity on segments and rays -/

section ContinuityLemma

variable {X : Type*} [MetricSpace X]

private lemma thin_segment_gap_false {R D L b a₁ a₂ : ℝ} (hX : IsThinSpace R D X)
    {l β : ℝ → X} (hl : IsMetricSegment l L) (hL : 2 * R < L) (hb : 0 ≤ b)
    (hβ : ContinuousOn β (Set.Icc 0 b)) (ha₁ : R ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ L - R)
    (hgap : ∀ s ∈ Set.Icc 0 b, ∀ q ∈ metricProj (l '' Set.Icc 0 L) (β s),
      3 * D ≤ dist q (l a₁) ∧ 3 * D ≤ dist q (l a₂))
    (h0 : ∃ t₀ ∈ Set.Icc a₁ a₂, l t₀ ∈ metricProj (l '' Set.Icc 0 L) (β 0))
    (hb_end : ∃ u₀ ∈ Set.Icc 0 L, (u₀ ≤ a₁ ∨ a₂ ≤ u₀) ∧
      l u₀ ∈ metricProj (l '' Set.Icc 0 L) (β b)) :
    False := by
  have hD : 0 < D := hX.D_pos
  have hR : 0 < R := hX.R_pos
  have ha₁_Icc : a₁ ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
  have ha₂_Icc : a₂ ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
  have hC₁_sub : l '' Set.Icc a₁ a₂ ⊆ l '' Set.Icc 0 L :=
    image_mono (Icc_subset_Icc ha₁_Icc.1 ha₂_Icc.2)
  have hC₁_cpt : IsCompact (l '' Set.Icc a₁ a₂) :=
    isCompact_Icc.image_of_continuousOn (hl.continuousOn.mono (Icc_subset_Icc ha₁_Icc.1 ha₂_Icc.2))
  set S : Set ℝ :=
    {s ∈ Set.Icc 0 b | (metricProj (l '' Set.Icc 0 L) (β s) ∩ l '' Set.Icc a₁ a₂).Nonempty}
  have hS_closed : IsClosed S :=
    hβ.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_setOf_nonempty_metricProj_inter_of_isCompact hC₁_cpt hC₁_sub)
  obtain ⟨t₀, ht₀_mem, ht₀_proj⟩ := h0
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hb⟩, ⟨l t₀, ht₀_proj, ⟨t₀, ht₀_mem, rfl⟩⟩⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hs ↦ hs.1.2⟩
  set sSupS : ℝ := sSup S
  obtain ⟨hsSup_Icc, y_sup, hy_sup_proj, w, hw_Icc, hy_eq⟩ :=
    hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  rw [← hy_eq] at hy_sup_proj
  have hw_Icc0L : w ∈ Set.Icc 0 L := ⟨by linarith [hw_Icc.1], by linarith [hw_Icc.2]⟩
  obtain ⟨hgap₁, hgap₂⟩ := hgap sSupS hsSup_Icc (l w) hy_sup_proj
  rw [hl.dist_eq hw_Icc0L ha₁_Icc, abs_of_nonneg (sub_nonneg.2 hw_Icc.1)] at hgap₁
  rw [hl.dist_eq hw_Icc0L ha₂_Icc, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hw_Icc.2)] at hgap₂
  have hw_int : w ∈ Set.Ioo R (L - R) := ⟨by linarith, by linarith⟩
  have hdist_sup : dist (β sSupS) (l w) < D :=
    hX.dist_lt_of_mem_metricProj_segment hl hL hw_int hy_sup_proj
  have hsSup_lt_b : sSupS < b := by
    refine lt_of_le_of_ne hsSup_Icc.2 fun hsSup_eq ↦ ?_
    obtain ⟨u₀, hu₀_Icc, hu₀_side, hu₀_proj⟩ := hb_end
    rw [← hsSup_eq] at hu₀_proj
    have hdist_u₀ : dist (β sSupS) (l u₀) < D := hu₀_proj.2 ▸ hy_sup_proj.2 ▸ hdist_sup
    have hwu₀ : |w - u₀| < 2 * D := by
      rw [← hl.dist_eq hw_Icc0L hu₀_Icc]
      calc dist (l w) (l u₀) ≤ dist (l w) (β sSupS) + dist (β sSupS) (l u₀) := dist_triangle _ _ _
        _ = dist (β sSupS) (l w) + dist (β sSupS) (l u₀) := by rw [dist_comm (l w)]
        _ < D + D := add_lt_add hdist_sup hdist_u₀
        _ = 2 * D := by ring
    rcases hu₀_side with hu₀_le | hu₀_ge
    · rw [abs_of_nonneg (by linarith)] at hwu₀; linarith
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hwu₀; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.1 (hβ sSupS hsSup_Icc) (D / 2) (half_pos hD)
  set s' : ℝ := min b (sSupS + δ / 2)
  have hs'_gt : sSupS < s' := lt_min hsSup_lt_b (by linarith)
  have hs'_Icc : s' ∈ Set.Icc 0 b := ⟨by linarith [hsSup_Icc.1], min_le_left _ _⟩
  have hs'_dist : dist s' sSupS < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs'_gt)]
    linarith [min_le_right b (sSupS + δ / 2)]
  have hβ_close : dist (β s') (β sSupS) < D / 2 := hδ hs'_Icc hs'_dist
  obtain ⟨p', hp'_proj⟩ := hl.nonempty_metricProj (β s')
  obtain ⟨v, hv_Icc, rfl⟩ := hp'_proj.1
  have hv_notMem : v ∉ Set.Icc a₁ a₂ := fun hv_in ↦
    not_le_of_gt hs'_gt (le_csSup hS_bdd ⟨hs'_Icc, ⟨l v, hp'_proj, ⟨v, hv_in, rfl⟩⟩⟩)
  have hwv_gt : 3 * D < dist (l w) (l v) := by
    rw [hl.dist_eq hw_Icc0L hv_Icc]
    rcases lt_or_ge v a₁ with hv_lt | hv_ge
    · rw [abs_of_nonneg (by linarith)]; linarith
    · have hv_gt : a₂ < v := lt_of_not_ge fun hv_le ↦ hv_notMem ⟨hv_ge, hv_le⟩
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hv_close : dist (β s') (l v) < 3 * D / 2 := by
    calc dist (β s') (l v) ≤ dist (β s') (l w) :=
          dist_le_of_mem_metricProj hp'_proj ⟨w, hw_Icc0L, rfl⟩
      _ ≤ dist (β s') (β sSupS) + dist (β sSupS) (l w) := dist_triangle _ _ _
      _ < D / 2 + D := add_lt_add hβ_close hdist_sup
      _ = 3 * D / 2 := by ring
  have hwv_lt : dist (l w) (l v) < 3 * D := by
    calc dist (l w) (l v)
        ≤ dist (l w) (β sSupS) + dist (β sSupS) (β s') + dist (β s') (l v) := dist_triangle4 _ _ _ _
      _ = dist (β sSupS) (l w) + dist (β s') (β sSupS) + dist (β s') (l v) := by
          rw [dist_comm (l w) (β sSupS), dist_comm (β sSupS) (β s')]
      _ < D + D / 2 + 3 * D / 2 := add_lt_add (add_lt_add hdist_sup hβ_close) hv_close
      _ = 3 * D := by ring
  exact lt_irrefl (3 * D) (hwv_gt.trans hwv_lt)

/-- **Projection continuity lemma, part 1 (segment interior-to-collar)**: if a continuous curve
$\alpha$ on $[0, b]$ projects to $l(t)$ at $0$ and to $l(u)$ ($u \in [0, R] \cup [L - R, L]$) at
$b$ on a metric segment $l$ of length $L > 2R$ in an $(R, D)$-thin space, then
$\pi_{l([0, L])}(\alpha([0, b]))$ contains an open $3D$-net of either $l([R, t])$ or
$l([t, L - R])$. -/
theorem IsThinSpace.metricProjImage_net_segment_of_boundary {R D L b t u : ℝ}
    (hX : IsThinSpace R D X) {l α : ℝ → X} (hl : IsMetricSegment l L) (hL : 2 * R < L)
    (hb : 0 ≤ b) (hα : ContinuousOn α (Set.Icc 0 b))
    (hu : u ∈ Set.Icc 0 R ∪ Set.Icc (L - R) L)
    (hl0 : l t ∈ metricProj (l '' Set.Icc 0 L) (α 0))
    (hlb : l u ∈ metricProj (l '' Set.Icc 0 L) (α b)) :
    (∀ y ∈ l '' Set.Icc R t,
      ∃ z ∈ metricProjImage (l '' Set.Icc 0 L) (α '' Set.Icc 0 b), dist y z < 3 * D) ∨
    (∀ y ∈ l '' Set.Icc t (L - R),
      ∃ z ∈ metricProjImage (l '' Set.Icc 0 L) (α '' Set.Icc 0 b), dist y z < 3 * D) := by
  by_contra! hnot
  obtain ⟨⟨_, ⟨x₁, hx₁, rfl⟩, hx₁_far⟩, ⟨_, ⟨x₂, hx₂, rfl⟩, hx₂_far⟩⟩ := hnot
  have hR : 0 < R := hX.R_pos
  have hu_spec : u ∈ Set.Icc 0 L ∧ (u ≤ x₁ ∨ x₂ ≤ u) := by
    rcases hu with huL | huR
    · exact ⟨⟨huL.1, by linarith [huL.2]⟩, Or.inl (huL.2.trans hx₁.1)⟩
    · exact ⟨⟨by linarith [huR.1], huR.2⟩, Or.inr (hx₂.2.trans huR.1)⟩
  exact thin_segment_gap_false hX hl hL hb hα hx₁.1 (hx₁.2.trans hx₂.1) hx₂.2
    (fun s hs q hq ↦ ⟨dist_comm q (l x₁) ▸
        hx₁_far q (mem_metricProjImage_iff.2 ⟨α s, ⟨s, hs, rfl⟩, hq⟩),
      dist_comm q (l x₂) ▸
        hx₂_far q (mem_metricProjImage_iff.2 ⟨α s, ⟨s, hs, rfl⟩, hq⟩)⟩)
    ⟨t, ⟨hx₁.2, hx₂.1⟩, hl0⟩ ⟨u, hu_spec.1, hu_spec.2, hlb⟩

/-- **Projection continuity lemma, part 2 (segment interior-to-interior)**: if a continuous curve
$\alpha$ on $[0, b]$ projects to $l(t)$ at $0$ and to $l(u)$ at $b$ with
$t, u \in (R, L - R)$ on a metric segment $l$ of length $L > 2R$ in an $(R, D)$-thin space, then
$\pi_{l([0, L])}(\alpha([0, b]))$ contains an open $3D$-net of either $l([t, u])$ or
$l([R, t]) \cup l([u, L - R])$. -/
theorem IsThinSpace.metricProjImage_net_segment_of_interior {R D L b t u : ℝ}
    (hX : IsThinSpace R D X) {l α : ℝ → X} (hl : IsMetricSegment l L) (hL : 2 * R < L)
    (hb : 0 ≤ b) (hα : ContinuousOn α (Set.Icc 0 b))
    (ht : t ∈ Set.Ioo R (L - R)) (hu : u ∈ Set.Ioo R (L - R))
    (hl0 : l t ∈ metricProj (l '' Set.Icc 0 L) (α 0))
    (hlb : l u ∈ metricProj (l '' Set.Icc 0 L) (α b)) :
    (∀ y ∈ l '' Set.Icc t u,
      ∃ z ∈ metricProjImage (l '' Set.Icc 0 L) (α '' Set.Icc 0 b), dist y z < 3 * D) ∨
    (∀ y ∈ l '' Set.Icc R t ∪ l '' Set.Icc u (L - R),
      ∃ z ∈ metricProjImage (l '' Set.Icc 0 L) (α '' Set.Icc 0 b), dist y z < 3 * D) := by
  by_contra! hnot
  obtain ⟨⟨_, ⟨x₁, hx₁, rfl⟩, hx₁_far⟩, ⟨y₂, hy₂, hy₂_far⟩⟩ := hnot
  have hR : 0 < R := hX.R_pos
  rcases hy₂ with ⟨x₂, hx₂, rfl⟩ | ⟨x₂, hx₂, rfl⟩
  · exact thin_segment_gap_false hX hl hL hb hα hx₂.1 (hx₂.2.trans hx₁.1) (hx₁.2.trans hu.2.le)
      (fun s hs q hq ↦ ⟨dist_comm q (l x₂) ▸
          hy₂_far q (mem_metricProjImage_iff.2 ⟨α s, ⟨s, hs, rfl⟩, hq⟩),
        dist_comm q (l x₁) ▸
          hx₁_far q (mem_metricProjImage_iff.2 ⟨α s, ⟨s, hs, rfl⟩, hq⟩)⟩)
      ⟨t, ⟨hx₂.2, hx₁.1⟩, hl0⟩
      ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, Or.inr hx₁.2, hlb⟩
  · set α_rev : ℝ → X := fun s ↦ α (b - s)
    have hα_rev : ContinuousOn α_rev (Set.Icc 0 b) :=
      hα.comp (by fun_prop) fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact thin_segment_gap_false hX hl hL hb hα_rev (ht.1.le.trans hx₁.1)
      (hx₁.2.trans hx₂.1) hx₂.2
      (fun s hs q hq ↦ by
        have hbs : b - s ∈ Set.Icc 0 b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        exact ⟨dist_comm q (l x₁) ▸
            hx₁_far q (mem_metricProjImage_iff.2 ⟨α (b - s), ⟨b - s, hbs, rfl⟩, hq⟩),
          dist_comm q (l x₂) ▸
            hy₂_far q (mem_metricProjImage_iff.2 ⟨α (b - s), ⟨b - s, hbs, rfl⟩, hq⟩)⟩)
      ⟨u, ⟨hx₁.2, hx₂.1⟩, by simpa [α_rev] using hlb⟩
      ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, Or.inl hx₁.1, by simpa [α_rev] using hl0⟩

/-- **Projection continuity lemma, part 3 (ray interior-to-collar)**: if a continuous curve $\alpha$
on $[0, b]$ projects to $r(t)$ ($t > R$) at $0$ and to $r(u)$ ($u \in [0, R]$) at $b$ on a metric
ray $r$ in an $(R, D)$-thin space, then $\pi_{r([0, \infty))}(\alpha([0, b]))$ contains an open
$3D$-net of $r([R, t])$. -/
theorem IsThinSpace.metricProjImage_net_ray {R D b t u : ℝ} (hX : IsThinSpace R D X)
    {r α : ℝ → X} (hr : IsMetricRay r) (hb : 0 ≤ b) (hα : ContinuousOn α (Set.Icc 0 b))
    (ht : R < t) (hu : u ∈ Set.Icc 0 R)
    (hr0 : r t ∈ metricProj (r '' Set.Ici 0) (α 0))
    (hrb : r u ∈ metricProj (r '' Set.Ici 0) (α b)) :
    ∀ y ∈ r '' Set.Icc R t,
      ∃ z ∈ metricProjImage (r '' Set.Ici 0) (α '' Set.Icc 0 b), dist y z < 3 * D := by
  have hD : 0 < D := hX.D_pos
  have h20 : 20 * D ≤ R := hX.twenty_mul_le
  have hR : 0 < R := hX.R_pos
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc.image_of_continuousOn hα).isBounded.subset_closedBall (r 0)
  set M : ℝ := 2 * max 0 M₀
  have hM_nonneg : 0 ≤ M := by positivity
  set T : ℝ := M + t
  set L : ℝ := T + 2 * R
  have hL_gt : 2 * R < L := by dsimp [L, T]; linarith
  have hseg : IsMetricSegment r L := hr.isMetricSegment_of_nonneg (by dsimp [L, T]; linarith)
  have hsub_TL : r '' Set.Icc 0 T ⊆ r '' Set.Icc 0 L :=
    image_mono (Icc_subset_Icc le_rfl (by dsimp [L]; linarith))
  have hsub_L : r '' Set.Icc 0 L ⊆ r '' Set.Ici 0 := image_mono fun _ hs ↦ hs.1
  have hproj_sub : ∀ s ∈ Set.Icc 0 b,
      metricProj (r '' Set.Ici 0) (α s) ⊆ r '' Set.Icc 0 T := fun s hs y hy ↦ by
    obtain ⟨w, hw, rfl⟩ := hr.metricProj_subset_image_Icc (α s) hy
    have hd_le : dist (α s) (r 0) ≤ M₀ := mem_closedBall.1 (hM₀ ⟨s, hs, rfl⟩)
    exact ⟨w, ⟨hw.1, by dsimp [T, M]; linarith [hw.2, le_max_right 0 M₀]⟩, rfl⟩
  have hproj_eq : ∀ s ∈ Set.Icc 0 b,
      metricProj (r '' Set.Icc 0 L) (α s) = metricProj (r '' Set.Ici 0) (α s) :=
    fun s hs ↦ metricProj_eq_of_subset hsub_L (hr.nonempty_metricProj (α s))
      ((hproj_sub s hs).trans hsub_TL)
  have himg_eq : metricProjImage (r '' Set.Icc 0 L) (α '' Set.Icc 0 b) =
      metricProjImage (r '' Set.Ici 0) (α '' Set.Icc 0 b) := by
    ext y; simp only [mem_metricProjImage_iff]
    exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hy⟩ ↦ ⟨α s, ⟨s, hs, rfl⟩, (hproj_eq s hs) ▸ hy⟩,
      fun ⟨_, ⟨s, hs, rfl⟩, hy⟩ ↦ ⟨α s, ⟨s, hs, rfl⟩, (hproj_eq s hs).symm ▸ hy⟩⟩
  have hl0 : r t ∈ metricProj (r '' Set.Icc 0 L) (α 0) := (hproj_eq 0 ⟨le_rfl, hb⟩).symm ▸ hr0
  have hlb : r u ∈ metricProj (r '' Set.Icc 0 L) (α b) := (hproj_eq b ⟨hb, le_rfl⟩).symm ▸ hrb
  rcases hX.metricProjImage_net_segment_of_boundary hseg hL_gt hb hα (Or.inl hu) hl0 hlb with
    hleft | hright
  · simpa only [himg_eq] using hleft
  · exfalso
    obtain ⟨z, hz_mem, hz_dist⟩ :=
      hright (r (T + R)) ⟨T + R, ⟨by dsimp [T]; linarith, by dsimp [L]; linarith⟩, rfl⟩
    rw [himg_eq] at hz_mem
    obtain ⟨_, ⟨s, hs, rfl⟩, hz_proj⟩ := mem_metricProjImage_iff.1 hz_mem
    obtain ⟨w, hwT, rfl⟩ := hproj_sub s hs hz_proj
    have hdist_eq : dist (r (T + R)) (r w) = T + R - w := by
      rw [hr (T + R) (by dsimp [T]; linarith) w hwT.1, abs_of_nonneg (by linarith [hwT.2])]
    linarith [hwT.2]

/-- If $s \in [R + 3D, L - R - 3D]$ on a metric segment $l$ of length $L > 2R$ in an $(R, D)$-thin
space and $z \in \pi_{l([0, L])}(A)$ satisfies $d(l(s), z) < 3D$, then there exists $x \in A$ with
$d(l(s), x) < 4D$. -/
theorem IsThinSpace.exists_dist_lt_four_mul_of_dist_lt_three_mul {R D L s : ℝ}
    (hX : IsThinSpace R D X) {l : ℝ → X} (hl : IsMetricSegment l L) (hL : 2 * R < L)
    {A : Set X} {z : X} (hs : s ∈ Set.Icc (R + 3 * D) (L - R - 3 * D))
    (hz : z ∈ metricProjImage (l '' Set.Icc 0 L) A) (hdist : dist (l s) z < 3 * D) :
    ∃ x ∈ A, dist (l s) x < 4 * D := by
  have hR : 0 < R := hX.R_pos
  have hD : 0 < D := hX.D_pos
  obtain ⟨x, hxA, hz_proj⟩ := mem_metricProjImage_iff.1 hz
  obtain ⟨w, hw_Icc, rfl⟩ := hz_proj.1
  have hs_Icc : s ∈ Set.Icc 0 L := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [hl.dist_eq hs_Icc hw_Icc] at hdist
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hdist
  have hx_lt : dist x (l w) < D :=
    hX.dist_lt_of_mem_metricProj_segment hl hL ⟨by linarith [hs.1], by linarith [hs.2]⟩ hz_proj
  refine ⟨x, hxA, ?_⟩
  calc dist (l s) x ≤ dist (l s) (l w) + dist (l w) x := dist_triangle _ _ _
    _ = |s - w| + dist x (l w) := by rw [hl.dist_eq hs_Icc hw_Icc, dist_comm (l w)]
    _ < 3 * D + D := add_lt_add (abs_lt.2 ⟨hlo, hhi⟩) hx_lt
    _ = 4 * D := by ring

end ContinuityLemma

/-! ### `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- **Positive witness**: the real line $\mathbb{R}$ is $(R, D)$-thin for all $0 < D$ and
$20 D \le R$. -/
theorem isThinSpace_real {R D : ℝ} (hD : 0 < D) (hR : 20 * D ≤ R) :
    IsThinSpace R D ℝ := by
  refine ⟨hD, hR, fun r L hr _ t ht x hx ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) hR
  have ht_pos : 0 < t := by linarith [ht.1]
  have ht_lt : t < L := by linarith [ht.2]
  have ht_Icc : t ∈ Set.Icc 0 L := ⟨ht_pos.le, ht_lt.le⟩
  have hx_eq : x = r t := by
    by_contra hne
    set δ : ℝ := min (min t (L - t)) (|x - r t| / 2)
    have hδ_pos : 0 < δ :=
      lt_min (lt_min ht_pos (sub_pos.2 ht_lt)) (half_pos (abs_pos.2 (sub_ne_zero.2 hne)))
    have hδ_t : δ ≤ t := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_Lt : δ ≤ L - t := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_x : δ ≤ |x - r t| / 2 := min_le_right _ _
    have hs₁ : t - δ ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
    have hs₂ : t + δ ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
    have hd₁ := hr.dist_eq hs₁ ht_Icc
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos] at hd₁
    have hd₂ := hr.dist_eq hs₂ ht_Icc
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos] at hd₂
    have hd₁₂ := hr.dist_eq hs₂ hs₁
    rw [Real.dist_eq, show (t + δ) - (t - δ) = 2 * δ by ring,
      abs_of_pos (mul_pos zero_lt_two hδ_pos)] at hd₁₂
    have hboth : r t - δ ∈ r '' Set.Icc 0 L ∧ r t + δ ∈ r '' Set.Icc 0 L := by
      rcases (abs_eq hδ_pos.le).1 hd₁ with h₁ | h₁ <;>
        rcases (abs_eq hδ_pos.le).1 hd₂ with h₂ | h₂
      · rw [show r (t + δ) - r (t - δ) = 0 by linarith, abs_zero] at hd₁₂; linarith
      · exact ⟨⟨t + δ, hs₂, by linarith⟩, ⟨t - δ, hs₁, by linarith⟩⟩
      · exact ⟨⟨t - δ, hs₁, by linarith⟩, ⟨t + δ, hs₂, by linarith⟩⟩
      · rw [show r (t + δ) - r (t - δ) = 0 by linarith, abs_zero] at hd₁₂; linarith
    have hle_sub := dist_le_of_mem_metricProj hx hboth.1
    have hle_add := dist_le_of_mem_metricProj hx hboth.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (sub_neg.2 hlt)] at hδ_x
      rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.2 hlt), abs_of_neg (by linarith)]
        at hle_sub
      linarith
    · rw [abs_of_pos (sub_pos.2 hgt)] at hδ_x
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 hgt), abs_of_pos (by linarith)]
        at hle_add
      linarith
  have hrt_mem : r t ∈ r '' Set.Icc 0 L := ⟨t, ht_Icc, rfl⟩
  rw [hx_eq, infDist_zero_of_mem hrt_mem]
  exact hD

/-- **Negative witness**: the Euclidean plane `EuclideanSpace ℝ (Fin 2)` is not $(R, D)$-thin for
any $R, D \in \mathbb{R}$. -/
theorem not_isThinSpace_euclideanFinTwo (R D : ℝ) :
    ¬ IsThinSpace R D (EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have hD : 0 < D := h.D_pos
  let l : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then s else 0
  have hl : IsMetricLine l := fun s t ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [l, Real.dist_eq, Real.sqrt_sq_eq_abs]
  let p : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else D
  have hlt : Metric.infDist p (Set.range l) < D := h.infDist_range_lt_of_isMetricLine hl p
  have hge : D ≤ Metric.infDist p (Set.range l) := by
    rw [le_infDist (Set.range_nonempty l)]
    rintro _ ⟨s, rfl⟩
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hsum : dist (p 0) (l s 0) ^ 2 + dist (p 1) (l s 1) ^ 2 = s ^ 2 + D ^ 2 := by
      simp [p, l, Real.dist_eq]
    rw [hsum]
    calc D = √(D ^ 2) := (Real.sqrt_sq hD.le).symm
      _ ≤ √(s ^ 2 + D ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  exact lt_irrefl D (hge.trans_lt hlt)

/-- Positive `[Nontrivial]` witness for `Metric.AreDivergentRays` on $\mathbb{R}$: the rays
$t \mapsto t$ and $t \mapsto -t$ are divergent. -/
theorem areDivergentRays_id_neg :
    AreDivergentRays (fun t : ℝ ↦ t) (fun t : ℝ ↦ -t) := by
  rw [areDivergentRays_iff_forall_exists_gt]
  refine ⟨fun s _ t _ ↦ Real.dist_eq s t, fun s _ t _ ↦ ?_, fun C T ↦ ?_⟩
  · rw [Real.dist_eq, neg_sub_neg, abs_sub_comm]
  · refine ⟨max T (max 0 (|C| + 1)), le_max_left _ _, ?_⟩
    set t := max T (max 0 (|C| + 1))
    have ht0 : 0 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have htC : |C| + 1 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by linarith)]
    linarith [le_abs_self C]

end Witnesses

end Metric
