module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Metric Segments, Real-Tree Triangles, and Geodesic Contractibility

This module develops geodesic metric segments and global geometric and topological properties of
metric trees (`Metric.IsRealTree`):

1. **Metric segments on pseudometric and metric spaces** (`Metric.metricSegment`):
   for any pseudometric space $X$ and points $x, y \in X$, `Metric.metricSegment X x y` consists of
   all points $z \in X$ achieving equality $\mathrm{dist}(x, z) + \mathrm{dist}(z, y) =
   \mathrm{dist}(x, y)$ in the triangle inequality, preserved under isometric equivalences and
   containing the image of $[0, 1]$ under every `TauCeti.IsGeodesicSegment`.
2. **Real-tree segment parameterization and $0$-thin geodesic triangles**:
   on a metric tree `[Metric.IsRealTree T]`, every geodesic triangle is $0$-thin
   (`Metric.IsRealTree.metricSegment_subset_union`), every geodesic segment $\gamma$ joining $x$ to
   $y$ has image $\gamma([0, 1]) = [x, y]_T$ (`Metric.IsRealTree.image_Icc_eq_metricSegment`), and
   each distance $s \in [0, \mathrm{dist}(x, y)]$ is realized by a unique point
   `Metric.IsRealTree.pointAtDist x y s` on $[x, y]_T$, inducing the explicit isometric equivalence
   `Metric.IsRealTree.metricSegmentIsometryEquiv` between `[0, dist x y]` and `[x, y]_T`.
3. **Proportional geodesic contraction and interval instances**:
   `Metric.realTreeContract x₀` slides each $x \in T$ proportionally along $[x_0, x]_T$ as a
   $1$-Lipschitz jointly continuous homotopy, establishing `ContractibleSpace`,
   `SimplyConnectedSpace`, and `PathConnectedSpace` on every nonempty metric tree, together with
   `Metric.instIsRealTreePUnit`, `Metric.instIsRealTreeIcc`, and nontrivial positive and negative
   `Metric.IsRealTree` witnesses.

## Main declarations

- `Metric.metricSegment`, `Metric.mem_metricSegment_iff`, `Metric.metricSegment_comm`,
  `Metric.metricSegment_self`, `IsometryEquiv.image_metricSegment`,
  `TauCeti.IsGeodesicSegment.image_Icc_subset_metricSegment`: metric segments and geodesic
  inclusion.
- `Metric.IsRealTree.four_point_ineq`, `Metric.IsRealTree.metricSegment_subset_union`,
  `Metric.IsRealTree.existsUnique_mem_metricSegment_dist_eq`,
  `Metric.IsRealTree.image_Icc_eq_metricSegment`, `Metric.IsRealTree.pointAtDist`,
  `Metric.IsRealTree.metricSegmentIsometryEquiv`: $0$-thin triangles and isometric segment
  parameterization on metric trees.
- `Metric.realTreeContract`, `Metric.lipschitzWith_realTreeContract`,
  `Metric.continuous_realTreeContract`, `Metric.continuous_realTreeContract_Icc`,
  `Metric.IsRealTree.contractibleSpace`, `Metric.IsRealTree.simplyConnectedSpace`,
  `Metric.IsRealTree.pathConnectedSpace`: proportional geodesic contraction and global topology of
  nonempty metric trees.
- `Metric.instIsRealTreePUnit`, `Metric.instIsRealTreeIcc`,
  `Metric.nontrivial_Icc_zero_one`, `Metric.not_isRealTree_pair_zero_one`: interval and point
  metric-tree instances and nontrivial positive/negative witnesses.
-/

@[expose] public section

namespace Metric

/-! ### 1. Metric Segments and Geodesic Curves -/

/-- The *metric segment* $[x, y]_X$ between $x$ and $y$ in a pseudometric space $X$, consisting of
all points $z \in X$ achieving equality $\mathrm{dist}(x, z) + \mathrm{dist}(z, y) =
\mathrm{dist}(x, y)$ in the triangle inequality. -/
def metricSegment (X : Type*) [PseudoMetricSpace X] (x y : X) : Set X :=
  {z | dist x z + dist z y = dist x y}

/-- Definitional unfolding of `Metric.metricSegment`. -/
theorem metricSegment_def (X : Type*) [PseudoMetricSpace X] (x y : X) :
    metricSegment X x y = {z | dist x z + dist z y = dist x y} := rfl

section MetricSegmentPseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A point $z$ lies in `Metric.metricSegment X x y` if and only if
$\mathrm{dist}(x, z) + \mathrm{dist}(z, y) = \mathrm{dist}(x, y)$. -/
@[simp, grind =]
theorem mem_metricSegment_iff {x y z : X} :
    z ∈ metricSegment X x y ↔ dist x z + dist z y = dist x y := Iff.rfl

/-- The left endpoint $x$ belongs to `Metric.metricSegment X x y`. -/
theorem left_mem_metricSegment (x y : X) : x ∈ metricSegment X x y := by simp

/-- The right endpoint $y$ belongs to `Metric.metricSegment X x y`. -/
theorem right_mem_metricSegment (x y : X) : y ∈ metricSegment X x y := by simp

/-- Symmetry $[x, y]_X = [y, x]_X$ of `Metric.metricSegment`. -/
theorem metricSegment_comm (x y : X) : metricSegment X x y = metricSegment X y x := by
  ext z
  simp only [mem_metricSegment_iff, dist_comm x z, dist_comm z y, dist_comm x y, add_comm]

/-- Isometric equivalences preserve membership in `Metric.metricSegment`. -/
theorem _root_.IsometryEquiv.mem_metricSegment_iff (e : X ≃ᵢ Y) {x y z : X} :
    e z ∈ metricSegment Y (e x) (e y) ↔ z ∈ metricSegment X x y := by
  simp only [Metric.mem_metricSegment_iff, e.dist_eq]

/-- Image of `Metric.metricSegment` under an isometric equivalence. -/
@[simp]
theorem _root_.IsometryEquiv.image_metricSegment (e : X ≃ᵢ Y) (x y : X) :
    e '' metricSegment X x y = metricSegment Y (e x) (e y) := by
  ext z
  refine ⟨?_, fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
  · rintro ⟨w, hw, rfl⟩
    exact (e.mem_metricSegment_iff).mpr hw
  · rw [← e.mem_metricSegment_iff, e.apply_symm_apply]
    exact hz

/-- Every point on a geodesic segment $\gamma$ at time $t \in [0, 1]$ lies in
`Metric.metricSegment X x y`. -/
theorem _root_.TauCeti.IsGeodesicSegment.apply_mem_metricSegment {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    γ t ∈ metricSegment X x y := by
  rw [mem_metricSegment_iff, hγ.dist_source_apply ht, hγ.dist_apply_target ht]
  ring

/-- The image of $[0, 1]$ under any geodesic segment from $x$ to $y$ is contained in
`Metric.metricSegment X x y`. -/
theorem _root_.TauCeti.IsGeodesicSegment.image_Icc_subset_metricSegment {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) :
    γ '' Set.Icc (0 : ℝ) 1 ⊆ metricSegment X x y := by
  rintro _ ⟨t, ht, rfl⟩
  exact hγ.apply_mem_metricSegment ht

end MetricSegmentPseudoMetric

section MetricSegmentMetric

variable {X : Type*} [MetricSpace X]

/-- In a metric space, the degenerate metric segment $[x, x]_X$ is the singleton $\{x\}$. -/
@[simp]
theorem metricSegment_self (x : X) : metricSegment X x x = {x} := by
  ext z
  simp only [mem_metricSegment_iff, dist_self, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have h1 : 0 ≤ dist x z := dist_nonneg
  have h2 : 0 ≤ dist z x := dist_nonneg
  exact (dist_eq_zero.mp (by linarith)).symm

end MetricSegmentMetric

/-! ### 2. Real-Tree Segments, $0$-Thin Geodesic Triangles, and Contractibility -/

section RealTreeGeometry

variable {T : Type*} [MetricSpace T] [IsRealTree T]

/-- Four-point $0$-hyperbolic inequality in a metric tree $T$:
$\mathrm{dist}(x, y) + \mathrm{dist}(z, w) \le
\max(\mathrm{dist}(x, z) + \mathrm{dist}(y, w), \mathrm{dist}(x, w) + \mathrm{dist}(y, z))$. -/
theorem IsRealTree.four_point_ineq (x y z w : T) :
    dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) := by
  simpa using (IsRealTree.isGromovHyperbolicWith_zero (T := T)).dist_add_dist_le x y z w

/-- $0$-thinness of geodesic triangles in a metric tree $T$: for all $x, y, z \in T$,
$[x, z]_T \subseteq [x, y]_T \cup [y, z]_T$. -/
theorem IsRealTree.metricSegment_subset_union (x y z : T) :
    metricSegment T x z ⊆ metricSegment T x y ∪ metricSegment T y z := by
  intro w hw
  have h1 := mem_metricSegment_iff.mp hw
  have htri1 := dist_triangle x w y
  have htri2 := dist_triangle y w z
  rcases le_max_iff.mp (IsRealTree.four_point_ineq x z y w) with h | h
  · exact Or.inl (mem_metricSegment_iff.mpr (by linarith [dist_comm y w, dist_comm z w]))
  · exact Or.inr (mem_metricSegment_iff.mpr (by linarith [dist_comm z y]))

/-- Points $u, v$ on a metric segment $[x, y]_T$ in a metric tree satisfy
$\mathrm{dist}(u, v) = |\mathrm{dist}(x, u) - \mathrm{dist}(x, v)|$. -/
theorem IsRealTree.dist_eq_abs_sub_of_mem_metricSegment {x y u v : T}
    (hu : u ∈ metricSegment T x y) (hv : v ∈ metricSegment T x y) :
    dist u v = |dist x u - dist x v| := by
  have hu_eq := mem_metricSegment_iff.mp hu
  have hv_eq := mem_metricSegment_iff.mp hv
  refine le_antisymm ?_ (by rw [dist_comm x u, dist_comm x v]; exact abs_dist_sub_le u v x)
  rcases le_max_iff.mp (IsRealTree.four_point_ineq x y u v) with h | h
  · exact le_trans (by linarith [dist_comm y v]) (le_abs_self _)
  · exact le_trans (by linarith [dist_comm y u]) (neg_le_abs _)

/-- Two points on the same metric segment $[x, y]_T$ at equal distance from $x$ coincide. -/
theorem IsRealTree.eq_of_mem_metricSegment_of_dist_eq {x y u v : T}
    (hu : u ∈ metricSegment T x y) (hv : v ∈ metricSegment T x y)
    (hd : dist x u = dist x v) : u = v := by
  apply dist_eq_zero.mp
  rw [IsRealTree.dist_eq_abs_sub_of_mem_metricSegment hu hv, hd, sub_self, abs_zero]

/-- In a metric tree $T$, for every $s \in [0, \mathrm{dist}(x, y)]$ there exists a unique point
$z \in [x, y]_T$ with $\mathrm{dist}(x, z) = s$. -/
theorem IsRealTree.existsUnique_mem_metricSegment_dist_eq (x y : T) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (dist x y)) :
    ∃! z : T, z ∈ metricSegment T x y ∧ dist x z = s := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  by_cases hxy : dist x y = 0
  · have hs0 : s = 0 := le_antisymm (hxy ▸ hs.2) hs.1
    refine ⟨x, ⟨left_mem_metricSegment x y, by rw [dist_self, hs0]⟩, fun z ⟨hz, hdz⟩ ↦ ?_⟩
    exact IsRealTree.eq_of_mem_metricSegment_of_dist_eq hz (left_mem_metricSegment x y)
      (by rw [hdz, dist_self, hs0])
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    have ht : s / dist x y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hpos.le, (div_le_one hpos).mpr hs.2⟩
    have hdist : dist x (γ (s / dist x y)) = s := by
      rw [hγ.dist_source_apply ht, div_mul_cancel₀ _ hxy]
    refine ⟨γ (s / dist x y), ⟨hγ.apply_mem_metricSegment ht, hdist⟩, fun z ⟨hz, hdz⟩ ↦ ?_⟩
    exact IsRealTree.eq_of_mem_metricSegment_of_dist_eq hz (hγ.apply_mem_metricSegment ht)
      (hdz.trans hdist.symm)

/-- Existence of a point $z \in [x, y]_T$ at distance $s \in [0, \mathrm{dist}(x, y)]$ from $x$ and
distance $\mathrm{dist}(x, y) - s$ from $y$. -/
theorem IsRealTree.exists_mem_metricSegment_dist_eq (x y : T) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (dist x y)) :
    ∃ z ∈ metricSegment T x y, dist x z = s ∧ dist z y = dist x y - s := by
  obtain ⟨z, ⟨hz, hxz⟩, -⟩ := IsRealTree.existsUnique_mem_metricSegment_dist_eq x y hs
  exact ⟨z, hz, hxz, by linarith [mem_metricSegment_iff.mp hz]⟩

/-- In a metric tree $T$, every geodesic segment $\gamma$ from $x$ to $y$ has image
$\gamma([0, 1]) = [x, y]_T$. -/
theorem IsRealTree.image_Icc_eq_metricSegment {γ : ℝ → T} {x y : T}
    (hγ : TauCeti.IsGeodesicSegment γ x y) :
    γ '' Set.Icc (0 : ℝ) 1 = metricSegment T x y := by
  refine Set.Subset.antisymm hγ.image_Icc_subset_metricSegment fun z hz ↦ ?_
  have hmem := mem_metricSegment_iff.mp hz
  have h1 : 0 ≤ dist x z := dist_nonneg
  have h2 : 0 ≤ dist z y := dist_nonneg
  by_cases hxy : dist x y = 0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [hγ.source]
    exact dist_eq_zero.mp (by linarith)
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    have ht : dist x z / dist x y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h1 hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    refine ⟨dist x z / dist x y, ht, ?_⟩
    refine IsRealTree.eq_of_mem_metricSegment_of_dist_eq (hγ.apply_mem_metricSegment ht) hz ?_
    rw [hγ.dist_source_apply ht, div_mul_cancel₀ _ hxy]

/-- The unique point on `Metric.metricSegment T x y` at distance $s \in [0, \mathrm{dist}(x, y)]$
from $x$. -/
noncomputable def IsRealTree.pointAtDist (x y : T) (s : Set.Icc (0 : ℝ) (dist x y)) : T :=
  (IsRealTree.existsUnique_mem_metricSegment_dist_eq x y s.property).choose

/-- Definitional unfolding of `Metric.IsRealTree.pointAtDist`. -/
theorem IsRealTree.pointAtDist_def (x y : T) (s : Set.Icc (0 : ℝ) (dist x y)) :
    IsRealTree.pointAtDist x y s =
      (IsRealTree.existsUnique_mem_metricSegment_dist_eq x y s.property).choose := rfl

/-- `Metric.IsRealTree.pointAtDist x y s` belongs to `Metric.metricSegment T x y`. -/
theorem IsRealTree.pointAtDist_mem_metricSegment (x y : T) (s : Set.Icc (0 : ℝ) (dist x y)) :
    IsRealTree.pointAtDist x y s ∈ metricSegment T x y :=
  (IsRealTree.existsUnique_mem_metricSegment_dist_eq x y s.property).choose_spec.1.1

/-- The distance from $x$ to `Metric.IsRealTree.pointAtDist x y s` equals $s$. -/
@[simp, grind =]
theorem IsRealTree.dist_left_pointAtDist (x y : T) (s : Set.Icc (0 : ℝ) (dist x y)) :
    dist x (IsRealTree.pointAtDist x y s) = s.val :=
  (IsRealTree.existsUnique_mem_metricSegment_dist_eq x y s.property).choose_spec.1.2

/-- The distance from `Metric.IsRealTree.pointAtDist x y s` to $y$ equals
$\mathrm{dist}(x, y) - s$. -/
@[simp, grind =]
theorem IsRealTree.dist_pointAtDist_right (x y : T) (s : Set.Icc (0 : ℝ) (dist x y)) :
    dist (IsRealTree.pointAtDist x y s) y = dist x y - s.val := by
  have h := mem_metricSegment_iff.mp (IsRealTree.pointAtDist_mem_metricSegment x y s)
  linarith [IsRealTree.dist_left_pointAtDist x y s]

/-- Uniqueness characterization of `Metric.IsRealTree.pointAtDist x y s`. -/
theorem IsRealTree.eq_pointAtDist_of_mem_metricSegment {x y z : T}
    {s : Set.Icc (0 : ℝ) (dist x y)} (hz : z ∈ metricSegment T x y) (hdz : dist x z = s.val) :
    z = IsRealTree.pointAtDist x y s :=
  (IsRealTree.existsUnique_mem_metricSegment_dist_eq x y s.property).unique ⟨hz, hdz⟩
    ⟨IsRealTree.pointAtDist_mem_metricSegment x y s, IsRealTree.dist_left_pointAtDist x y s⟩

/-- Canonical isometric equivalence `[0, dist x y] ≃ᵢ metricSegment T x y` in a metric tree $T$. -/
noncomputable def IsRealTree.metricSegmentIsometryEquiv (x y : T) :
    Set.Icc (0 : ℝ) (dist x y) ≃ᵢ metricSegment T x y where
  toFun s := ⟨IsRealTree.pointAtDist x y s, IsRealTree.pointAtDist_mem_metricSegment x y s⟩
  invFun z := ⟨dist x z.val, dist_nonneg, by
    have hz := mem_metricSegment_iff.mp z.property
    have h2 : 0 ≤ dist z.val y := dist_nonneg
    linarith⟩
  left_inv s := Subtype.ext (IsRealTree.dist_left_pointAtDist x y s)
  right_inv z := Subtype.ext (IsRealTree.eq_pointAtDist_of_mem_metricSegment z.property rfl).symm
  isometry_toFun := Isometry.of_dist_eq fun s t ↦ by
    change dist (IsRealTree.pointAtDist x y s) (IsRealTree.pointAtDist x y t) = dist s.val t.val
    rw [IsRealTree.dist_eq_abs_sub_of_mem_metricSegment
      (IsRealTree.pointAtDist_mem_metricSegment x y s)
      (IsRealTree.pointAtDist_mem_metricSegment x y t),
      IsRealTree.dist_left_pointAtDist, IsRealTree.dist_left_pointAtDist, Real.dist_eq]

/-- Definitional unfolding of `Metric.IsRealTree.metricSegmentIsometryEquiv`. -/
theorem IsRealTree.metricSegmentIsometryEquiv_def (x y : T)
    (s : Set.Icc (0 : ℝ) (dist x y)) :
    (IsRealTree.metricSegmentIsometryEquiv x y s).val = IsRealTree.pointAtDist x y s := rfl

/-- Evaluating `Metric.IsRealTree.metricSegmentIsometryEquiv x y` at $s$ yields
`Metric.IsRealTree.pointAtDist x y s` in $T$. -/
@[simp, grind =]
theorem IsRealTree.coe_metricSegmentIsometryEquiv_apply (x y : T)
    (s : Set.Icc (0 : ℝ) (dist x y)) :
    (IsRealTree.metricSegmentIsometryEquiv x y s : T) = IsRealTree.pointAtDist x y s := rfl

/-- The inverse of `Metric.IsRealTree.metricSegmentIsometryEquiv x y` maps $z \in [x, y]_T$ to
$\mathrm{dist}(x, z) \in [0, \mathrm{dist}(x, y)]$. -/
@[simp, grind =]
theorem IsRealTree.metricSegmentIsometryEquiv_symm_apply_coe (x y : T)
    (z : metricSegment T x y) :
    ((IsRealTree.metricSegmentIsometryEquiv x y).symm z : ℝ) = dist x z.val := rfl

private lemma dist_le_of_mem_metricSegment_mul {x y x₀ z w : T} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ metricSegment T x₀ x) (hdz : dist x₀ z = s * dist x₀ x)
    (hw : w ∈ metricSegment T x₀ y) (hdw : dist x₀ w = s * dist x₀ y) :
    dist z w ≤ dist x y := by
  have hz_sum := mem_metricSegment_iff.mp hz
  have hw_sum := mem_metricSegment_iff.mp hw
  have hzx : dist z x = (1 - s) * dist x₀ x := by linarith
  have hwy : dist w y = (1 - s) * dist x₀ y := by linarith
  by_cases hs0 : s = 0
  · subst hs0
    simp only [zero_mul] at hdz hdw
    rw [(dist_eq_zero.mp hdz).symm, (dist_eq_zero.mp hdw).symm, dist_self]
    exact dist_nonneg
  · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have h1s_nonneg : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have htri1 : dist x₀ y ≤ dist x₀ x + dist x y := dist_triangle x₀ x y
    have htri2 : dist x₀ x ≤ dist x₀ y + dist x y := by
      simpa [dist_comm x y] using dist_triangle x₀ y x
    have hd_nonneg : 0 ≤ dist x y := dist_nonneg
    have hdx0 : 0 ≤ dist x₀ x := dist_nonneg
    have hdy0 : 0 ≤ dist x₀ y := dist_nonneg
    rcases le_max_iff.mp (IsRealTree.four_point_ineq z w x x₀) with h1 | h2
    · rw [dist_comm x x₀, dist_comm w x₀] at h1
      nlinarith
    · rcases le_max_iff.mp (IsRealTree.four_point_ineq w z y x₀) with h3 | h4
      · rw [dist_comm w z, dist_comm y x₀, dist_comm z x₀] at h3
        nlinarith
      · rcases le_max_iff.mp (IsRealTree.four_point_ineq x w y z) with h5 | h6
        · rw [dist_comm x x₀, dist_comm z x₀, dist_comm w x] at h2
          rw [dist_comm w z, dist_comm y x₀, dist_comm w x₀, dist_comm z y] at h4
          rw [dist_comm w z] at h5
          nlinarith
        · rw [dist_comm x x₀, dist_comm z x₀, dist_comm w x] at h2
          rw [dist_comm w z, dist_comm y x₀, dist_comm w x₀, dist_comm z y] at h4
          rw [dist_comm x z] at h6
          nlinarith

/-- Proportional geodesic retraction on a metric tree $T$ toward basepoint $x_0 \in T$, sending
$(t, x)$ to the unique point on $[x_0, x]_T$ at distance
$\max(0, \min(1, t)) \cdot \mathrm{dist}(x_0, x)$ from $x_0$. -/
noncomputable def realTreeContract (x₀ : T) (t : ℝ) (x : T) : T :=
  IsRealTree.pointAtDist x₀ x ⟨max 0 (min 1 t) * dist x₀ x,
    mul_nonneg (le_max_left _ _) dist_nonneg,
    mul_le_of_le_one_left dist_nonneg (max_le zero_le_one (min_le_left _ _))⟩

/-- Definitional unfolding of `Metric.realTreeContract`. -/
theorem realTreeContract_def (x₀ : T) (t : ℝ) (x : T) :
    realTreeContract x₀ t x =
      IsRealTree.pointAtDist x₀ x ⟨max 0 (min 1 t) * dist x₀ x,
        mul_nonneg (le_max_left _ _) dist_nonneg,
        mul_le_of_le_one_left dist_nonneg (max_le zero_le_one (min_le_left _ _))⟩ := rfl

/-- `Metric.realTreeContract x₀ t x` lies on `Metric.metricSegment T x₀ x`. -/
theorem realTreeContract_mem_metricSegment (x₀ : T) (t : ℝ) (x : T) :
    realTreeContract x₀ t x ∈ metricSegment T x₀ x :=
  IsRealTree.pointAtDist_mem_metricSegment x₀ x _

/-- The distance from basepoint $x_0$ to `Metric.realTreeContract x₀ t x` is
$\max(0, \min(1, t)) \cdot \mathrm{dist}(x_0, x)$. -/
@[simp, grind =]
theorem dist_left_realTreeContract (x₀ : T) (t : ℝ) (x : T) :
    dist x₀ (realTreeContract x₀ t x) = max 0 (min 1 t) * dist x₀ x :=
  IsRealTree.dist_left_pointAtDist x₀ x _

/-- For $t \in [0, 1]$, `Metric.realTreeContract x₀ t x` is at distance $t \cdot \mathrm{dist}(x_0,
x)$ from $x_0$. -/
theorem dist_left_realTreeContract_of_mem_Icc (x₀ : T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : T) : dist x₀ (realTreeContract x₀ t x) = t * dist x₀ x := by
  rw [dist_left_realTreeContract, min_eq_right ht.2, max_eq_right ht.1]

/-- The distance from `Metric.realTreeContract x₀ t x` to $x$ is
$(1 - \max(0, \min(1, t))) \cdot \mathrm{dist}(x_0, x)$. -/
@[simp, grind =]
theorem dist_realTreeContract_right (x₀ : T) (t : ℝ) (x : T) :
    dist (realTreeContract x₀ t x) x = (1 - max 0 (min 1 t)) * dist x₀ x := by
  rw [realTreeContract_def, IsRealTree.dist_pointAtDist_right]
  ring

/-- For $t \in [0, 1]$, `Metric.realTreeContract x₀ t x` is at distance
$(1 - t) \cdot \mathrm{dist}(x_0, x)$ from $x$. -/
theorem dist_realTreeContract_right_of_mem_Icc (x₀ : T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : T) : dist (realTreeContract x₀ t x) x = (1 - t) * dist x₀ x := by
  rw [dist_realTreeContract_right, min_eq_right ht.2, max_eq_right ht.1]

/-- At parameter $t = 0$, `Metric.realTreeContract x₀ 0 x` collapses every point $x$ to $x_0$. -/
@[simp, grind =]
theorem realTreeContract_zero (x₀ x : T) : realTreeContract x₀ 0 x = x₀ := by
  apply (dist_eq_zero.mp ?_).symm
  rw [dist_left_realTreeContract, min_eq_right zero_le_one, max_self, zero_mul]

/-- At parameter $t = 1$, `Metric.realTreeContract x₀ 1 x` is the identity on $T$. -/
@[simp, grind =]
theorem realTreeContract_one (x₀ x : T) : realTreeContract x₀ 1 x = x := by
  apply dist_eq_zero.mp
  rw [dist_realTreeContract_right, min_self, max_eq_right zero_le_one, sub_self, zero_mul]

/-- `Metric.realTreeContract x₀ t` fixes the basepoint $x_0$ for every $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem realTreeContract_self (x₀ : T) (t : ℝ) : realTreeContract x₀ t x₀ = x₀ := by
  apply (dist_eq_zero.mp ?_).symm
  rw [dist_left_realTreeContract, dist_self, mul_zero]

/-- For every parameter $t \in \mathbb{R}$, `Metric.realTreeContract x₀ t` is non-expansive
($\mathrm{dist}(H_t(x), H_t(y)) \le \mathrm{dist}(x, y)$). -/
theorem dist_realTreeContract_le (x₀ : T) (t : ℝ) (x y : T) :
    dist (realTreeContract x₀ t x) (realTreeContract x₀ t y) ≤ dist x y :=
  dist_le_of_mem_metricSegment_mul ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    (realTreeContract_mem_metricSegment x₀ t x) (dist_left_realTreeContract x₀ t x)
    (realTreeContract_mem_metricSegment x₀ t y) (dist_left_realTreeContract x₀ t y)

/-- For every parameter $t \in \mathbb{R}$ (and in particular $t \in [0, 1]$),
`Metric.realTreeContract x₀ t` is $1$-Lipschitz in $x$. -/
theorem lipschitzWith_realTreeContract (x₀ : T) (t : ℝ) :
    LipschitzWith 1 (realTreeContract x₀ t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using dist_realTreeContract_le x₀ t x y

private lemma dist_realTreeContract_time_le (x₀ : T) (t₁ t₂ : ℝ) (x : T) :
    dist (realTreeContract x₀ t₁ x) (realTreeContract x₀ t₂ x) ≤ |t₁ - t₂| * dist x₀ x := by
  rw [IsRealTree.dist_eq_abs_sub_of_mem_metricSegment
    (realTreeContract_mem_metricSegment x₀ t₁ x) (realTreeContract_mem_metricSegment x₀ t₂ x),
    dist_left_realTreeContract, dist_left_realTreeContract,
    show max 0 (min 1 t₁) * dist x₀ x - max 0 (min 1 t₂) * dist x₀ x =
      (max 0 (min 1 t₁) - max 0 (min 1 t₂)) * dist x₀ x by ring,
    abs_mul, abs_of_nonneg dist_nonneg]
  refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
  exact ((abs_max_sub_max_le_max 0 (min 1 t₁) 0 (min 1 t₂)).trans (by simp [abs_nonneg])).trans
    ((abs_min_sub_min_le_max 1 t₁ 1 t₂).trans (by simp [abs_nonneg]))

/-- Joint continuity of `Metric.realTreeContract x₀` on $\mathbb{R} \times T$. -/
theorem continuous_realTreeContract (x₀ : T) :
    Continuous (fun p : ℝ × T ↦ realTreeContract x₀ p.1 p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨t₁, x₁⟩ ε hε
  let δ := min (ε / 2) (ε / (2 * (dist x₀ x₁ + 1)))
  refine ⟨δ, lt_min (by positivity) (div_pos (by positivity) (by positivity)), ?_⟩
  rintro ⟨t₂, x₂⟩ hd
  have hdt : |t₂ - t₁| < ε / (2 * (dist x₀ x₁ + 1)) :=
    (Real.dist_eq t₂ t₁ ▸ (le_max_left _ _).trans_lt hd).trans_le (min_le_right _ _)
  have hdx : dist x₂ x₁ < ε / 2 := ((le_max_right _ _).trans_lt hd).trans_le (min_le_left _ _)
  have hstep1 : dist (realTreeContract x₀ t₂ x₂) (realTreeContract x₀ t₂ x₁) ≤ dist x₂ x₁ :=
    dist_realTreeContract_le x₀ t₂ x₂ x₁
  have hstep2 : dist (realTreeContract x₀ t₂ x₁) (realTreeContract x₀ t₁ x₁) < ε / 2 := by
    calc dist (realTreeContract x₀ t₂ x₁) (realTreeContract x₀ t₁ x₁)
        ≤ |t₂ - t₁| * dist x₀ x₁ := dist_realTreeContract_time_le x₀ t₂ t₁ x₁
      _ ≤ |t₂ - t₁| * (dist x₀ x₁ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (ε / (2 * (dist x₀ x₁ + 1))) * (dist x₀ x₁ + 1) :=
          mul_lt_mul_of_pos_right hdt (by positivity)
      _ = ε / 2 := by field_simp
  linarith [dist_triangle (realTreeContract x₀ t₂ x₂) (realTreeContract x₀ t₂ x₁)
    (realTreeContract x₀ t₁ x₁)]

/-- Joint continuity of `Metric.realTreeContract x₀` restricted to $[0, 1] \times T$. -/
theorem continuous_realTreeContract_Icc (x₀ : T) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × T ↦ realTreeContract x₀ p.1.val p.2) :=
  (continuous_realTreeContract x₀).comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)

/-- Every nonempty metric tree (`Metric.IsRealTree`) is contractible (`ContractibleSpace`). -/
theorem IsRealTree.contractibleSpace [Nonempty T] : ContractibleSpace T := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty T)
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨x₀, ⟨{
    toFun := fun p ↦ realTreeContract x₀ (1 - p.1.val) p.2
    continuous_toFun := (continuous_realTreeContract x₀).comp
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd)
    map_zero_left := fun x ↦ by simp
    map_one_left := fun x ↦ by simp }⟩⟩

/-- Every nonempty metric tree (`Metric.IsRealTree`) is simply connected
(`SimplyConnectedSpace`). -/
theorem IsRealTree.simplyConnectedSpace [Nonempty T] : SimplyConnectedSpace T := by
  have := IsRealTree.contractibleSpace (T := T)
  infer_instance

/-- Every nonempty metric tree (`Metric.IsRealTree`) is path-connected (`PathConnectedSpace`). -/
theorem IsRealTree.pathConnectedSpace [Nonempty T] : PathConnectedSpace T := by
  have := IsRealTree.simplyConnectedSpace (T := T)
  infer_instance

end RealTreeGeometry

/-- The one-point metric space `PUnit` is a metric tree (`Metric.IsRealTree`). -/
instance instIsRealTreePUnit : IsRealTree PUnit where
  exists_isGeodesicSegment x y :=
    ⟨fun _ ↦ x, rfl, Subsingleton.elim x y, fun _ _ _ _ ↦ by simp⟩
  isGromovHyperbolicWith_zero := by
    rw [isGromovHyperbolicWith_iff_four_point]
    exact ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- Every closed real interval `Set.Icc a b` (in particular `Set.Icc (0 : ℝ) L` for $0 \le L$) is a
metric tree (`Metric.IsRealTree`). -/
instance instIsRealTreeIcc (a b : ℝ) : IsRealTree (Set.Icc a b) where
  exists_isGeodesicSegment x y := by
    let γ : ℝ → Set.Icc a b := fun t ↦
      ⟨AffineMap.lineMap x.val y.val (max 0 (min 1 t)), by
        have hs0 : 0 ≤ max 0 (min 1 t) := le_max_left _ _
        have hs1 : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        rw [AffineMap.lineMap_apply_ring']
        exact ⟨by nlinarith [x.property.1, y.property.1], by nlinarith [x.property.2,
            y.property.2]⟩⟩
    refine ⟨γ, Subtype.ext (by simp [γ]), Subtype.ext (by simp [γ]), fun s hs t ht ↦ ?_⟩
    change dist (AffineMap.lineMap x.val y.val (max 0 (min 1 s)))
      (AffineMap.lineMap x.val y.val (max 0 (min 1 t))) = |s - t| * dist x.val y.val
    rw [min_eq_right hs.2, max_eq_right hs.1, min_eq_right ht.2, max_eq_right ht.1,
      dist_lineMap_lineMap, Real.dist_eq]
  isGromovHyperbolicWith_zero := isGromovHyperbolicWith_zero_real.subtype _

/-- Positive nontrivial witness for `Metric.IsRealTree`: the unit interval `Set.Icc (0 : ℝ) 1` is
nontrivial and satisfies `Metric.IsRealTree`. -/
theorem nontrivial_Icc_zero_one :
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧ IsRealTree (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, fun h ↦
      zero_ne_one (congrArg Subtype.val h)⟩,
    inferInstance⟩

/-- Negative nontrivial witness for `Metric.IsRealTree`: the two-point discrete subspace
`({0, 1} : Set ℝ)` is nontrivial and is not a metric tree. -/
theorem not_isRealTree_pair_zero_one :
    Nontrivial ({0, 1} : Set ℝ) ∧ ¬ IsRealTree ({0, 1} : Set ℝ) := by
  refine ⟨⟨⟨0, by simp⟩, ⟨1, by simp⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩, fun hT ↦ ?_⟩
  obtain ⟨m, hm0, hm1, -⟩ :=
    IsRealTree.exists_midpoint (T := ({0, 1} : Set ℝ)) ⟨0, by simp⟩ ⟨1, by simp⟩
  have hd01 : dist (⟨0, by simp⟩ : ({0, 1} : Set ℝ)) ⟨1, by simp⟩ = 1 := by
    change dist (0 : ℝ) 1 = 1
    norm_num [Real.dist_eq]
  rcases m.property with hm | hm
  · have h0 : dist m ⟨0, by simp⟩ = 0 := by
      change dist m.val (0 : ℝ) = 0
      rw [hm, dist_self]
    linarith
  · have h1 : dist m ⟨1, by simp⟩ = 0 := by
      change dist m.val (1 : ℝ) = 0
      rw [Set.mem_singleton_iff.mp hm, dist_self]
    linarith

end Metric
