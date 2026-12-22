module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Simplex

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Equilateral Simplices, Circumcenter-Centroid Coincidence, and Scale Similarity

This module develops the affine, metric, and angular geometry of simplex medians and Euclidean
equilateral triangles over real affine spaces and Euclidean affine torsors:

* **Affine simplex medians and strict betweenness**: for any $n$-simplex $s$ ($n \ge 1$) in a real
  affine space $P$, each vertex $p_i$ is distinct from its opposite-facet centroid $F_i$, the
  simplex centroid satisfies $G = \frac{n}{n + 1}(F_i -_{\mathrm{v}} p_i) +_{\mathrm{v}} p_i$, and
  $G$ lies strictly between $p_i$ and $F_i$. Specializing to triangles ($n = 2$), $F_i$ coincides
  with the opposite-side midpoint $M_{jk}$, so $G$ divides $[p_i, M_{jk}]$ strictly in ratio
  $2: 1$. In normed affine torsors, distinct simplex vertices have strictly positive distance and
  equilateral $n$-simplices ($n \ge 1$) have a common positive edge length.
* **Equiangular $\pi / 3$ characterizations**: a Euclidean triangle is equilateral if and only if
  two (equivalently all three, or all ordered triples of distinct) interior angles equal $\pi / 3$.
* **Perpendicular bisectors, circumcenter-centroid coincidence, and median invariants**: every
  simplex circumcenter lies on all edge perpendicular bisectors; a Euclidean triangle is equilateral
  if and only if its centroid coincides with its circumcenter, in which case its medians,
  circumradius, in-median segments, and $\pi / 2$ and $\pi / 6$ median angles admit exact closed
  forms.
* **Planar model equilateral triangles and scale similarity**: explicit coordinate models
  $\Delta_{\mathrm{eq}}(a)$ ($a > 0$) and the non-equilateral right-isosceles witness
  $\Delta_{\mathrm{rt}}$ in $\mathbb{R}^2$, origin-centered scale homothety between distinct scales,
  and non-existence of vertex-preserving metric isometries for $a_1 \ne a_2$ despite identical
  $\pi / 3$ interior angles.

## Main declarations

* `Affine.Simplex.point_ne_faceOppositeCentroid`,
  `Affine.Simplex.centroid_eq_div_smul_faceOppositeCentroid_vsub_point_vadd`,
  `Affine.Simplex.sbtw_point_centroid_faceOppositeCentroid`: non-degeneracy, affine ratio formula,
  and strict betweenness of the centroid along every simplex median.
* `Affine.Triangle.faceOppositeCentroid_eq_midpoint`,
  `Affine.Triangle.sbtw_point_centroid_midpoint`: triangle opposite-facet centroids equal side
  midpoints, with strict betweenness of the centroid.
* `Affine.Triangle.equilateral_of_angle_eq_pi_div_three`,
  `Affine.Triangle.equilateral_tfae`,
  `Affine.Triangle.equilateral_iff_angles_eq_pi_div_three`,
  `Affine.Triangle.equilateral_iff_forall_angle_eq_pi_div_three`: two-angle sufficiency and
  three-way equivalence characterizing Euclidean equilateral triangles by $\pi / 3$ interior angles.
* `Affine.Simplex.circumcenter_mem_perpBisector`,
  `Affine.Simplex.Equilateral.centroid_eq_circumcenter`,
  `Affine.Triangle.centroid_eq_circumcenter_iff_equilateral`: perpendicular-bisector incidence of
  the circumcenter and coincidence of centroid and circumcenter for equilateral triangles, together
  with closed-form metric and angular median identities.
* `EuclideanGeometry.modelEquilateralVertices`, `EuclideanGeometry.modelEquilateralTriangle`,
  `EuclideanGeometry.rightIsoscelesVertices`, `EuclideanGeometry.rightIsoscelesTriangle`: planar
  coordinate models in $\mathbb{R}^2$, scale homothety, non-isometry across distinct scales, and
  nontrivial positive and negative equilateral witnesses.

## Source correspondence

* Subsection:
  - Proposition:
    `Affine.Simplex.point_ne_faceOppositeCentroid`,
    `Affine.Simplex.faceOppositeCentroid_ne_point`,
    `Affine.Simplex.centroid_eq_div_smul_faceOppositeCentroid_vsub_point_vadd`,
    `Affine.Simplex.centroid_eq_lineMap_point_faceOppositeCentroid`,
    `Affine.Simplex.sbtw_point_centroid_faceOppositeCentroid`,
    `Affine.Triangle.faceOppositeCentroid_eq_midpoint`,
    `Affine.Triangle.sbtw_point_centroid_midpoint`,
    `Affine.Simplex.dist_points_pos`,
    `Affine.Simplex.Equilateral.exists_pos_dist_eq`.
  - Theorem:
    `Affine.Simplex.Equilateral.angle_eq_pi_div_three` (from `Mathlib.Geometry.Euclidean.Simplex`),
    `Affine.Triangle.equilateral_of_angle_eq_pi_div_three`,
    `Affine.Triangle.equilateral_iff_angles_eq_pi_div_three`,
    `Affine.Triangle.equilateral_iff_forall_angle_eq_pi_div_three`,
    `Affine.Triangle.equilateral_tfae`.
  - Theorem:
    `Affine.Simplex.circumcenter_mem_perpBisector`,
    `Affine.Triangle.dist_point_centroid_eq_two_thirds_dist_midpoint`,
    `Affine.Triangle.dist_centroid_midpoint_eq_one_third_dist_midpoint`,
    `Affine.Simplex.Equilateral.dist_point_midpoint`,
    `Affine.Simplex.Equilateral.centroid_eq_circumcenter`,
    `Affine.Triangle.centroid_eq_circumcenter_iff_equilateral`,
    `Affine.Simplex.Equilateral.sbtw_point_circumcenter_midpoint`,
    `Affine.Simplex.Equilateral.circumradius_eq_dist_div_sqrt_three`,
    `Affine.Simplex.Equilateral.dist_point_circumcenter`,
    `Affine.Simplex.Equilateral.dist_circumcenter_midpoint`,
    `Affine.Simplex.Equilateral.dist_circumcenter_midpoint_eq_one_third_dist`,
    `Affine.Simplex.Equilateral.dist_point_circumcenter_eq_two_thirds_dist`,
    `Affine.Simplex.Equilateral.circumradius_eq_two_mul_dist_circumcenter_midpoint`,
    `Affine.Simplex.Equilateral.angle_point_midpoint_point`,
    `Affine.Simplex.Equilateral.angle_circumcenter_midpoint_point`,
    `Affine.Simplex.Equilateral.angle_point_point_midpoint`,
    `Affine.Simplex.Equilateral.angle_point_point_circumcenter`.
  - Proposition:
    `EuclideanGeometry.modelEquilateralVertices`,
    `EuclideanGeometry.modelEquilateralVertices_def`,
    `EuclideanGeometry.modelEquilateralVertices_zero`,
    `EuclideanGeometry.modelEquilateralVertices_one`,
    `EuclideanGeometry.modelEquilateralVertices_two`,
    `EuclideanGeometry.affineIndependent_modelEquilateralVertices`,
    `EuclideanGeometry.modelEquilateralTriangle`,
    `EuclideanGeometry.modelEquilateralTriangle_def`,
    `EuclideanGeometry.modelEquilateralTriangle_points`,
    `EuclideanGeometry.dist_modelEquilateralTriangle_points`,
    `EuclideanGeometry.equilateral_modelEquilateralTriangle`,
    `EuclideanGeometry.smul_modelEquilateralTriangle_points`,
    `EuclideanGeometry.not_exists_isometry_modelEquilateralTriangle`,
    `EuclideanGeometry.angle_modelEquilateralTriangle_eq_pi_div_three`,
    `EuclideanGeometry.not_isometric_and_angles_eq_pi_div_three_modelEquilateralTriangle`,
    `EuclideanGeometry.rightIsoscelesVertices`,
    `EuclideanGeometry.rightIsoscelesVertices_def`,
    `EuclideanGeometry.rightIsoscelesVertices_zero`,
    `EuclideanGeometry.rightIsoscelesVertices_one`,
    `EuclideanGeometry.rightIsoscelesVertices_two`,
    `EuclideanGeometry.affineIndependent_rightIsoscelesVertices`,
    `EuclideanGeometry.rightIsoscelesTriangle`,
    `EuclideanGeometry.rightIsoscelesTriangle_def`,
    `EuclideanGeometry.rightIsoscelesTriangle_points`,
    `EuclideanGeometry.not_equilateral_rightIsoscelesTriangle`,
    `EuclideanGeometry.exists_equilateral_and_not_equilateral_triangle_euclideanFinTwo`.
-/

@[expose] public section

open scoped EuclideanGeometry RealInnerProductSpace

/-! ### Affine simplex medians, opposite-side midpoints, and edge positivity -/

namespace Affine.Simplex

section RealAffine

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] {n : ℕ} [NeZero n]

/-- In an affine $n$-simplex ($n \ge 1$) over $\mathbb{R}$, every vertex is distinct from the
centroid of its opposite facet. -/
theorem point_ne_faceOppositeCentroid (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    s.points i ≠ s.faceOppositeCentroid i := by
  intro h
  have hsmul := s.smul_centroid_vsub_point_eq_smul_faceOppositeCentroid_vsub_point i
  rw [← h, vsub_self, smul_zero] at hsmul
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hcent : s.centroid = s.points i :=
    vsub_eq_zero_iff_eq.mp ((smul_eq_zero_iff_right hn1).mp hsmul)
  have hne_univ : ({i} : Set (Fin (n + 1))) ≠ Set.univ := by
    intro huniv
    let j₁ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ (NeZero.pos n)⟩
    have hj0 : (0 : Fin (n + 1)) = i := Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ _)
    have hj1 : j₁ = i := Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ _)
    exact Nat.zero_ne_one (congrArg Fin.val (hj0.trans hj1.symm))
  apply s.centroid_notMem_affineSpan_of_ne_univ hne_univ
  rw [hcent, Set.image_singleton]
  exact mem_affineSpan ℝ (Set.mem_singleton _)

/-- Symmetry variant of `Affine.Simplex.point_ne_faceOppositeCentroid`. -/
theorem faceOppositeCentroid_ne_point (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    s.faceOppositeCentroid i ≠ s.points i :=
  (s.point_ne_faceOppositeCentroid i).symm

/-- The centroid of an affine $n$-simplex ($n \ge 1$) over $\mathbb{R}$ lies at ratio
$n / (n + 1)$ from vertex $p_i$ toward the opposite-facet centroid $F_i$. -/
theorem centroid_eq_div_smul_faceOppositeCentroid_vsub_point_vadd
    (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    s.centroid = ((n : ℝ) / (n + 1 : ℝ)) • (s.faceOppositeCentroid i -ᵥ s.points i) +ᵥ
      s.points i := by
  rw [eq_vadd_iff_vsub_eq]
  have hsmul := s.smul_centroid_vsub_point_eq_smul_faceOppositeCentroid_vsub_point i
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  calc
    s.centroid -ᵥ s.points i
      = (n + 1 : ℝ)⁻¹ • ((n + 1 : ℝ) • (s.centroid -ᵥ s.points i)) := by
        rw [smul_smul, inv_mul_cancel₀ hn1, one_smul]
    _ = ((n : ℝ) / (n + 1 : ℝ)) • (s.faceOppositeCentroid i -ᵥ s.points i) := by
        rw [hsmul, smul_smul, div_eq_inv_mul]

/-- `AffineMap.lineMap` form of
`Affine.Simplex.centroid_eq_div_smul_faceOppositeCentroid_vsub_point_vadd`. -/
theorem centroid_eq_lineMap_point_faceOppositeCentroid
    (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    s.centroid = AffineMap.lineMap (s.points i) (s.faceOppositeCentroid i)
      ((n : ℝ) / (n + 1 : ℝ)) := by
  rw [AffineMap.lineMap_apply]
  exact s.centroid_eq_div_smul_faceOppositeCentroid_vsub_point_vadd i

/-- In an affine $n$-simplex ($n \ge 1$) over $\mathbb{R}$, the centroid lies strictly between each
vertex and the centroid of the opposite facet. -/
theorem sbtw_point_centroid_faceOppositeCentroid (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    Sbtw ℝ (s.points i) s.centroid (s.faceOppositeCentroid i) := by
  rw [s.centroid_eq_lineMap_point_faceOppositeCentroid i, sbtw_lineMap_iff]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  exact ⟨s.point_ne_faceOppositeCentroid i, div_pos hn hn1, (div_lt_one hn1).mpr (by linarith)⟩

end RealAffine

section Normed

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Distinct vertices of an affine simplex in a normed affine torsor sit at strictly positive
distance. -/
theorem dist_points_pos {n : ℕ} (s : Affine.Simplex ℝ P n) {i j : Fin (n + 1)} (hij : i ≠ j) :
    0 < dist (s.points i) (s.points j) :=
  dist_pos.mpr (s.independent.injective.ne hij)

/-- Every equilateral $n$-simplex ($n \ge 1$) in a normed affine torsor has a common strictly
positive edge length $a > 0$. -/
theorem Equilateral.exists_pos_dist_eq {n : ℕ} [NeZero n] {s : Affine.Simplex ℝ P n}
    (hs : s.Equilateral) :
    ∃ a > 0, ∀ i j : Fin (n + 1), i ≠ j → dist (s.points i) (s.points j) = a := by
  let i₁ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ (NeZero.pos n)⟩
  have h01 : (0 : Fin (n + 1)) ≠ i₁ := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  refine ⟨dist (s.points 0) (s.points i₁), s.dist_points_pos h01, fun i j hij ↦ ?_⟩
  exact hs.dist_eq hij h01

end Normed

end Affine.Simplex

namespace Affine.Triangle

section RealAffine

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

private lemma compl_singleton_fin_three {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : ({i}ᶜ : Finset (Fin 3)) = {j, k} := by
  ext x
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases x <;> simp_all

/-- In an affine triangle over $\mathbb{R}$, the centroid of the facet opposite vertex $p_i$
coincides with the midpoint of the opposite edge $[p_j, p_k]$ for pairwise distinct $i, j, k$. -/
theorem faceOppositeCentroid_eq_midpoint (T : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    T.faceOppositeCentroid i = midpoint ℝ (T.points j) (T.points k) := by
  rw [Affine.Simplex.faceOppositeCentroid_eq_affineCombination,
    compl_singleton_fin_three hij hjk hik]
  have hw : ∑ x ∈ ({j, k} : Finset (Fin 3)), ((2 : ℕ) : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_pair hjk]
    norm_num
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw (T.points j),
    Finset.weightedVSubOfPoint_apply, Finset.sum_pair hjk, vsub_self, smul_zero, zero_add,
    midpoint, AffineMap.lineMap_apply, invOf_eq_inv, Nat.cast_ofNat]

/-- In an affine triangle over $\mathbb{R}$, the centroid lies strictly between each vertex $p_i$
and the midpoint of the opposite side $[p_j, p_k]$. -/
theorem sbtw_point_centroid_midpoint (T : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Sbtw ℝ (T.points i) T.centroid (midpoint ℝ (T.points j) (T.points k)) := by
  rw [← T.faceOppositeCentroid_eq_midpoint hij hjk hik]
  exact T.sbtw_point_centroid_faceOppositeCentroid i

end RealAffine

end Affine.Triangle

/-! ### Equiangular $\pi / 3$ characterization of Euclidean equilateral triangles -/

namespace Affine.Triangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- If two interior angles $\angle(p_0, p_1, p_2)$ and $\angle(p_1, p_2, p_0)$ of a Euclidean
triangle equal $\pi / 3$, then the triangle is equilateral. -/
theorem equilateral_of_angle_eq_pi_div_three (T : Affine.Triangle ℝ P)
    (h012 : ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 3)
    (h120 : ∠ (T.points 1) (T.points 2) (T.points 0) = Real.pi / 3) :
    T.Equilateral := by
  have h10 : T.points 1 ≠ T.points 0 := T.independent.injective.ne (by decide)
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (T.points 2) h10
  have h201 : ∠ (T.points 2) (T.points 0) (T.points 1) = Real.pi / 3 := by linarith
  have hpi_ne : Real.pi / 3 ≠ Real.pi := by linarith [Real.pi_pos]
  have hd0 : dist (T.points 0) (T.points 1) = dist (T.points 0) (T.points 2) := by
    apply EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi
    · rw [h012, EuclideanGeometry.angle_comm (T.points 0) (T.points 2) (T.points 1), h120]
    · rw [EuclideanGeometry.angle_comm (T.points 1) (T.points 0) (T.points 2), h201]
      exact hpi_ne
  have hd1 : dist (T.points 1) (T.points 0) = dist (T.points 1) (T.points 2) := by
    apply EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi
    · rw [EuclideanGeometry.angle_comm (T.points 1) (T.points 0) (T.points 2), h201, h120]
    · rw [h012]
      exact hpi_ne
  rw [equilateral_iff_dist_01_eq_02_and_dist_01_eq_12]
  exact ⟨hd0, by rwa [dist_comm] at hd1⟩

/-- A Euclidean triangle is equilateral if and only if its three cyclic interior angles equal
$\pi / 3$. -/
theorem equilateral_iff_angles_eq_pi_div_three (T : Affine.Triangle ℝ P) :
    T.Equilateral ↔
      ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 3 ∧
        ∠ (T.points 1) (T.points 2) (T.points 0) = Real.pi / 3 ∧
        ∠ (T.points 2) (T.points 0) (T.points 1) = Real.pi / 3 :=
  ⟨fun h ↦ ⟨h.angle_eq_pi_div_three (by decide) (by decide) (by decide),
    h.angle_eq_pi_div_three (by decide) (by decide) (by decide),
    h.angle_eq_pi_div_three (by decide) (by decide) (by decide)⟩,
   fun ⟨h012, h120, _⟩ ↦ T.equilateral_of_angle_eq_pi_div_three h012 h120⟩

/-- A Euclidean triangle is equilateral if and only if $\angle(p_i, p_j, p_k) = \pi / 3$ for every
triple of pairwise distinct vertices $i, j, k$. -/
theorem equilateral_iff_forall_angle_eq_pi_div_three (T : Affine.Triangle ℝ P) :
    T.Equilateral ↔
      ∀ ⦃i j k : Fin 3⦄, i ≠ j → j ≠ k → i ≠ k →
        ∠ (T.points i) (T.points j) (T.points k) = Real.pi / 3 :=
  ⟨fun h _ _ _ hij hjk hik ↦ h.angle_eq_pi_div_three hij hik hjk,
   fun h ↦ T.equilateral_of_angle_eq_pi_div_three
     (h (by decide) (by decide) (by decide)) (h (by decide) (by decide) (by decide))⟩

/-- Three-way equivalence between equilaterality of a Euclidean triangle, equality of the three
cyclic interior angles to $\pi / 3$, and equality of $\angle(p_i, p_j, p_k)$ to $\pi / 3$ for all
pairwise distinct indices $i, j, k$. -/
theorem equilateral_tfae (T : Affine.Triangle ℝ P) :
    List.TFAE [
      T.Equilateral,
      ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 3 ∧
        ∠ (T.points 1) (T.points 2) (T.points 0) = Real.pi / 3 ∧
        ∠ (T.points 2) (T.points 0) (T.points 1) = Real.pi / 3,
      ∀ ⦃i j k : Fin 3⦄, i ≠ j → j ≠ k → i ≠ k →
        ∠ (T.points i) (T.points j) (T.points k) = Real.pi / 3] := by
  tfae_have 1 ↔ 2 := T.equilateral_iff_angles_eq_pi_div_three
  tfae_have 1 ↔ 3 := T.equilateral_iff_forall_angle_eq_pi_div_three
  tfae_finish

end Affine.Triangle

/-! ### Perpendicular bisectors, circumcenter-centroid coincidence, and median invariants -/

namespace Affine.Triangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- In any Euclidean triangle, the distance from vertex $p_i$ to the centroid equals $2 / 3$ of the
median length from $p_i$ to the midpoint of $[p_j, p_k]$. -/
theorem dist_point_centroid_eq_two_thirds_dist_midpoint (T : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    dist (T.points i) T.centroid =
      2 / 3 * dist (T.points i) (midpoint ℝ (T.points j) (T.points k)) := by
  rw [← T.faceOppositeCentroid_eq_midpoint hij hjk hik, dist_comm,
    dist_eq_norm_vsub V T.centroid (T.points i),
    T.centroid_eq_div_smul_faceOppositeCentroid_vsub_point_vadd i, vadd_vsub, norm_smul,
    Real.norm_of_nonneg (by positivity), dist_comm (T.points i), dist_eq_norm_vsub V]
  norm_num

/-- In any Euclidean triangle, the distance from the centroid to the midpoint of $[p_j, p_k]$
equals $1 / 3$ of the median length from $p_i$ to that midpoint. -/
theorem dist_centroid_midpoint_eq_one_third_dist_midpoint (T : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    dist T.centroid (midpoint ℝ (T.points j) (T.points k)) =
      1 / 3 * dist (T.points i) (midpoint ℝ (T.points j) (T.points k)) := by
  rw [← T.faceOppositeCentroid_eq_midpoint hij hjk hik]
  have hvsub : T.faceOppositeCentroid i -ᵥ T.centroid =
      (1 / 3 : ℝ) • (T.faceOppositeCentroid i -ᵥ T.points i) := by
    have h : T.faceOppositeCentroid i -ᵥ T.points i =
        (3 : ℝ) • (T.faceOppositeCentroid i -ᵥ T.centroid) := by
      simpa only [Nat.cast_ofNat] using
        (show (2 + 1 : ℝ) = 3 by norm_num) ▸ T.faceOppositeCentroid_vsub_point_eq_smul_vsub i
    rw [h, smul_smul]
    norm_num
  rw [dist_comm, dist_eq_norm_vsub V (T.faceOppositeCentroid i) T.centroid, hvsub, norm_smul,
    Real.norm_of_nonneg (by positivity), dist_comm (T.points i), dist_eq_norm_vsub V]

end Affine.Triangle

namespace Affine.Simplex

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- For every Euclidean $n$-simplex, its circumcenter belongs to the perpendicular bisector of any
pair of vertices. -/
theorem circumcenter_mem_perpBisector {n : ℕ} (s : Affine.Simplex ℝ P n) (i j : Fin (n + 1)) :
    s.circumcenter ∈ AffineSubspace.perpBisector (s.points i) (s.points j) := by
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq, s.dist_circumcenter_eq_circumradius',
    s.dist_circumcenter_eq_circumradius']

/-- In an equilateral Euclidean triangle, the median from $p_i$ to the midpoint of $[p_j, p_k]$
has length $\frac{\sqrt{3}}{2}\,d(p_j, p_k)$. -/
theorem Equilateral.dist_point_midpoint {T : Affine.Triangle ℝ P} (hT : T.Equilateral)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    dist (T.points i) (midpoint ℝ (T.points j) (T.points k)) =
      Real.sqrt 3 / 2 * dist (T.points j) (T.points k) := by
  have hapoll :=
    EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      (T.points i) (T.points j) (T.points k)
  rw [hT.dist_eq hij hjk, hT.dist_eq hik hjk] at hapoll
  have hsq : dist (T.points i) (midpoint ℝ (T.points j) (T.points k)) ^ 2 =
      (Real.sqrt 3 / 2 * dist (T.points j) (T.points k)) ^ 2 := by
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    calc
      dist (T.points i) (midpoint ℝ (T.points j) (T.points k)) ^ 2
        = 3 / 4 * dist (T.points j) (T.points k) ^ 2 := by linarith
      _ = (Real.sqrt 3 / 2 * dist (T.points j) (T.points k)) ^ 2 := by
        ring_nf
        rw [hsqrt]
        ring
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

private lemma dist_point_centroid_eq_div_sqrt_three_of_equilateral {T : Affine.Triangle ℝ P}
    (hT : T.Equilateral) (i : Fin 3) :
    dist (T.points i) T.centroid = dist (T.points 0) (T.points 1) / Real.sqrt 3 := by
  have hcalc : ∀ {j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k →
      dist (T.points i) T.centroid = dist (T.points 0) (T.points 1) / Real.sqrt 3 := by
    intro j k hij hjk hik
    rw [T.dist_point_centroid_eq_two_thirds_dist_midpoint hij hjk hik,
      hT.dist_point_midpoint hij hjk hik, hT.dist_eq hjk (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
    field_simp [h3]
    linear_combination dist (T.points 0) (T.points 1) * hsq
  fin_cases i
  · exact hcalc (j := 1) (k := 2) (by decide) (by decide) (by decide)
  · exact hcalc (j := 0) (k := 2) (by decide) (by decide) (by decide)
  · exact hcalc (j := 0) (k := 1) (by decide) (by decide) (by decide)

/-- In an equilateral Euclidean triangle, the centroid coincides with the circumcenter. -/
theorem Equilateral.centroid_eq_circumcenter {T : Affine.Triangle ℝ P} (hT : T.Equilateral) :
    T.centroid = T.circumcenter :=
  T.eq_circumcenter_of_dist_eq T.centroid_mem_affineSpan
    (dist_point_centroid_eq_div_sqrt_three_of_equilateral hT)

/-- In an equilateral Euclidean triangle, the circumcenter lies strictly between each vertex $p_i$
and the opposite-side midpoint $M_{jk}$. -/
theorem Equilateral.sbtw_point_circumcenter_midpoint {T : Affine.Triangle ℝ P}
    (hT : T.Equilateral) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Sbtw ℝ (T.points i) T.circumcenter (midpoint ℝ (T.points j) (T.points k)) := by
  rw [← hT.centroid_eq_circumcenter]
  exact T.sbtw_point_centroid_midpoint hij hjk hik

/-- In an equilateral Euclidean triangle, the circumradius equals $d(p_j, p_k) / \sqrt{3}$ for any
distinct vertices $p_j, p_k$. -/
theorem Equilateral.circumradius_eq_dist_div_sqrt_three {T : Affine.Triangle ℝ P}
    (hT : T.Equilateral) {j k : Fin 3} (hjk : j ≠ k) :
    T.circumradius = dist (T.points j) (T.points k) / Real.sqrt 3 := by
  rw [← T.eq_circumradius_of_dist_eq T.centroid_mem_affineSpan
    (dist_point_centroid_eq_div_sqrt_three_of_equilateral hT),
    hT.dist_eq (by decide : (0 : Fin 3) ≠ 1) hjk]

/-- In an equilateral Euclidean triangle, the distance from any vertex $p_i$ to the circumcenter
equals $d(p_j, p_k) / \sqrt{3}$ for any distinct $j, k$. -/
theorem Equilateral.dist_point_circumcenter {T : Affine.Triangle ℝ P} (hT : T.Equilateral)
    (i : Fin 3) {j k : Fin 3} (hjk : j ≠ k) :
    dist (T.points i) T.circumcenter = dist (T.points j) (T.points k) / Real.sqrt 3 := by
  rw [T.dist_circumcenter_eq_circumradius i, hT.circumradius_eq_dist_div_sqrt_three hjk]

/-- In an equilateral Euclidean triangle, the distance from the circumcenter to the midpoint of
$[p_j, p_k]$ equals $d(p_j, p_k) / (2 \sqrt{3})$. -/
theorem Equilateral.dist_circumcenter_midpoint {T : Affine.Triangle ℝ P} (hT : T.Equilateral)
    {j k : Fin 3} (hjk : j ≠ k) :
    dist T.circumcenter (midpoint ℝ (T.points j) (T.points k)) =
      dist (T.points j) (T.points k) / (2 * Real.sqrt 3) := by
  obtain ⟨i, hij, hik⟩ : ∃ i : Fin 3, i ≠ j ∧ i ≠ k := by
    fin_cases j <;> fin_cases k <;> decide +kernel
  rw [← hT.centroid_eq_circumcenter,
    T.dist_centroid_midpoint_eq_one_third_dist_midpoint hij hjk hik,
    hT.dist_point_midpoint hij hjk hik]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  field_simp [h3]
  linear_combination dist (T.points j) (T.points k) * hsq

/-- In an equilateral Euclidean triangle, the distance from the circumcenter to $M_{jk}$ equals
$1 / 3$ of the median length $d(p_i, M_{jk})$. -/
theorem Equilateral.dist_circumcenter_midpoint_eq_one_third_dist {T : Affine.Triangle ℝ P}
    (hT : T.Equilateral) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    dist T.circumcenter (midpoint ℝ (T.points j) (T.points k)) =
      1 / 3 * dist (T.points i) (midpoint ℝ (T.points j) (T.points k)) := by
  rw [← hT.centroid_eq_circumcenter]
  exact T.dist_centroid_midpoint_eq_one_third_dist_midpoint hij hjk hik

/-- In an equilateral Euclidean triangle, the distance from vertex $p_i$ to the circumcenter equals
$2 / 3$ of the median length $d(p_i, M_{jk})$. -/
theorem Equilateral.dist_point_circumcenter_eq_two_thirds_dist {T : Affine.Triangle ℝ P}
    (hT : T.Equilateral) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    dist (T.points i) T.circumcenter =
      2 / 3 * dist (T.points i) (midpoint ℝ (T.points j) (T.points k)) := by
  rw [← hT.centroid_eq_circumcenter]
  exact T.dist_point_centroid_eq_two_thirds_dist_midpoint hij hjk hik

/-- In an equilateral Euclidean triangle, the circumradius equals twice the distance from the
circumcenter to any side midpoint $M_{jk}$. -/
theorem Equilateral.circumradius_eq_two_mul_dist_circumcenter_midpoint {T : Affine.Triangle ℝ P}
    (hT : T.Equilateral) {j k : Fin 3} (hjk : j ≠ k) :
    T.circumradius = 2 * dist T.circumcenter (midpoint ℝ (T.points j) (T.points k)) := by
  rw [hT.circumradius_eq_dist_div_sqrt_three hjk, hT.dist_circumcenter_midpoint hjk]
  ring

/-- In an equilateral Euclidean triangle, the median $[p_i, M_{jk}]$ meets $[p_j, p_k]$ at a right
angle $\pi / 2$. -/
theorem Equilateral.angle_point_midpoint_point {T : Affine.Triangle ℝ P} (hT : T.Equilateral)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) :
    ∠ (T.points i) (midpoint ℝ (T.points j) (T.points k)) (T.points j) = Real.pi / 2 :=
  EuclideanGeometry.angle_left_midpoint_eq_pi_div_two_of_dist_eq (hT.dist_eq hij hik)

/-- In an equilateral Euclidean triangle, the segment from the circumcenter to $M_{jk}$ meets
$[p_j, p_k]$ at a right angle $\pi / 2$. -/
theorem Equilateral.angle_circumcenter_midpoint_point {T : Affine.Triangle ℝ P}
    (hT : T.Equilateral) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∠ T.circumcenter (midpoint ℝ (T.points j) (T.points k)) (T.points j) = Real.pi / 2 := by
  have hsbtw := (hT.sbtw_point_circumcenter_midpoint hij hjk hik).symm
  rw [hsbtw.angle_eq_left (T.points j)]
  exact hT.angle_point_midpoint_point hij hik

/-- In an equilateral Euclidean triangle, each median bisects the vertex angle into $\pi / 6$. -/
theorem Equilateral.angle_point_point_midpoint {T : Affine.Triangle ℝ P} (hT : T.Equilateral)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∠ (T.points j) (T.points i) (midpoint ℝ (T.points j) (T.points k)) = Real.pi / 6 := by
  set M := midpoint ℝ (T.points j) (T.points k)
  have hpjk : T.points j ≠ T.points k := T.independent.injective.ne hjk
  have hpij : T.points i ≠ T.points j := T.independent.injective.ne hij
  have hmid_sbtw : Sbtw ℝ (T.points j) M (T.points k) := sbtw_midpoint_of_ne ℝ hpjk
  have hang_j : ∠ M (T.points j) (T.points i) = Real.pi / 3 := by
    rw [EuclideanGeometry.angle_comm, hmid_sbtw.angle_eq_right (T.points i)]
    exact hT.angle_eq_pi_div_three hij hik hjk
  have hang_M : ∠ (T.points i) M (T.points j) = Real.pi / 2 :=
    hT.angle_point_midpoint_point hij hik
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi M hpij
  linarith

/-- In an equilateral Euclidean triangle, the ray from vertex $p_i$ to the circumcenter makes angle
$\pi / 6$ with each adjacent side $[p_i, p_j]$. -/
theorem Equilateral.angle_point_point_circumcenter {T : Affine.Triangle ℝ P} (hT : T.Equilateral)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∠ (T.points j) (T.points i) T.circumcenter = Real.pi / 6 := by
  have hsbtw := hT.sbtw_point_circumcenter_midpoint hij hjk hik
  rw [hsbtw.angle_eq_right (T.points j)]
  exact hT.angle_point_point_midpoint hij hjk hik

end Affine.Simplex

namespace Affine.Triangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- A Euclidean triangle has its centroid equal to its circumcenter if and only if it is
equilateral. -/
theorem centroid_eq_circumcenter_iff_equilateral (T : Affine.Triangle ℝ P) :
    T.centroid = T.circumcenter ↔ T.Equilateral := by
  refine ⟨fun hGO ↦ ?_, Affine.Simplex.Equilateral.centroid_eq_circumcenter⟩
  have hmed : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k →
      dist (T.points i) (midpoint ℝ (T.points j) (T.points k)) = 3 / 2 * T.circumradius := by
    intro i j k hij hjk hik
    have h := T.dist_point_centroid_eq_two_thirds_dist_midpoint hij hjk hik
    rw [hGO, T.dist_circumcenter_eq_circumradius i] at h
    linarith
  have hap0 := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    (T.points 0) (T.points 1) (T.points 2)
  have hap1 := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    (T.points 1) (T.points 0) (T.points 2)
  have hap2 := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    (T.points 2) (T.points 0) (T.points 1)
  rw [hmed (by decide) (by decide) (by decide)] at hap0 hap1 hap2
  rw [dist_comm (T.points 1) (T.points 0)] at hap1
  rw [dist_comm (T.points 2) (T.points 0), dist_comm (T.points 2) (T.points 1)] at hap2
  have hsq02 : dist (T.points 0) (T.points 1) ^ 2 = dist (T.points 0) (T.points 2) ^ 2 := by
    linarith
  have hsq12 : dist (T.points 0) (T.points 1) ^ 2 = dist (T.points 1) (T.points 2) ^ 2 := by
    linarith
  rw [equilateral_iff_dist_01_eq_02_and_dist_01_eq_12]
  exact ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq02,
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq12⟩

end Affine.Triangle

/-! ### Planar model equilateral triangles, scale homothety, and non-congruence -/

namespace EuclideanGeometry

/-- Ordered vertex triple $((a / 2, \frac{\sqrt{3}}{2} a), (0, 0), (a, 0))$ in $\mathbb{R}^2$ of a
planar model equilateral triangle of scale $a \in \mathbb{R}$. -/
noncomputable def modelEquilateralVertices (a : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[a / 2, Real.sqrt 3 / 2 * a], !₂[0, 0], !₂[a, 0]]

/-- Definitional unfolding of `EuclideanGeometry.modelEquilateralVertices`. -/
theorem modelEquilateralVertices_def (a : ℝ) :
    modelEquilateralVertices a = ![!₂[a / 2, Real.sqrt 3 / 2 * a], !₂[0, 0], !₂[a, 0]] :=
  rfl

/-- Evaluation of `modelEquilateralVertices a` at vertex index `0`. -/
@[simp, grind =]
theorem modelEquilateralVertices_zero (a : ℝ) :
    modelEquilateralVertices a 0 = !₂[a / 2, Real.sqrt 3 / 2 * a] :=
  rfl

/-- Evaluation of `modelEquilateralVertices a` at vertex index `1`. -/
@[simp, grind =]
theorem modelEquilateralVertices_one (a : ℝ) :
    modelEquilateralVertices a 1 = !₂[0, 0] :=
  rfl

/-- Evaluation of `modelEquilateralVertices a` at vertex index `2`. -/
@[simp, grind =]
theorem modelEquilateralVertices_two (a : ℝ) :
    modelEquilateralVertices a 2 = !₂[a, 0] :=
  rfl

/-- For every $a > 0$, `modelEquilateralVertices a` is affinely independent over $\mathbb{R}$ in
$\mathbb{R}^2$. -/
theorem affineIndependent_modelEquilateralVertices {a : ℝ} (ha : 0 < a) :
    AffineIndependent ℝ (modelEquilateralVertices a) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 1, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 1}) =
      {⟨0, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x
    · simp
    · exact (hx rfl).elim
    · simp
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 3 // x ≠ 1}),
    g x • (modelEquilateralVertices a x -ᵥ modelEquilateralVertices a 1) = 0 at hg
  rw [huniv, Finset.sum_pair (by decide)] at hg
  have hc0 : g ⟨0, by decide⟩ * (a / 2) + g ⟨2, by decide⟩ * a = 0 := by
    simpa [modelEquilateralVertices, vsub_eq_sub] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
  have hc1 : g ⟨0, by decide⟩ * (Real.sqrt 3 / 2 * a) = 0 := by
    simpa [modelEquilateralVertices, vsub_eq_sub] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
  have hs3 : 0 < Real.sqrt 3 / 2 * a := by positivity
  have hg0 : g ⟨0, by decide⟩ = 0 := by nlinarith
  have hg2 : g ⟨2, by decide⟩ = 0 := by nlinarith
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact hg0
  · exact (hx rfl).elim
  · exact hg2

/-- Bundled planar model equilateral triangle $\Delta_{\mathrm{eq}}(a)$ in $\mathbb{R}^2$ for
$a > 0$. -/
noncomputable def modelEquilateralTriangle (a : ℝ) (ha : 0 < a) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨modelEquilateralVertices a, affineIndependent_modelEquilateralVertices ha⟩

/-- Definitional unfolding of `EuclideanGeometry.modelEquilateralTriangle`. -/
theorem modelEquilateralTriangle_def (a : ℝ) (ha : 0 < a) :
    modelEquilateralTriangle a ha =
      ⟨modelEquilateralVertices a, affineIndependent_modelEquilateralVertices ha⟩ :=
  rfl

/-- The vertex family of `modelEquilateralTriangle a ha` is `modelEquilateralVertices a`. -/
@[simp, grind =]
theorem modelEquilateralTriangle_points (a : ℝ) (ha : 0 < a) :
    (modelEquilateralTriangle a ha).points = modelEquilateralVertices a :=
  rfl

/-- Every pair of distinct vertices of `modelEquilateralTriangle a ha` ($a > 0$) has Euclidean
distance $a$. -/
theorem dist_modelEquilateralTriangle_points {a : ℝ} (ha : 0 < a) {i j : Fin 3} (hij : i ≠ j) :
    dist ((modelEquilateralTriangle a ha).points i)
      ((modelEquilateralTriangle a ha).points j) = a := by
  have hsq : dist ((modelEquilateralTriangle a ha).points i)
      ((modelEquilateralTriangle a ha).points j) ^ 2 = a ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    all_goals try exact (hij rfl).elim
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        modelEquilateralTriangle_points, modelEquilateralVertices_zero,
        modelEquilateralVertices_one, modelEquilateralVertices_two, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [h3]
  exact (sq_eq_sq₀ dist_nonneg ha.le).mp hsq

/-- For every $a > 0$, `modelEquilateralTriangle a ha` is equilateral. -/
theorem equilateral_modelEquilateralTriangle {a : ℝ} (ha : 0 < a) :
    (modelEquilateralTriangle a ha).Equilateral :=
  ⟨a, fun _ _ hij ↦ dist_modelEquilateralTriangle_points ha hij⟩

/-- Origin-centered scalar multiplication by $a_2 / a_1$ maps each vertex of
$\Delta_{\mathrm{eq}}(a_1)$ to the corresponding vertex of $\Delta_{\mathrm{eq}}(a_2)$. -/
theorem smul_modelEquilateralTriangle_points {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (i : Fin 3) :
    (a₂ / a₁) • (modelEquilateralTriangle a₁ ha₁).points i =
      (modelEquilateralTriangle a₂ ha₂).points i := by
  have hne : a₁ ≠ 0 := ha₁.ne'
  ext c
  fin_cases i <;> fin_cases c <;> simp <;> field_simp [hne]

/-- For distinct positive scales $a_1 \ne a_2$, no metric isometry of $\mathbb{R}^2$ carries the
vertices of $\Delta_{\mathrm{eq}}(a_1)$ to those of $\Delta_{\mathrm{eq}}(a_2)$. -/
theorem not_exists_isometry_modelEquilateralTriangle {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hne : a₁ ≠ a₂) :
    ¬ ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Isometry f ∧
      ∀ i : Fin 3, f ((modelEquilateralTriangle a₁ ha₁).points i) =
        (modelEquilateralTriangle a₂ ha₂).points i := by
  rintro ⟨f, hf, hmap⟩
  have hd : a₁ = a₂ := by
    calc
      a₁ = dist ((modelEquilateralTriangle a₁ ha₁).points 0)
            ((modelEquilateralTriangle a₁ ha₁).points 1) :=
        (dist_modelEquilateralTriangle_points ha₁ (by decide)).symm
      _ = dist (f ((modelEquilateralTriangle a₁ ha₁).points 0))
            (f ((modelEquilateralTriangle a₁ ha₁).points 1)) :=
        (hf.dist_eq _ _).symm
      _ = dist ((modelEquilateralTriangle a₂ ha₂).points 0)
            ((modelEquilateralTriangle a₂ ha₂).points 1) := by
        rw [hmap 0, hmap 1]
      _ = a₂ := dist_modelEquilateralTriangle_points ha₂ (by decide)
  exact hne hd

/-- Every interior angle of `modelEquilateralTriangle a ha` ($a > 0$) equals $\pi / 3$. -/
theorem angle_modelEquilateralTriangle_eq_pi_div_three {a : ℝ} (ha : 0 < a) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∠ ((modelEquilateralTriangle a ha).points i) ((modelEquilateralTriangle a ha).points j)
      ((modelEquilateralTriangle a ha).points k) = Real.pi / 3 :=
  (equilateral_modelEquilateralTriangle ha).angle_eq_pi_div_three hij hik hjk

/-- Scale-similarity versus congruence contrast: for $a_1, a_2 > 0$ with $a_1 \ne a_2$, both
$\Delta_{\mathrm{eq}}(a_1)$ and $\Delta_{\mathrm{eq}}(a_2)$ have all interior angles equal to
$\pi / 3$ and are related by the homothety $x \mapsto (a_2 / a_1) x$, yet no metric isometry maps
the vertices of $\Delta_{\mathrm{eq}}(a_1)$ to those of $\Delta_{\mathrm{eq}}(a_2)$. -/
theorem not_isometric_and_angles_eq_pi_div_three_modelEquilateralTriangle {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hne : a₁ ≠ a₂) :
    (∀ i : Fin 3, (a₂ / a₁) • (modelEquilateralTriangle a₁ ha₁).points i =
      (modelEquilateralTriangle a₂ ha₂).points i) ∧
    (¬ ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Isometry f ∧
      ∀ i : Fin 3, f ((modelEquilateralTriangle a₁ ha₁).points i) =
        (modelEquilateralTriangle a₂ ha₂).points i) ∧
    (∀ ⦃i j k : Fin 3⦄, i ≠ j → j ≠ k → i ≠ k →
      ∠ ((modelEquilateralTriangle a₁ ha₁).points i)
        ((modelEquilateralTriangle a₁ ha₁).points j)
        ((modelEquilateralTriangle a₁ ha₁).points k) = Real.pi / 3 ∧
      ∠ ((modelEquilateralTriangle a₂ ha₂).points i)
        ((modelEquilateralTriangle a₂ ha₂).points j)
        ((modelEquilateralTriangle a₂ ha₂).points k) = Real.pi / 3) :=
  ⟨smul_modelEquilateralTriangle_points ha₁ ha₂,
   not_exists_isometry_modelEquilateralTriangle ha₁ ha₂ hne,
   fun _ _ _ hij hjk hik ↦
     ⟨angle_modelEquilateralTriangle_eq_pi_div_three ha₁ hij hjk hik,
      angle_modelEquilateralTriangle_eq_pi_div_three ha₂ hij hjk hik⟩⟩

/-- Ordered vertex triple $((0, 0), (1, 0), (0, 1))$ in $\mathbb{R}^2$ of the standard planar
right-isosceles triangle. -/
noncomputable def rightIsoscelesVertices : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[0, 1]]

/-- Definitional unfolding of `EuclideanGeometry.rightIsoscelesVertices`. -/
theorem rightIsoscelesVertices_def :
    rightIsoscelesVertices = ![!₂[0, 0], !₂[1, 0], !₂[0, 1]] :=
  rfl

/-- Evaluation of `rightIsoscelesVertices` at vertex index `0`. -/
@[simp, grind =]
theorem rightIsoscelesVertices_zero :
    rightIsoscelesVertices 0 = !₂[0, 0] :=
  rfl

/-- Evaluation of `rightIsoscelesVertices` at vertex index `1`. -/
@[simp, grind =]
theorem rightIsoscelesVertices_one :
    rightIsoscelesVertices 1 = !₂[1, 0] :=
  rfl

/-- Evaluation of `rightIsoscelesVertices` at vertex index `2`. -/
@[simp, grind =]
theorem rightIsoscelesVertices_two :
    rightIsoscelesVertices 2 = !₂[0, 1] :=
  rfl

/-- The standard right-isosceles vertex triple $((0, 0), (1, 0), (0, 1))$ in $\mathbb{R}^2$ is
affinely independent over $\mathbb{R}$. -/
theorem affineIndependent_rightIsoscelesVertices :
    AffineIndependent ℝ rightIsoscelesVertices := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x
    · exact (hx rfl).elim
    · simp
    · simp
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 3 // x ≠ 0}),
    g x • (rightIsoscelesVertices x -ᵥ rightIsoscelesVertices 0) = 0 at hg
  rw [huniv, Finset.sum_pair (by decide)] at hg
  have hc0 : g ⟨1, by decide⟩ = 0 := by
    simpa [rightIsoscelesVertices, vsub_eq_sub] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
  have hc1 : g ⟨2, by decide⟩ = 0 := by
    simpa [rightIsoscelesVertices, vsub_eq_sub] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · exact hc0
  · exact hc1

/-- Bundled standard planar right-isosceles triangle $\Delta_{\mathrm{rt}}$ on
$((0, 0), (1, 0), (0, 1))$ in $\mathbb{R}^2$. -/
noncomputable def rightIsoscelesTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨rightIsoscelesVertices, affineIndependent_rightIsoscelesVertices⟩

/-- Definitional unfolding of `EuclideanGeometry.rightIsoscelesTriangle`. -/
theorem rightIsoscelesTriangle_def :
    rightIsoscelesTriangle = ⟨rightIsoscelesVertices, affineIndependent_rightIsoscelesVertices⟩ :=
  rfl

/-- The vertex family of `rightIsoscelesTriangle` is `rightIsoscelesVertices`. -/
@[simp, grind =]
theorem rightIsoscelesTriangle_points :
    rightIsoscelesTriangle.points = rightIsoscelesVertices :=
  rfl

/-- The standard planar right-isosceles triangle $\Delta_{\mathrm{rt}}$ is not equilateral. -/
theorem not_equilateral_rightIsoscelesTriangle : ¬ rightIsoscelesTriangle.Equilateral := by
  rw [Affine.Triangle.equilateral_iff_dist_01_eq_02_and_dist_01_eq_12]
  rintro ⟨_, h01_12⟩
  have hsq : dist (rightIsoscelesTriangle.points 0) (rightIsoscelesTriangle.points 1) ^ 2 =
      dist (rightIsoscelesTriangle.points 1) (rightIsoscelesTriangle.points 2) ^ 2 :=
    congrArg (· ^ 2) h01_12
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    at hsq
  norm_num [Real.dist_eq] at hsq

/-- Nontrivial positive and negative witnesses for `Affine.Simplex.Equilateral` on
`Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`. -/
theorem exists_equilateral_and_not_equilateral_triangle_euclideanFinTwo :
    (∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)), T.Equilateral) ∧
      (∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)), ¬ T.Equilateral) :=
  ⟨⟨modelEquilateralTriangle 1 zero_lt_one, equilateral_modelEquilateralTriangle zero_lt_one⟩,
   ⟨rightIsoscelesTriangle, not_equilateral_rightIsoscelesTriangle⟩⟩

end EuclideanGeometry
