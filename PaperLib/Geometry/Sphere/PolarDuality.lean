/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Sphere.PolarSimplex

/-!
# Polar Biorthogonal Geometry, Satô's Duality, and Polar Construction

This module builds on `PaperLib.Geometry.Sphere.PolarSimplex` (in namespace
`InnerProductGeometry`) to establish the biorthogonal metric geometry, Satô's circumsphere–insphere
duality, canonical involutive polar simplex construction, and concrete positive and negative
benchmark witnesses in `EuclideanSpace ℝ (Fin n)`, all proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Biorthogonal expansions and facet distances**
   (`SphericalSimplex.MutuallyPolar.eq_sum_div_inner_smul_left`,
   `SphericalSimplex.MutuallyPolar.facetSubspace_right_eq_orthogonal`,
   `SphericalSimplex.MutuallyPolar.infDist_facetSubspace_right`,
   `SphericalSimplex.MutuallyPolar.sInf_angle_facetSubspace_right`):
   biorthogonal coordinate expansions, identification of facet subspaces with `(ℝ ∙ u_i)ᗮ`,
   ambient Euclidean facet distance `|⟪x, u_i⟫_ℝ|`, and intrinsic spherical geodesic facet distance
   `arcsin ⟪t, u_i⟫_ℝ`.
2. **Satô's circumsphere–insphere duality**
   (`SphericalSimplex.MutuallyPolar.isInsphere_iff_isCircumsphere`,
   `SphericalSimplex.MutuallyPolar.circumradius_add_inradius_eq_pi_div_two_and_center_eq`):
   exact equivalence `V.IsInsphere t B ↔ U.IsCircumsphere t (π / 2 - B)`, yielding `β + B = π / 2`
   and `O_u = I_v`.
3. **Canonical involutive polar construction and insphere existence/uniqueness**
   (`SphericalSimplex.IsNondegenerate.dualVec`, `SphericalSimplex.IsNondegenerate.polarSimplex`,
   `SphericalSimplex.MutuallyPolar.eq_polarSimplex`,
   `SphericalSimplex.IsNondegenerate.polarSimplex_polarSimplex`,
   `SphericalSimplex.IsNondegenerate.polar`, `SphericalSimplex.MutuallyPolar.eq_polar`,
   `SphericalSimplex.IsNondegenerate.polar_polar`,
   `SphericalSimplex.IsNondegenerate.existsUnique_isInsphere`,
   `SphericalSimplex.IsNondegenerate.incenter`, `SphericalSimplex.IsNondegenerate.inradius`):
   Riesz-dual construction of dual basis vectors `dualVec` and the unique polar spherical simplex
   `polarSimplex` for all `n : ℕ`, involutivity, specialization `polar` for `2 ≤ n`, and existence
   and uniqueness of the inscribed sphere.
4. **Orthonormal and equatorial benchmark witnesses**
   (`stdOrthonormalSphericalSimplex`, `equatorialSphericalSimplexFinThree`):
   closed-form self-polarity, circumsphere, and insphere of the standard orthonormal simplex in
   `EuclideanSpace ℝ (Fin n)`, contrasted with three distinct equatorial unit vectors in
   `EuclideanSpace ℝ (Fin 3)` that fail nondegeneracy and admit neither a polar simplex nor an
   insphere nor a circumsphere.

## Main definitions (in namespace `InnerProductGeometry`)

* `SphericalSimplex.IsNondegenerate.dualVec`: Riesz-dual basis vectors of a nondegenerate
  `n`-vertex spherical simplex in `EuclideanSpace ℝ (Fin n)` (all `n : ℕ`).
* `SphericalSimplex.IsNondegenerate.polarSimplex`: canonical polar spherical simplex of a
  nondegenerate `n`-vertex spherical simplex in `EuclideanSpace ℝ (Fin n)` (all `n : ℕ`).
* `SphericalSimplex.IsNondegenerate.polar`: canonical polar spherical simplex of a nondegenerate
  `n`-vertex spherical simplex in `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`), equal to `polarSimplex`.
* `SphericalSimplex.IsNondegenerate.incenter`, `SphericalSimplex.IsNondegenerate.inradius`: unique
  incenter and intrinsic inradius of a nondegenerate `n`-vertex spherical simplex (`2 ≤ n`).
* `stdOrthonormalSphericalSimplex`: self-polar standard orthonormal `n`-vertex spherical simplex in
  `EuclideanSpace ℝ (Fin n)`.
* `equatorialSphericalSimplexFinThree`: degenerate `3`-vertex equatorial spherical simplex in
  `EuclideanSpace ℝ (Fin 3)`.

## Main results (in namespace `InnerProductGeometry`)

* `SphericalSimplex.MutuallyPolar.eq_sum_div_inner_smul_left`,
  `SphericalSimplex.MutuallyPolar.eq_sum_div_inner_smul_right`,
  `SphericalSimplex.MutuallyPolar.facetSubspace_right_eq_orthogonal`,
  `SphericalSimplex.MutuallyPolar.facetSubspace_left_eq_orthogonal`,
  `SphericalSimplex.MutuallyPolar.infDist_facetSubspace_right`,
  `SphericalSimplex.MutuallyPolar.infDist_facetSubspace_left`,
  `SphericalSimplex.MutuallyPolar.isLeast_angle_facetSubspace_right`,
  `SphericalSimplex.MutuallyPolar.sInf_angle_facetSubspace_right`:
  biorthogonal expansions, facet orthogonal complements, and ambient and intrinsic spherical
  facet distances.
* `SphericalSimplex.MutuallyPolar.isInsphere_iff_isCircumsphere`,
  `SphericalSimplex.MutuallyPolar.isCircumsphere_iff_isInsphere`,
  `SphericalSimplex.MutuallyPolar.circumradius_add_inradius_eq_pi_div_two_and_center_eq`:
  Satô's circumsphere–insphere duality and complementarity identity.
* `SphericalSimplex.IsNondegenerate.dualVec_def`,
  `SphericalSimplex.IsNondegenerate.inner_vertices_dualVec`,
  `SphericalSimplex.IsNondegenerate.norm_dualVec_pos`,
  `SphericalSimplex.IsNondegenerate.dualVec_unique`,
  `SphericalSimplex.IsNondegenerate.eq_sum_inner_dualVec_smul`,
  `SphericalSimplex.IsNondegenerate.polarSimplex_vertices_apply`,
  `SphericalSimplex.IsNondegenerate.mutuallyPolar_polarSimplex`,
  `SphericalSimplex.IsNondegenerate.isNondegenerate_polarSimplex`,
  `SphericalSimplex.MutuallyPolar.eq_polarSimplex`,
  `SphericalSimplex.IsNondegenerate.polarSimplex_polarSimplex`,
  `SphericalSimplex.IsNondegenerate.polarSimplex_antipodal`,
  `SphericalSimplex.IsNondegenerate.polar_def`,
  `SphericalSimplex.IsNondegenerate.mutuallyPolar_polar`,
  `SphericalSimplex.IsNondegenerate.isNondegenerate_polar`,
  `SphericalSimplex.MutuallyPolar.eq_polar`, `SphericalSimplex.IsNondegenerate.polar_polar`,
  `SphericalSimplex.IsNondegenerate.isInsphere_unique`,
  `SphericalSimplex.IsNondegenerate.existsUnique_isInsphere`,
  `SphericalSimplex.IsNondegenerate.incenter_def`, `SphericalSimplex.IsNondegenerate.inradius_def`,
  `SphericalSimplex.IsNondegenerate.isInsphere_incenter`,
  `SphericalSimplex.IsInsphere.eq_incenter`, `SphericalSimplex.IsInsphere.eq_inradius`:
  dual basis expansions, all-dimension polarity, uniqueness and involutivity of polarity, and
  existence and uniqueness of the insphere.
* `stdOrthonormalSphericalSimplex_def`, `stdOrthonormalSphericalSimplex_vertices_apply`,
  `mutuallyPolar_stdOrthonormalSphericalSimplex`, `isNondegenerate_stdOrthonormalSphericalSimplex`,
  `isCircumsphere_stdOrthonormalSphericalSimplex`, `isInsphere_stdOrthonormalSphericalSimplex`,
  `equatorialSphericalSimplexFinThree_def`,
  `not_isNondegenerate_equatorialSphericalSimplexFinThree`,
  `not_mutuallyPolar_equatorialSphericalSimplexFinThree`,
  `not_isInsphere_equatorialSphericalSimplexFinThree`,
  `not_isCircumsphere_equatorialSphericalSimplexFinThree`:
  orthonormal self-polar and equatorial degeneracy benchmark witnesses.

## References

* K. Satô, *Spherical simplices and their polars*, Quart. J. Math. **58** (2007), 107–126,
  `doi:10.1093/qmath/hal008`.
* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics **149**,
  Springer, New York, 2006, `doi:10.1007/978-0-387-47322-2`.
* M. Berger, *Geometry II*, Springer-Verlag, Berlin, 1987, `doi:10.1007/978-3-540-93816-3`.
* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Encyclopedia of Mathematics
  and its Applications **151**, Cambridge University Press, Cambridge, 2014,
  `doi:10.1017/cbo9781139003858`, `ISBN 978-1-107-60101-7`.
* Sergei Drozdov, *Egan conjecture holds*, arXiv:2310.10816 (2023) (source licensed under CC BY
  4.0).

## Tags

spherical simplex, polar duality, biorthogonal system, insphere, circumsphere, Satô duality
-/

public section

open scoped InnerProductSpace

namespace InnerProductGeometry

namespace SphericalSimplex

/-! ### 1. Biorthogonal Expansions and Facet Distances -/

section PolarDuality

variable {n : ℕ}

/-- **Biorthogonal expansion (left)**: for mutually polar spherical simplices `U, V` in
`EuclideanSpace ℝ (Fin n)`, every vector `x` expands along `U.vertices` with coefficients
`⟪x, V.vertices i⟫_ℝ / ⟪U.vertices i, V.vertices i⟫_ℝ`. -/
theorem MutuallyPolar.eq_sum_div_inner_smul_left
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V) (x : EuclideanSpace ℝ (Fin n)) :
    x = ∑ i, (⟪x, V.vertices i⟫_ℝ / ⟪U.vertices i, V.vertices i⟫_ℝ) • U.vertices i := by
  let b := hpol.isNondegenerate_left.basis
  conv_lhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hpol.isNondegenerate_left.basis_apply]
  congr 1
  have hinner : ⟪x, V.vertices i⟫_ℝ = b.repr x i * ⟪U.vertices i, V.vertices i⟫_ℝ := by
    conv_lhs => rw [← b.sum_repr x]
    rw [sum_inner, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [real_inner_smul_left, hpol.isNondegenerate_left.basis_apply]
    · intro j _ hji
      rw [real_inner_smul_left, hpol.isNondegenerate_left.basis_apply,
        hpol.inner_eq_zero hji, mul_zero]
  rw [hinner, mul_div_cancel_right₀ _ (hpol.inner_ne_zero i)]

/-- **Biorthogonal expansion (right)**: for mutually polar spherical simplices `U, V` in
`EuclideanSpace ℝ (Fin n)`, every vector `x` expands along `V.vertices` with coefficients
`⟪x, U.vertices i⟫_ℝ / ⟪U.vertices i, V.vertices i⟫_ℝ`. -/
theorem MutuallyPolar.eq_sum_div_inner_smul_right
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V) (x : EuclideanSpace ℝ (Fin n)) :
    x = ∑ i, (⟪x, U.vertices i⟫_ℝ / ⟪U.vertices i, V.vertices i⟫_ℝ) • V.vertices i := by
  simpa only [real_inner_comm (U.vertices _) (V.vertices _)] using
    hpol.symm.eq_sum_div_inner_smul_left x

/-- For mutually polar spherical simplices `U, V` in `EuclideanSpace ℝ (Fin n)`, the $i$-th facet
subspace of `V` is the orthogonal complement of `ℝ ∙ U.vertices i`. -/
theorem MutuallyPolar.facetSubspace_right_eq_orthogonal
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V) (i : Fin n) :
    V.facetSubspace i = (Submodule.span ℝ {U.vertices i})ᗮ := by
  apply le_antisymm
  · rw [facetSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hpol.inner_eq_zero (Ne.symm hj)
  · intro x hx
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx
    rw [hpol.eq_sum_div_inner_smul_right x]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rcases eq_or_ne j i with rfl | hji
    · rw [hx, zero_div, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (V.vertices_mem_facetSubspace_of_ne hji)

/-- For mutually polar spherical simplices `U, V` in `EuclideanSpace ℝ (Fin n)`, the $i$-th facet
subspace of `U` is the orthogonal complement of `ℝ ∙ V.vertices i`. -/
theorem MutuallyPolar.facetSubspace_left_eq_orthogonal
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V) (i : Fin n) :
    U.facetSubspace i = (Submodule.span ℝ {V.vertices i})ᗮ :=
  hpol.symm.facetSubspace_right_eq_orthogonal i

private lemma MutuallyPolar.sub_inner_smul_mem_facetSubspace_right
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    x - ⟪x, U.vertices i⟫_ℝ • U.vertices i ∈ V.facetSubspace i := by
  rw [hpol.facetSubspace_right_eq_orthogonal i,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp only [inner_sub_right, real_inner_smul_right, U.inner_vertices_self i, mul_one,
    real_inner_comm (U.vertices i) x, sub_self]

private lemma MutuallyPolar.inner_left_eq_zero_of_mem_facetSubspace_right
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V) {y : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hy : y ∈ V.facetSubspace i) : ⟪U.vertices i, y⟫_ℝ = 0 := by
  rw [hpol.facetSubspace_right_eq_orthogonal i] at hy
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy

/-- For mutually polar spherical simplices `U, V` in `EuclideanSpace ℝ (Fin n)`, the ambient
Euclidean distance from `x` to `V.facetSubspace i` equals `|⟪x, U.vertices i⟫_ℝ|`. -/
theorem MutuallyPolar.infDist_facetSubspace_right
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Metric.infDist x (V.facetSubspace i : Set (EuclideanSpace ℝ (Fin n))) =
      |⟪x, U.vertices i⟫_ℝ| := by
  let y := x - ⟪x, U.vertices i⟫_ℝ • U.vertices i
  have hy_mem : y ∈ V.facetSubspace i := hpol.sub_inner_smul_mem_facetSubspace_right x i
  apply le_antisymm
  · calc Metric.infDist x (V.facetSubspace i : Set (EuclideanSpace ℝ (Fin n)))
        ≤ dist x y := Metric.infDist_le_dist_of_mem hy_mem
      _ = ‖x - y‖ := dist_eq_norm x y
      _ = |⟪x, U.vertices i⟫_ℝ| := by
          simp only [y, sub_sub_cancel, norm_smul, Real.norm_eq_abs, U.norm_vertices_apply, mul_one]
  · refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun z hz ↦ ?_
    have hzu : ⟪z, U.vertices i⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hpol.inner_left_eq_zero_of_mem_facetSubspace_right (SetLike.mem_coe.mp hz)
    calc |⟪x, U.vertices i⟫_ℝ| = |⟪x - z, U.vertices i⟫_ℝ| := by rw [inner_sub_left, hzu, sub_zero]
      _ ≤ ‖x - z‖ * ‖U.vertices i‖ := abs_real_inner_le_norm (x - z) (U.vertices i)
      _ = dist x z := by rw [U.norm_vertices_apply, mul_one, dist_eq_norm]

/-- For mutually polar spherical simplices `U, V` in `EuclideanSpace ℝ (Fin n)`, the ambient
Euclidean distance from `x` to `U.facetSubspace i` equals `|⟪x, V.vertices i⟫_ℝ|`. -/
theorem MutuallyPolar.infDist_facetSubspace_left
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Metric.infDist x (U.facetSubspace i : Set (EuclideanSpace ℝ (Fin n))) =
      |⟪x, V.vertices i⟫_ℝ| :=
  hpol.symm.infDist_facetSubspace_right x i

private lemma angle_eq_arccos_of_norm_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    InnerProductGeometry.angle x y = Real.arccos ⟪x, y⟫_ℝ := by
  rw [InnerProductGeometry.angle, hx, hy, mul_one, div_one]

/-- When `‖t‖ = 1` and `0 ≤ ⟪t, U.vertices i⟫_ℝ < 1`, the minimum central angle between `t` and a
unit vector in `V.facetSubspace i` is attained and equals `arcsin ⟪t, U.vertices i⟫_ℝ`. -/
theorem MutuallyPolar.isLeast_angle_facetSubspace_right
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V) {t : EuclideanSpace ℝ (Fin n)} (ht : ‖t‖ = 1) (i : Fin n)
    (h0 : 0 ≤ ⟪t, U.vertices i⟫_ℝ) (h1 : ⟪t, U.vertices i⟫_ℝ < 1) :
    IsLeast ((fun y ↦ InnerProductGeometry.angle t y) ''
      {y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1 ∧ y ∈ V.facetSubspace i})
      (Real.arcsin ⟪t, U.vertices i⟫_ℝ) := by
  -- Step 1: project `t` orthogonally onto `V.facetSubspace i`; norm equals `cos (arcsin s)`.
  let s := ⟪t, U.vertices i⟫_ℝ
  let w := t - s • U.vertices i
  have hw_mem : w ∈ V.facetSubspace i := hpol.sub_inner_smul_mem_facetSubspace_right t i
  have hw_sq : ‖w‖ ^ 2 = 1 - s ^ 2 := by
    rw [norm_sub_sq_real, ht, norm_smul, Real.norm_of_nonneg h0, U.norm_vertices_apply, mul_one,
      real_inner_smul_right]
    ring
  have hw_norm : ‖w‖ = Real.sqrt (1 - s ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg w), hw_sq]
  have hw_pos : 0 < ‖w‖ := hw_norm ▸ Real.sqrt_pos.mpr (by nlinarith)
  have hcos_arcsin : Real.cos (Real.arcsin s) = ‖w‖ := by rw [Real.cos_arcsin, hw_norm]
  have harcsin_nonneg : 0 ≤ Real.arcsin s := Real.arcsin_nonneg.mpr h0
  have harcsin_le_pi : Real.arcsin s ≤ Real.pi :=
    (Real.arcsin_le_pi_div_two s).trans (by linarith [Real.pi_pos])
  -- Step 2: show `‖w‖⁻¹ • w` is a unit vector in `V.facetSubspace i` attaining angle `arcsin s`.
  have hnorm_y0 : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  refine ⟨⟨‖w‖⁻¹ • w, ⟨hnorm_y0, Submodule.smul_mem _ _ hw_mem⟩, ?_⟩, ?_⟩
  · dsimp only
    have huw : ⟪U.vertices i, w⟫_ℝ = 0 :=
      hpol.inner_left_eq_zero_of_mem_facetSubspace_right hw_mem
    have htw : ⟪t, w⟫_ℝ = ‖w‖ ^ 2 := by
      calc ⟪t, w⟫_ℝ = ⟪s • U.vertices i + w, w⟫_ℝ := by simp [w]
        _ = s * ⟪U.vertices i, w⟫_ℝ + ⟪w, w⟫_ℝ := by rw [inner_add_left, real_inner_smul_left]
        _ = ‖w‖ ^ 2 := by rw [huw, mul_zero, zero_add, real_inner_self_eq_norm_sq]
    rw [angle_eq_arccos_of_norm_one ht hnorm_y0, real_inner_smul_right, htw,
      sq, inv_mul_cancel_left₀ hw_pos.ne', ← hcos_arcsin,
      Real.arccos_cos harcsin_nonneg harcsin_le_pi]
  -- Step 3: lower-bound `angle t y` for any unit `y ∈ V.facetSubspace i` by Cauchy–Schwarz.
  · rintro _ ⟨y, ⟨hy_norm, hy_mem⟩, rfl⟩
    dsimp only
    have hyu : ⟪U.vertices i, y⟫_ℝ = 0 :=
      hpol.inner_left_eq_zero_of_mem_facetSubspace_right hy_mem
    have hty_le : ⟪t, y⟫_ℝ ≤ Real.cos (Real.arcsin s) := by
      calc ⟪t, y⟫_ℝ = ⟪s • U.vertices i + w, y⟫_ℝ := by simp [w]
        _ = s * ⟪U.vertices i, y⟫_ℝ + ⟪w, y⟫_ℝ := by rw [inner_add_left, real_inner_smul_left]
        _ = ⟪w, y⟫_ℝ := by rw [hyu, mul_zero, zero_add]
        _ ≤ ‖w‖ * ‖y‖ := real_inner_le_norm w y
        _ = Real.cos (Real.arcsin s) := by rw [hy_norm, mul_one, hcos_arcsin]
    have hty_ge : -1 ≤ ⟪t, y⟫_ℝ := by
      have habs := abs_real_inner_le_norm t y
      rw [ht, hy_norm, mul_one] at habs
      exact (abs_le.mp habs).1
    rw [angle_eq_arccos_of_norm_one ht hy_norm, ← Real.arccos_cos harcsin_nonneg harcsin_le_pi]
    exact Real.strictAntiOn_arccos.antitoneOn
      ⟨hty_ge, hty_le.trans (Real.cos_le_one _)⟩
      ⟨hty_ge.trans hty_le, Real.cos_le_one _⟩ hty_le

/-- **Intrinsic spherical geodesic facet distance**: for `2 ≤ n`, `‖t‖ = 1`,
`hpol : U.MutuallyPolar V`, and `0 ≤ ⟪t, U.vertices i⟫_ℝ`, the infimum of `angle t y` over unit
vectors `y ∈ V.facetSubspace i` equals `arcsin ⟪t, U.vertices i⟫_ℝ`. -/
theorem MutuallyPolar.sInf_angle_facetSubspace_right
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hn : 2 ≤ n) (hpol : U.MutuallyPolar V) {t : EuclideanSpace ℝ (Fin n)} (ht : ‖t‖ = 1)
    (i : Fin n) (h0 : 0 ≤ ⟪t, U.vertices i⟫_ℝ) :
    sInf ((fun y ↦ InnerProductGeometry.angle t y) ''
      {y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1 ∧ y ∈ V.facetSubspace i}) =
      Real.arcsin ⟪t, U.vertices i⟫_ℝ := by
  have hle1 : ⟪t, U.vertices i⟫_ℝ ≤ 1 := by simpa [ht] using real_inner_le_norm t (U.vertices i)
  rcases hle1.lt_or_eq with hlt | heq
  · exact (hpol.isLeast_angle_facetSubspace_right ht i h0 hlt).csInf_eq
  · -- When `⟪t, U.vertices i⟫_ℝ = 1`, `t = U.vertices i` is orthogonal to unit facet vectors.
    have htu : t = U.vertices i := by
      have hsq : ‖t - U.vertices i‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, ht, U.norm_vertices_apply, heq]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    obtain ⟨y₀, hy₀⟩ := V.nonempty_sphere_inter_facetSubspace hn i
    have himg : ((fun y ↦ InnerProductGeometry.angle t y) ''
        {y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1 ∧ y ∈ V.facetSubspace i}) =
        {Real.arcsin ⟪t, U.vertices i⟫_ℝ} := by
      ext θ
      simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨?_, fun hθ ↦ ⟨y₀, hy₀, ?_⟩⟩
      · rintro ⟨y, ⟨hy_norm, hy_mem⟩, rfl⟩
        rw [heq, Real.arcsin_one, htu, angle_eq_arccos_of_norm_one (U.norm_vertices i) hy_norm,
          hpol.inner_left_eq_zero_of_mem_facetSubspace_right hy_mem, Real.arccos_zero]
      · rw [hθ, heq, Real.arcsin_one, htu, angle_eq_arccos_of_norm_one (U.norm_vertices i) hy₀.1,
          hpol.inner_left_eq_zero_of_mem_facetSubspace_right hy₀.2, Real.arccos_zero]
    rw [himg, csInf_singleton]

/-! ### 2. Satô's Circumsphere–Insphere Duality -/

/-- **Polar circumsphere–insphere duality**: for mutually polar spherical simplices `U, V` in
`EuclideanSpace ℝ (Fin n)`, `(t, B)` is an inscribed sphere of `V` if and only if `(t, π / 2 - B)`
is a circumscribed sphere of `U`. -/
theorem MutuallyPolar.isInsphere_iff_isCircumsphere
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V) (t : EuclideanSpace ℝ (Fin n)) (B : ℝ) :
    V.IsInsphere t B ↔ U.IsCircumsphere t (Real.pi / 2 - B) := by
  constructor
  · rintro ⟨ht, hB0, hBpi, ⟨w, hw_pos, hsum⟩, hdist⟩
    refine ⟨ht, by linarith, by linarith, fun i ↦ ?_⟩
    have hpos : 0 < ⟪U.vertices i, t⟫_ℝ := by
      rw [hsum, inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [real_inner_smul_right]; exact mul_pos (hw_pos i) (hpol.inner_pos i)
      · intro j _ hji; rw [real_inner_smul_right, hpol.inner_eq_zero hji.symm, mul_zero]
    have habs := (hpol.infDist_facetSubspace_right t i).symm.trans (hdist i)
    rw [real_inner_comm, abs_of_pos hpos] at habs
    rw [habs, Real.cos_pi_div_two_sub]
  · rintro ⟨ht, hα0, hαpi, hinner⟩
    have hB0 : 0 < B := by linarith
    have hBpi : B < Real.pi / 2 := by linarith
    have hsin_pos : 0 < Real.sin B :=
      Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith [Real.pi_pos])
    have htu : ∀ i, ⟪t, U.vertices i⟫_ℝ = Real.sin B := fun i ↦ by
      rw [real_inner_comm, hinner i, Real.cos_pi_div_two_sub]
    refine ⟨ht, hB0, hBpi,
      ⟨fun i ↦ ⟪t, U.vertices i⟫_ℝ / ⟪U.vertices i, V.vertices i⟫_ℝ, fun i ↦ ?_,
        hpol.eq_sum_div_inner_smul_right t⟩, fun i ↦ ?_⟩
    · dsimp only; rw [htu i]; exact div_pos hsin_pos (hpol.inner_pos i)
    · rw [hpol.infDist_facetSubspace_right, htu i, abs_of_pos hsin_pos]

/-- Complementary form of polar circumsphere–insphere duality: `(t, β)` is a circumscribed sphere of
`U` if and only if `(t, π / 2 - β)` is an inscribed sphere of `V`. -/
theorem MutuallyPolar.isCircumsphere_iff_isInsphere
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V) (t : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    U.IsCircumsphere t β ↔ V.IsInsphere t (Real.pi / 2 - β) := by
  rw [hpol.isInsphere_iff_isCircumsphere]; ring_nf

/-- **Satô's circumsphere–insphere theorem**: if `U` and `V` are mutually polar spherical simplices
in `EuclideanSpace ℝ (Fin n)`, `(O_u, β)` is a circumscribed sphere of `U`, and `(I_v, B)` is an
inscribed sphere of `V`, then `β + B = π / 2` and `O_u = I_v`. -/
theorem MutuallyPolar.circumradius_add_inradius_eq_pi_div_two_and_center_eq
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V) {O_u I_v : EuclideanSpace ℝ (Fin n)} {β B : ℝ}
    (hU : U.IsCircumsphere O_u β) (hV : V.IsInsphere I_v B) :
    β + B = Real.pi / 2 ∧ O_u = I_v := by
  have hU' : U.IsCircumsphere I_v (Real.pi / 2 - B) :=
    (hpol.isInsphere_iff_isCircumsphere I_v B).mp hV
  obtain ⟨hO, hβ⟩ := hpol.isNondegenerate_left.isCircumsphere_unique hU hU'
  exact ⟨by linarith, hO⟩

/-! ### 3. Unique Polar Construction and Insphere Existence -/

/-- The `i`-th dual basis vector of a nondegenerate `n`-vertex spherical simplex `U` in
`EuclideanSpace ℝ (Fin n)`, defined as the Riesz representative of the dual coordinate functional
`hU.basis.coord i`. -/
@[expose]
noncomputable def IsNondegenerate.dualVec {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hU : U.IsNondegenerate) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (hU.basis.coord i).toContinuousLinearMap

/-- Definitional unfolding of `SphericalSimplex.IsNondegenerate.dualVec`. -/
theorem IsNondegenerate.dualVec_def {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hU : U.IsNondegenerate) (i : Fin n) :
    hU.dualVec i =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (hU.basis.coord i).toContinuousLinearMap := rfl

/-- Biorthogonality of `U.vertices` and `hU.dualVec`: `⟪U.vertices i, hU.dualVec j⟫_ℝ = δᵢⱼ`. -/
theorem IsNondegenerate.inner_vertices_dualVec {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hU : U.IsNondegenerate) (i j : Fin n) :
    ⟪U.vertices i, hU.dualVec j⟫_ℝ = if i = j then 1 else 0 := by
  rw [dualVec_def, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  change hU.basis.coord j (U.vertices i) = if i = j then 1 else 0
  rw [← hU.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Every dual basis vector `hU.dualVec i` has strictly positive norm. -/
theorem IsNondegenerate.norm_dualVec_pos {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hU : U.IsNondegenerate) (i : Fin n) : 0 < ‖hU.dualVec i‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have h1 := hU.inner_vertices_dualVec i i
  rw [h0, inner_zero_right] at h1
  simp at h1

/-- Uniqueness of the dual basis vector `hU.dualVec j`: any vector pairing to `δᵢⱼ` with
`U.vertices i` coincides with `hU.dualVec j`. -/
theorem IsNondegenerate.dualVec_unique {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hU : U.IsNondegenerate) {j : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, ⟪U.vertices i, x⟫_ℝ = if i = j then 1 else 0) :
    x = hU.dualVec j := by
  apply ext_inner_left ℝ; intro y
  rw [← hU.basis.sum_repr y, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_left, hU.basis_apply, hx i,
    hU.inner_vertices_dualVec i j]

/-- Coordinate expansion of any `x : EuclideanSpace ℝ (Fin n)` along `U.vertices` using
`hU.dualVec`. -/
theorem IsNondegenerate.eq_sum_inner_dualVec_smul
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} (hU : U.IsNondegenerate)
    (x : EuclideanSpace ℝ (Fin n)) :
    x = ∑ i, ⟪x, hU.dualVec i⟫_ℝ • U.vertices i := by
  conv_lhs => rw [← hU.basis.sum_repr x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hU.basis_apply]
  congr 1
  conv_rhs => rw [← hU.basis.sum_repr x]
  rw [sum_inner, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [real_inner_smul_left, hU.basis_apply, hU.inner_vertices_dualVec]
    simp
  · intro j _ hji
    rw [real_inner_smul_left, hU.basis_apply, hU.inner_vertices_dualVec]
    simp [hji]

/-- The canonical polar spherical simplex of a nondegenerate `n`-vertex spherical simplex `U` in
`EuclideanSpace ℝ (Fin n)`, defined for all `n : ℕ` by normalizing `hU.dualVec i`. -/
@[expose]
noncomputable def IsNondegenerate.polarSimplex
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} (hU : U.IsNondegenerate) :
    SphericalSimplex (EuclideanSpace ℝ (Fin n)) n where
  vertices i := ‖hU.dualVec i‖⁻¹ • hU.dualVec i
  norm_vertices i := by
    have hpos := hU.norm_dualVec_pos i
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  injective_vertices i j hij := by
    dsimp only at hij
    by_contra hne
    have hpos : 0 < ⟪U.vertices i, ‖hU.dualVec i‖⁻¹ • hU.dualVec i⟫_ℝ := by
      rw [real_inner_smul_right, hU.inner_vertices_dualVec]
      simp only [↓reduceIte, mul_one]
      exact inv_pos.mpr (hU.norm_dualVec_pos i)
    have hzero : ⟪U.vertices i, ‖hU.dualVec j‖⁻¹ • hU.dualVec j⟫_ℝ = 0 := by
      rw [real_inner_smul_right, hU.inner_vertices_dualVec]
      simp [hne]
    rw [hij] at hpos
    exact hpos.ne' hzero

/-- Vertex evaluation for `SphericalSimplex.IsNondegenerate.polarSimplex`. -/
@[simp, grind =]
theorem IsNondegenerate.polarSimplex_vertices_apply
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} (hU : U.IsNondegenerate) (i : Fin n) :
    hU.polarSimplex.vertices i = ‖hU.dualVec i‖⁻¹ • hU.dualVec i := rfl

/-- Every nondegenerate spherical simplex `U` in `EuclideanSpace ℝ (Fin n)` is mutually polar to
`hU.polarSimplex`. -/
theorem IsNondegenerate.mutuallyPolar_polarSimplex
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} (hU : U.IsNondegenerate) :
    U.MutuallyPolar hU.polarSimplex := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [polarSimplex_vertices_apply, real_inner_smul_right, hU.inner_vertices_dualVec]
    simp [hij]
  · rw [polarSimplex_vertices_apply, real_inner_smul_right, hU.inner_vertices_dualVec]
    simp only [↓reduceIte, mul_one]
    exact inv_pos.mpr (hU.norm_dualVec_pos i)

/-- The polar spherical simplex `hU.polarSimplex` is itself nondegenerate. -/
theorem IsNondegenerate.isNondegenerate_polarSimplex
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} (hU : U.IsNondegenerate) :
    hU.polarSimplex.IsNondegenerate :=
  hU.mutuallyPolar_polarSimplex.isNondegenerate_right

/-- Uniqueness of the polar simplex for all `n : ℕ`: any spherical simplex `V` mutually polar to
`U` coincides with `hU.polarSimplex`. -/
theorem MutuallyPolar.eq_polarSimplex {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V) (hU : U.IsNondegenerate := hpol.isNondegenerate_left) :
    V = hU.polarSimplex := by
  have hpol₀ : U.MutuallyPolar hU.polarSimplex := hU.mutuallyPolar_polarSimplex
  apply SphericalSimplex.ext
  funext i
  -- Step 1: check `c₂ • v₁ - c₁ • v₂` is orthogonal to every basis vector `U.vertices k`.
  set v₁ := V.vertices i
  set v₂ := hU.polarSimplex.vertices i
  set c₁ := ⟪U.vertices i, v₁⟫_ℝ
  set c₂ := ⟪U.vertices i, v₂⟫_ℝ
  have hc₁ : 0 < c₁ := hpol.inner_pos i
  have hc₂ : 0 < c₂ := hpol₀.inner_pos i
  have horth : ∀ k, ⟪U.vertices k, c₂ • v₁ - c₁ • v₂⟫_ℝ = 0 := fun k ↦ by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    rcases eq_or_ne k i with rfl | hki
    · ring
    · dsimp only [v₁, v₂]
      rw [hpol.inner_eq_zero hki, hpol₀.inner_eq_zero hki]
      ring
  have hsmul : c₂ • v₁ = c₁ • v₂ := sub_eq_zero.mp (by
    apply ext_inner_left ℝ; intro x
    rw [← hU.basis.sum_repr x, sum_inner, inner_zero_right]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [real_inner_smul_left, hU.basis_apply, horth k, mul_zero])
  -- Step 2: equate norms to deduce `c₂ = c₁` and cancel the nonzero scalar `c₁`.
  have hceq : c₂ = c₁ := by
    have hnorm := congrArg norm hsmul
    rwa [norm_smul, norm_smul, V.norm_vertices_apply, hU.polarSimplex.norm_vertices_apply,
      mul_one, mul_one, Real.norm_of_nonneg hc₂.le, Real.norm_of_nonneg hc₁.le] at hnorm
  rw [hceq] at hsmul
  exact smul_right_injective _ hc₁.ne' hsmul

/-- Involutivity of `SphericalSimplex.IsNondegenerate.polarSimplex` for all `n : ℕ`. -/
@[simp]
theorem IsNondegenerate.polarSimplex_polarSimplex
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} (hU : U.IsNondegenerate)
    (hUpol : hU.polarSimplex.IsNondegenerate := hU.isNondegenerate_polarSimplex) :
    hUpol.polarSimplex = U :=
  (hU.mutuallyPolar_polarSimplex.symm.eq_polarSimplex hUpol).symm

/-- Taking `polarSimplex` commutes with the antipodal involution. -/
theorem IsNondegenerate.polarSimplex_antipodal
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} (hU : U.IsNondegenerate)
    (hUant : U.antipodal.IsNondegenerate :=
      (SphericalSimplex.isNondegenerate_antipodal_iff U).mpr hU) :
    hUant.polarSimplex = hU.polarSimplex.antipodal := by
  refine ((SphericalSimplex.mutuallyPolar_antipodal_iff U hU.polarSimplex).mpr
    hU.mutuallyPolar_polarSimplex).eq_polarSimplex hUant |>.symm

/-- The canonical polar spherical simplex of a nondegenerate $n$-vertex spherical simplex `U` in
`EuclideanSpace ℝ (Fin n)` (`2 ≤ n`), constructed by normalizing the Riesz representatives of the
dual basis coordinate functionals of `U`. -/
@[expose]
noncomputable def IsNondegenerate.polar {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hn : 2 ≤ n) (hU : U.IsNondegenerate) : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n :=
  let _ := hn
  hU.polarSimplex

/-- Characterization of the vertices of `SphericalSimplex.IsNondegenerate.polar` in terms of
`hU.basis.coord`. -/
theorem IsNondegenerate.polar_def {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hn : 2 ≤ n) (hU : U.IsNondegenerate) (i : Fin n) :
    (hU.polar hn).vertices i =
      ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (hU.basis.coord i).toContinuousLinearMap‖⁻¹ •
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (hU.basis.coord i).toContinuousLinearMap := rfl

/-- Every nondegenerate spherical simplex `U` in `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) is mutually
polar to `hU.polar hn`. -/
theorem IsNondegenerate.mutuallyPolar_polar {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hn : 2 ≤ n) (hU : U.IsNondegenerate) : U.MutuallyPolar (hU.polar hn) :=
  hU.mutuallyPolar_polarSimplex

/-- The polar spherical simplex `hU.polar hn` is itself nondegenerate. -/
theorem IsNondegenerate.isNondegenerate_polar {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hn : 2 ≤ n) (hU : U.IsNondegenerate) : (hU.polar hn).IsNondegenerate :=
  hU.isNondegenerate_polarSimplex

/-- **Uniqueness of the polar simplex**: any spherical simplex `V` in `EuclideanSpace ℝ (Fin n)`
(`2 ≤ n`) mutually polar to `U` coincides with `hU.polar hn`. -/
theorem MutuallyPolar.eq_polar {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V) (hn : 2 ≤ n)
    (hU : U.IsNondegenerate := hpol.isNondegenerate_left) : V = hU.polar hn :=
  hpol.eq_polarSimplex hU

/-- **Involutivity of spherical polarity**: taking the polar simplex twice in
`EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) recovers the original spherical simplex `U`. -/
@[simp]
theorem IsNondegenerate.polar_polar {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hn : 2 ≤ n) (hU : U.IsNondegenerate)
    (hUpol : (hU.polar hn).IsNondegenerate := hU.isNondegenerate_polar hn) :
    hUpol.polar hn = U :=
  hU.polarSimplex_polarSimplex hUpol

/-- Every nondegenerate $n$-vertex spherical simplex in `EuclideanSpace ℝ (Fin n)` with `2 ≤ n`
admits a unique inscribed sphere `(t, B)`. -/
theorem IsNondegenerate.existsUnique_isInsphere {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hn : 2 ≤ n) (hU : U.IsNondegenerate) :
    ∃! p : EuclideanSpace ℝ (Fin n) × ℝ, U.IsInsphere p.1 p.2 := by
  have hpol : (hU.polar hn).MutuallyPolar U := (hU.mutuallyPolar_polar hn).symm
  obtain ⟨⟨O_v, γ⟩, hcirc, huniq⟩ := (hU.isNondegenerate_polar hn).existsUnique_isCircumsphere hn
  refine ⟨(O_v, Real.pi / 2 - γ), (hpol.isCircumsphere_iff_isInsphere O_v γ).mp hcirc, ?_⟩
  rintro ⟨t, B⟩ hins
  obtain ⟨rfl, hγ⟩ := Prod.mk.inj
    (huniq (t, Real.pi / 2 - B) ((hpol.isInsphere_iff_isCircumsphere t B).mp hins))
  exact Prod.ext rfl (by linarith)

/-- The unique incenter of a nondegenerate $n$-vertex spherical simplex in
`EuclideanSpace ℝ (Fin n)` (`2 ≤ n`). -/
@[expose]
noncomputable def IsNondegenerate.incenter {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hn : 2 ≤ n) (hU : U.IsNondegenerate) : EuclideanSpace ℝ (Fin n) :=
  (hU.existsUnique_isInsphere hn).choose.1

/-- Definitional unfolding of `SphericalSimplex.IsNondegenerate.incenter`. -/
theorem IsNondegenerate.incenter_def {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hn : 2 ≤ n) (hU : U.IsNondegenerate) :
    hU.incenter hn = (hU.existsUnique_isInsphere hn).choose.1 := rfl

/-- The unique intrinsic inradius of a nondegenerate $n$-vertex spherical simplex in
`EuclideanSpace ℝ (Fin n)` (`2 ≤ n`). -/
@[expose]
noncomputable def IsNondegenerate.inradius {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hn : 2 ≤ n) (hU : U.IsNondegenerate) : ℝ :=
  (hU.existsUnique_isInsphere hn).choose.2

/-- Definitional unfolding of `SphericalSimplex.IsNondegenerate.inradius`. -/
theorem IsNondegenerate.inradius_def {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hn : 2 ≤ n) (hU : U.IsNondegenerate) :
    hU.inradius hn = (hU.existsUnique_isInsphere hn).choose.2 := rfl

/-- The pair `(hU.incenter hn, hU.inradius hn)` forms the inscribed sphere of `U`. -/
theorem IsNondegenerate.isInsphere_incenter {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hn : 2 ≤ n) (hU : U.IsNondegenerate) :
    U.IsInsphere (hU.incenter hn) (hU.inradius hn) :=
  (hU.existsUnique_isInsphere hn).choose_spec.1

/-- Uniqueness of the inscribed sphere `(t, B)` of a nondegenerate $n$-vertex spherical simplex in
`EuclideanSpace ℝ (Fin n)` (`2 ≤ n`). -/
theorem IsNondegenerate.isInsphere_unique
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} (hn : 2 ≤ n) (hU : U.IsNondegenerate)
    {t₁ t₂ : EuclideanSpace ℝ (Fin n)} {B₁ B₂ : ℝ}
    (h₁ : U.IsInsphere t₁ B₁) (h₂ : U.IsInsphere t₂ B₂) :
    t₁ = t₂ ∧ B₁ = B₂ := by
  have hpol : (hU.polar hn).MutuallyPolar U := (hU.mutuallyPolar_polar hn).symm
  have hc₁ : (hU.polar hn).IsCircumsphere t₁ (Real.pi / 2 - B₁) :=
    (hpol.isInsphere_iff_isCircumsphere t₁ B₁).mp h₁
  have hc₂ : (hU.polar hn).IsCircumsphere t₂ (Real.pi / 2 - B₂) :=
    (hpol.isInsphere_iff_isCircumsphere t₂ B₂).mp h₂
  obtain ⟨rfl, hB⟩ := (hU.isNondegenerate_polar hn).isCircumsphere_unique hc₁ hc₂
  exact ⟨rfl, by linarith⟩

/-- Any incenter of a nondegenerate $n$-vertex spherical simplex in `EuclideanSpace ℝ (Fin n)`
(`2 ≤ n`) equals `hU.incenter hn`. -/
theorem IsInsphere.eq_incenter
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} {t : EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (h : U.IsInsphere t B) (hn : 2 ≤ n) (hU : U.IsNondegenerate) :
    t = hU.incenter hn :=
  (hU.isInsphere_unique hn h (hU.isInsphere_incenter hn)).1

/-- Any intrinsic inradius of a nondegenerate $n$-vertex spherical simplex in
`EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) equals `hU.inradius hn`. -/
theorem IsInsphere.eq_inradius
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} {t : EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (h : U.IsInsphere t B) (hn : 2 ≤ n) (hU : U.IsNondegenerate) :
    B = hU.inradius hn :=
  (hU.isInsphere_unique hn h (hU.isInsphere_incenter hn)).2

end PolarDuality

end SphericalSimplex

/-! ### 4. Positive and Negative Benchmark Witnesses -/

section Witnesses

/-- The standard orthonormal $n$-vertex spherical simplex in `EuclideanSpace ℝ (Fin n)`, with
vertices `EuclideanSpace.single i 1`. -/
@[expose]
noncomputable def stdOrthonormalSphericalSimplex (n : ℕ) :
    SphericalSimplex (EuclideanSpace ℝ (Fin n)) n where
  vertices i := EuclideanSpace.single i 1
  norm_vertices i := by simp
  injective_vertices i j hij := by
    by_contra hne
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hij
    simp [Ne.symm hne] at h1

/-- Definitional unfolding of `InnerProductGeometry.stdOrthonormalSphericalSimplex`. -/
theorem stdOrthonormalSphericalSimplex_def (n : ℕ) :
    (stdOrthonormalSphericalSimplex n).vertices = fun i : Fin n ↦ EuclideanSpace.single i 1 := rfl

/-- Evaluation of the `i`-th vertex of `InnerProductGeometry.stdOrthonormalSphericalSimplex`. -/
@[simp, grind =]
theorem stdOrthonormalSphericalSimplex_vertices_apply (n : ℕ) (i : Fin n) :
    (stdOrthonormalSphericalSimplex n).vertices i = EuclideanSpace.single i 1 := rfl

/-- The standard orthonormal spherical simplex in `EuclideanSpace ℝ (Fin n)` is mutually polar to
itself for every `n : ℕ`. -/
theorem mutuallyPolar_stdOrthonormalSphericalSimplex (n : ℕ) :
    (stdOrthonormalSphericalSimplex n).MutuallyPolar (stdOrthonormalSphericalSimplex n) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp [EuclideanSpace.inner_single_right, hij]
  · simp

/-- The standard orthonormal spherical simplex in `EuclideanSpace ℝ (Fin n)` is nondegenerate for
every `n : ℕ`. -/
theorem isNondegenerate_stdOrthonormalSphericalSimplex (n : ℕ) :
    (stdOrthonormalSphericalSimplex n).IsNondegenerate :=
  (mutuallyPolar_stdOrthonormalSphericalSimplex n).isNondegenerate_left

/-- Explicit circumscribed sphere of `stdOrthonormalSphericalSimplex n` for `2 ≤ n`: center
`((n : ℝ).sqrt)⁻¹ • ∑ i : Fin n, EuclideanSpace.single i 1` and circumradius
`Real.arccos (((n : ℝ).sqrt)⁻¹)`. -/
theorem isCircumsphere_stdOrthonormalSphericalSimplex {n : ℕ} (hn : 2 ≤ n) :
    (stdOrthonormalSphericalSimplex n).IsCircumsphere
      (((n : ℝ).sqrt)⁻¹ • ∑ i : Fin n, EuclideanSpace.single i 1)
      (Real.arccos (((n : ℝ).sqrt)⁻¹)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hsqrt_pos : 0 < (n : ℝ).sqrt := Real.sqrt_pos.mpr hn_pos
  have hsqrt_gt_one : 1 < (n : ℝ).sqrt := by
    rwa [← Real.sqrt_one, Real.sqrt_lt_sqrt_iff zero_le_one]
  have hinv_pos : 0 < ((n : ℝ).sqrt)⁻¹ := inv_pos.mpr hsqrt_pos
  have hinv_lt_one : ((n : ℝ).sqrt)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt_one
  set s : EuclideanSpace ℝ (Fin n) := ∑ i : Fin n, EuclideanSpace.single i 1
  have hinner_s : ∀ i : Fin n, ⟪EuclideanSpace.single i (1 : ℝ), s⟫_ℝ = 1 := fun i ↦ by
    rw [inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hji
      simp [EuclideanSpace.inner_single_right, hji.symm]
  have hnorm_s_sq : ‖s‖ ^ 2 = (n : ℝ) := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪s, s⟫_ℝ = ∑ i : Fin n, ⟪EuclideanSpace.single i (1 : ℝ), s⟫_ℝ := sum_inner _ _ _
      _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ hinner_s i
      _ = (n : ℝ) := by simp
  have hnorm_s : ‖s‖ = (n : ℝ).sqrt := by rw [← Real.sqrt_sq (norm_nonneg s), hnorm_s_sq]
  refine ⟨?_, Real.arccos_pos.mpr hinv_lt_one, Real.arccos_lt_pi_div_two.mpr hinv_pos, fun i ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hinv_pos.le, hnorm_s, inv_mul_cancel₀ hsqrt_pos.ne']
  · rw [stdOrthonormalSphericalSimplex_vertices_apply, real_inner_smul_right, hinner_s i, mul_one,
      Real.cos_arccos (by linarith) hinv_lt_one.le]

/-- Explicit inscribed sphere of `stdOrthonormalSphericalSimplex n` for `2 ≤ n`: center
`((n : ℝ).sqrt)⁻¹ • ∑ i : Fin n, EuclideanSpace.single i 1` and inradius
`Real.arcsin (((n : ℝ).sqrt)⁻¹)`. -/
theorem isInsphere_stdOrthonormalSphericalSimplex {n : ℕ} (hn : 2 ≤ n) :
    (stdOrthonormalSphericalSimplex n).IsInsphere
      (((n : ℝ).sqrt)⁻¹ • ∑ i : Fin n, EuclideanSpace.single i 1)
      (Real.arcsin (((n : ℝ).sqrt)⁻¹)) := by
  rw [(mutuallyPolar_stdOrthonormalSphericalSimplex n).isInsphere_iff_isCircumsphere,
    ← Real.arccos_eq_pi_div_two_sub_arcsin]
  exact isCircumsphere_stdOrthonormalSphericalSimplex hn

/-- Three pairwise distinct equatorial unit vectors `(1, 0, 0)`, `(0, 1, 0)`, `(-1, 0, 0)` in
`EuclideanSpace ℝ (Fin 3)`, forming a degenerate $3$-vertex spherical simplex. -/
@[expose]
noncomputable def equatorialSphericalSimplexFinThree :
    SphericalSimplex (EuclideanSpace ℝ (Fin 3)) 3 where
  vertices := ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, -EuclideanSpace.single 0 1]
  norm_vertices i := by fin_cases i <;> simp
  injective_vertices i j hij := by
    fin_cases i <;> fin_cases j
    all_goals first | rfl | (
      exfalso
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hij
      norm_num at h0)

/-- Definitional unfolding of `InnerProductGeometry.equatorialSphericalSimplexFinThree`. -/
theorem equatorialSphericalSimplexFinThree_def :
    equatorialSphericalSimplexFinThree.vertices =
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, -EuclideanSpace.single 0 1] := rfl

/-- Negative witness: `equatorialSphericalSimplexFinThree` is not nondegenerate. -/
theorem not_isNondegenerate_equatorialSphericalSimplexFinThree :
    ¬ equatorialSphericalSimplexFinThree.IsNondegenerate := by
  rw [SphericalSimplex.isNondegenerate_iff, Fintype.linearIndependent_iff]
  push Not
  refine ⟨![1, 0, 1], ?_, 0, one_ne_zero⟩
  rw [Fin.sum_univ_three]
  simp [equatorialSphericalSimplexFinThree_def]

/-- Negative witness: `equatorialSphericalSimplexFinThree` admits no mutually polar spherical
simplex `V`. -/
theorem not_mutuallyPolar_equatorialSphericalSimplexFinThree
    (V : SphericalSimplex (EuclideanSpace ℝ (Fin 3)) 3) :
    ¬ equatorialSphericalSimplexFinThree.MutuallyPolar V :=
  fun hpol ↦ not_isNondegenerate_equatorialSphericalSimplexFinThree hpol.isNondegenerate_left

/-- Negative witness: `equatorialSphericalSimplexFinThree` admits no inscribed sphere `(t, B)`. -/
theorem not_isInsphere_equatorialSphericalSimplexFinThree
    (t : EuclideanSpace ℝ (Fin 3)) (B : ℝ) :
    ¬ equatorialSphericalSimplexFinThree.IsInsphere t B :=
  fun hins ↦ not_isNondegenerate_equatorialSphericalSimplexFinThree hins.isNondegenerate

/-- Negative witness: `equatorialSphericalSimplexFinThree` admits no circumscribed sphere
`(t, α)`. -/
theorem not_isCircumsphere_equatorialSphericalSimplexFinThree
    (t : EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    ¬ equatorialSphericalSimplexFinThree.IsCircumsphere t α := by
  intro hcirc
  have h0 : equatorialSphericalSimplexFinThree.vertices 0 +
      equatorialSphericalSimplexFinThree.vertices 2 = 0 := by
    simp [equatorialSphericalSimplexFinThree_def]
  have hsum : ⟪equatorialSphericalSimplexFinThree.vertices 0 +
      equatorialSphericalSimplexFinThree.vertices 2, t⟫_ℝ = 0 := by rw [h0, inner_zero_left]
  rw [inner_add_left, hcirc.inner_eq 0, hcirc.inner_eq 2] at hsum
  linarith [hcirc.cos_pos]

end Witnesses

end InnerProductGeometry
