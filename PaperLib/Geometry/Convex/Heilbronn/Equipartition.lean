module

public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Measure
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Convex Equipartition, Oriented Half-Planes, and Polytope Slicing

Foundational planar convex and measure-theoretic equipartition results on
`EuclideanSpace ℝ (Fin 2)` (and affine half-space slicing for `Convex.IsPolytope` in real vector
spaces) in Lean with standard Lean axioms:

* **Oriented planar normals and closed half-planes**: unit normal vectors
  `EuclideanGeometry.orientedNormal`, closed positive and negative half-planes
  `EuclideanGeometry.orientedHalfPlanePos` and `EuclideanGeometry.orientedHalfPlaneNeg`, convexity,
  closedness, Borel measurability, $\pi$-rotation duality, and Lebesgue nullity of the boundary
  line (`EuclideanGeometry.volume_orientedHalfPlanePos_inter_neg`).
* **Polytope half-space slicing**: closure of `Convex.IsPolytope` under intersection with closed
  affine half-spaces (`Convex.IsPolytope.inter_affine_nonneg`,
  `Convex.IsPolytope.inter_affine_nonpos`) and oriented planar half-planes
  (`Convex.IsPolytope.inter_orientedHalfPlanePos`,
  `Convex.IsPolytope.inter_orientedHalfPlaneNeg`).
* **Continuous angular bisection**: `EuclideanGeometry.exists_orientedHalfPlane_bisect_volumeReal`
  and `EuclideanGeometry.exists_planarPolytope_halfPlane_bisect` show that every bounded
  null-measurable planar set (and every planar convex polytope through any point $P \in C$) is
  bisected in Lebesgue area by an oriented line through $P$.
* **Parallel slab equipartition**: `EuclideanGeometry.exists_convex_slab_partition` partitions any
  bounded unit-area planar convex set into $m \ge 1$ convex parallel slabs of equal area $m^{-1}$.

## Main declarations

* `EuclideanGeometry.orientedNormal`, `EuclideanGeometry.orientedNormal_def`,
  `EuclideanGeometry.orientedNormal_apply_zero`, `EuclideanGeometry.orientedNormal_apply_one`,
  `EuclideanGeometry.orientedNormal_norm`, `EuclideanGeometry.orientedNormal_ne_zero`,
  `EuclideanGeometry.orientedNormal_add_pi`, `EuclideanGeometry.continuous_orientedNormal`.
* `EuclideanGeometry.orientedHalfPlanePos`, `EuclideanGeometry.orientedHalfPlanePos_def`,
  `EuclideanGeometry.mem_orientedHalfPlanePos_iff`,
  `EuclideanGeometry.convex_orientedHalfPlanePos`,
  `EuclideanGeometry.isClosed_orientedHalfPlanePos`,
  `EuclideanGeometry.measurableSet_orientedHalfPlanePos`,
  `EuclideanGeometry.self_mem_orientedHalfPlanePos`.
* `EuclideanGeometry.orientedHalfPlaneNeg`, `EuclideanGeometry.orientedHalfPlaneNeg_def`,
  `EuclideanGeometry.mem_orientedHalfPlaneNeg_iff`,
  `EuclideanGeometry.convex_orientedHalfPlaneNeg`,
  `EuclideanGeometry.isClosed_orientedHalfPlaneNeg`,
  `EuclideanGeometry.measurableSet_orientedHalfPlaneNeg`,
  `EuclideanGeometry.self_mem_orientedHalfPlaneNeg`,
  `EuclideanGeometry.orientedHalfPlanePos_add_pi`,
  `EuclideanGeometry.orientedHalfPlanePos_union_neg`,
  `EuclideanGeometry.volume_orientedHalfPlanePos_inter_neg`.
* `Convex.IsPolytope.inter_affine_nonneg`, `Convex.IsPolytope.inter_affine_nonpos`,
  `Convex.IsPolytope.inter_orientedHalfPlanePos`,
  `Convex.IsPolytope.inter_orientedHalfPlaneNeg`.
* `EuclideanGeometry.exists_orientedHalfPlane_bisect_volumeReal`,
  `EuclideanGeometry.exists_planarPolytope_halfPlane_bisect`,
  `EuclideanGeometry.exists_convex_slab_partition`.

## References

* Rishikesh Gajjala, Jayanth Ravi, *Improved upper bounds for the Heilbronn's Problem for
  $k$-gons*, arXiv:2405.12945 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace EuclideanGeometry

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Oriented Planar Half-Planes and Affine Null Lines -/

section HalfPlanes

private lemma inner_fin2 (x y : E2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private def mkAffine (a b c : ℝ) : E2 →ᵃ[ℝ] ℝ where
  toFun x := a * x 0 + b * x 1 + c
  linear :=
    { toFun := fun x ↦ a * x 0 + b * x 1
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp; ring }
  map_vadd' := fun v x ↦ by simp [vadd_eq_add]; ring

private lemma mkAffine_apply (a b c : ℝ) (x : E2) :
    mkAffine a b c x = a * x 0 + b * x 1 + c := by rfl

private lemma volume_mkAffine_eq_zero {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    MeasureTheory.volume {x : E2 | mkAffine a b c x = 0} = 0 := by
  by_cases hne : ({x : E2 | mkAffine a b c x = 0}).Nonempty
  · obtain ⟨P, hP⟩ := hne
    change a * P 0 + b * P 1 + c = 0 at hP
    let L : AffineSubspace ℝ E2 := AffineSubspace.mk' P (LinearMap.ker (mkAffine a b c).linear)
    have hL_eq : (L : Set E2) = {x : E2 | mkAffine a b c x = 0} := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_ofPred_eq, mkAffine]
      change a * (x 0 - P 0) + b * (x 1 - P 1) = 0 ↔ a * x 0 + b * x 1 + c = 0
      constructor <;> intro hx <;> linarith
    have hL_ne_top : L ≠ ⊤ := by
      intro htop
      have hall : ∀ x : E2, mkAffine a b c x = 0 := fun x ↦ by
        have hx : x ∈ (L : Set E2) := htop ▸ Set.mem_univ x
        rwa [hL_eq, Set.mem_ofPred_eq] at hx
      have h0 : c = 0 := by simpa [mkAffine_apply] using hall 0
      have h1 : a + c = 0 := by simpa [mkAffine_apply] using hall (planarPoint 1 0)
      have h2 : b + c = 0 := by simpa [mkAffine_apply] using hall (planarPoint 0 1)
      rcases h with ha | hb | hc <;> [exact ha (by linarith); exact hb (by linarith); exact hc h0]
    rw [← hL_eq]
    exact Measure.addHaar_affineSubspace MeasureTheory.volume L hL_ne_top
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- Unit normal vector `(-sin θ, cos θ)` in `EuclideanSpace ℝ (Fin 2)` at angle `θ`. -/
noncomputable def orientedNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (-Real.sin θ) (Real.cos θ)

/-- Definitional unfolding of `EuclideanGeometry.orientedNormal`. -/
theorem orientedNormal_def (θ : ℝ) :
    orientedNormal θ = planarPoint (-Real.sin θ) (Real.cos θ) := by rfl

/-- Zeroth coordinate of `EuclideanGeometry.orientedNormal θ`. -/
@[simp, grind =]
theorem orientedNormal_apply_zero (θ : ℝ) : orientedNormal θ 0 = -Real.sin θ :=
  planarPoint_apply_zero (-Real.sin θ) (Real.cos θ)

/-- First coordinate of `EuclideanGeometry.orientedNormal θ`. -/
@[simp, grind =]
theorem orientedNormal_apply_one (θ : ℝ) : orientedNormal θ 1 = Real.cos θ :=
  planarPoint_apply_one (-Real.sin θ) (Real.cos θ)

/-- Every `EuclideanGeometry.orientedNormal θ` has Euclidean norm `1`. -/
theorem orientedNormal_norm (θ : ℝ) : ‖orientedNormal θ‖ = 1 := by
  have hsq : ‖orientedNormal θ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.sin_sq_add_cos_sq]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (orientedNormal θ)])

/-- Every `EuclideanGeometry.orientedNormal θ` is nonzero. -/
theorem orientedNormal_ne_zero (θ : ℝ) : orientedNormal θ ≠ 0 := by
  intro h
  have h1 := orientedNormal_norm θ
  simp [h] at h1

/-- Shifting the angle by `π` negates `EuclideanGeometry.orientedNormal`. -/
theorem orientedNormal_add_pi (θ : ℝ) : orientedNormal (θ + Real.pi) = -orientedNormal θ := by
  ext i
  fin_cases i <;> simp [Real.sin_add_pi, Real.cos_add_pi]

/-- `EuclideanGeometry.orientedNormal` depends continuously on `θ : ℝ`. -/
theorem continuous_orientedNormal : Continuous orientedNormal :=
  continuous_planarPoint.comp (Real.continuous_sin.neg.prodMk Real.continuous_cos)

/-- Closed positive half-plane through `P` with normal `orientedNormal θ`. -/
noncomputable def orientedHalfPlanePos (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ inner ℝ (x - P) (orientedNormal θ)}

/-- Closed negative half-plane through `P` with normal `orientedNormal θ`. -/
noncomputable def orientedHalfPlaneNeg (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | inner ℝ (x - P) (orientedNormal θ) ≤ 0}

/-- Definitional unfolding of `EuclideanGeometry.orientedHalfPlanePos`. -/
theorem orientedHalfPlanePos_def (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    orientedHalfPlanePos P θ = {x | 0 ≤ inner ℝ (x - P) (orientedNormal θ)} := by rfl

/-- Definitional unfolding of `EuclideanGeometry.orientedHalfPlaneNeg`. -/
theorem orientedHalfPlaneNeg_def (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    orientedHalfPlaneNeg P θ = {x | inner ℝ (x - P) (orientedNormal θ) ≤ 0} := by rfl

/-- Membership characterization for `EuclideanGeometry.orientedHalfPlanePos`. -/
@[simp, grind =]
theorem mem_orientedHalfPlanePos_iff (P x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    x ∈ orientedHalfPlanePos P θ ↔ 0 ≤ inner ℝ (x - P) (orientedNormal θ) := by rfl

/-- Membership characterization for `EuclideanGeometry.orientedHalfPlaneNeg`. -/
@[simp, grind =]
theorem mem_orientedHalfPlaneNeg_iff (P x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    x ∈ orientedHalfPlaneNeg P θ ↔ inner ℝ (x - P) (orientedNormal θ) ≤ 0 := by rfl

private lemma inner_sub_orientedNormal (x P : E2) (θ : ℝ) :
    inner ℝ (x - P) (orientedNormal θ) =
      -mkAffine (Real.sin θ) (-Real.cos θ) (Real.cos θ * P 1 - Real.sin θ * P 0) x := by
  rw [inner_fin2]
  simp [mkAffine_apply]
  ring

private lemma convex_setOf_affine_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ᵃ[ℝ] ℝ) : Convex ℝ {x : E | 0 ≤ φ x} := by
  intro x hx y hy a b ha hb hab
  have hx0 : φ x = φ.linear x + φ 0 := by simpa only [vadd_eq_add, add_zero] using φ.map_vadd 0 x
  have hy0 : φ y = φ.linear y + φ 0 := by simpa only [vadd_eq_add, add_zero] using φ.map_vadd 0 y
  have hxy0 : φ (a • x + b • y) = φ.linear (a • x + b • y) + φ 0 := by
    simpa only [vadd_eq_add, add_zero] using φ.map_vadd 0 (a • x + b • y)
  have hval : φ (a • x + b • y) = a * φ x + b * φ y := by
    rw [hxy0, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx0, hy0]
    linear_combination (φ 0) * hab.symm
  rw [Set.mem_ofPred_eq, hval]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private lemma convex_setOf_affine_nonpos {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ᵃ[ℝ] ℝ) : Convex ℝ {x : E | φ x ≤ 0} := by
  have h : {x : E | φ x ≤ 0} = {x : E | 0 ≤ (-φ) x} := by ext x; simp
  rw [h]
  exact convex_setOf_affine_nonneg (-φ)

/-- Every closed positive oriented half-plane is convex. -/
theorem convex_orientedHalfPlanePos (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Convex ℝ (orientedHalfPlanePos P θ) := by
  have h : orientedHalfPlanePos P θ =
      {x | mkAffine (Real.sin θ) (-Real.cos θ)
        (Real.cos θ * P 1 - Real.sin θ * P 0) x ≤ 0} := by
    ext x; simp [inner_sub_orientedNormal]
  rw [h]
  exact convex_setOf_affine_nonpos _

/-- Every closed negative oriented half-plane is convex. -/
theorem convex_orientedHalfPlaneNeg (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Convex ℝ (orientedHalfPlaneNeg P θ) := by
  have h : orientedHalfPlaneNeg P θ =
      {x | 0 ≤ mkAffine (Real.sin θ) (-Real.cos θ)
        (Real.cos θ * P 1 - Real.sin θ * P 0) x} := by
    ext x; simp [inner_sub_orientedNormal]
  rw [h]
  exact convex_setOf_affine_nonneg _

/-- Every closed positive oriented half-plane is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_orientedHalfPlanePos (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    IsClosed (orientedHalfPlanePos P θ) :=
  isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)

/-- Every closed negative oriented half-plane is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_orientedHalfPlaneNeg (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    IsClosed (orientedHalfPlaneNeg P θ) :=
  isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const

/-- Every closed positive oriented half-plane is Borel measurable. -/
theorem measurableSet_orientedHalfPlanePos (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    MeasurableSet (orientedHalfPlanePos P θ) :=
  (isClosed_orientedHalfPlanePos P θ).measurableSet

/-- Every closed negative oriented half-plane is Borel measurable. -/
theorem measurableSet_orientedHalfPlaneNeg (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    MeasurableSet (orientedHalfPlaneNeg P θ) :=
  (isClosed_orientedHalfPlaneNeg P θ).measurableSet

/-- The base point `P` lies in `orientedHalfPlanePos P θ`. -/
theorem self_mem_orientedHalfPlanePos (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    P ∈ orientedHalfPlanePos P θ := by simp

/-- The base point `P` lies in `orientedHalfPlaneNeg P θ`. -/
theorem self_mem_orientedHalfPlaneNeg (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    P ∈ orientedHalfPlaneNeg P θ := by simp

/-- Rotating the normal by `π` turns the positive half-plane into the negative half-plane. -/
theorem orientedHalfPlanePos_add_pi (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    orientedHalfPlanePos P (θ + Real.pi) = orientedHalfPlaneNeg P θ := by
  ext x; simp [orientedNormal_add_pi, inner_neg_right]

/-- The positive and negative closed half-planes through `P` cover `EuclideanSpace ℝ (Fin 2)`. -/
theorem orientedHalfPlanePos_union_neg (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    orientedHalfPlanePos P θ ∪ orientedHalfPlaneNeg P θ = Set.univ := by
  ext x; simp [le_total]

/-- The boundary line `orientedHalfPlanePos P θ ∩ orientedHalfPlaneNeg P θ` has Lebesgue measure
zero. -/
theorem volume_orientedHalfPlanePos_inter_neg (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    MeasureTheory.volume (orientedHalfPlanePos P θ ∩ orientedHalfPlaneNeg P θ) = 0 := by
  have hset : orientedHalfPlanePos P θ ∩ orientedHalfPlaneNeg P θ =
      {x | mkAffine (Real.sin θ) (-Real.cos θ)
        (Real.cos θ * P 1 - Real.sin θ * P 0) x = 0} := by
    ext x
    simp only [mem_inter_iff, mem_orientedHalfPlanePos_iff, mem_orientedHalfPlaneNeg_iff,
      inner_sub_orientedNormal, Set.mem_ofPred_eq, mkAffine_apply]
    constructor
    · rintro ⟨h1, h2⟩; linarith
    · intro h; exact ⟨by linarith, by linarith⟩
  rw [hset]
  refine volume_mkAffine_eq_zero ?_
  by_contra h0; push Not at h0
  have h1 := Real.sin_sq_add_cos_sq θ
  rw [h0.1, neg_eq_zero.mp h0.2.1] at h1
  norm_num at h1

end HalfPlanes

private lemma convex_affine_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ᵃ[ℝ] ℝ) : Convex ℝ {x : E | 0 ≤ φ x} :=
  convex_setOf_affine_nonneg φ

end EuclideanGeometry

/-! ### Section 2: Polytope Half-Space Slicing -/

namespace Convex

open EuclideanGeometry

section PolytopeSlicing

/-- Intersecting a convex polytope in a real vector space with a closed affine half-space
`{x | 0 ≤ φ x}` produces a convex polytope. -/
theorem IsPolytope.inter_affine_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex.IsPolytope C) (φ : E →ᵃ[ℝ] ℝ) :
    Convex.IsPolytope (C ∩ {x | 0 ≤ φ x}) := by
  classical
  obtain ⟨V, rfl⟩ := hC
  let Vp : Finset E := V.filter (fun v ↦ 0 ≤ φ v)
  let Vn : Finset E := V.filter (fun v ↦ ¬ (0 ≤ φ v))
  let cross : E × E → E := fun p ↦ AffineMap.lineMap p.1 p.2 (φ p.1 / (φ p.1 - φ p.2))
  let V' : Finset E := Vp ∪ (Vp ×ˢ Vn).image cross
  refine ⟨V', Subset.antisymm ?_ ?_⟩
  · refine convexHull_min ?_ ((convex_convexHull ℝ _).inter (convex_affine_nonneg φ))
    intro z hz
    rcases Finset.mem_union.mp hz with hzVp | hzImg
    · obtain ⟨hzV, hzφ⟩ := Finset.mem_filter.mp hzVp
      exact ⟨subset_convexHull ℝ _ hzV, hzφ⟩
    · obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hzImg
      obtain ⟨huV, huφ⟩ := Finset.mem_filter.mp (Finset.mem_product.mp huv).1
      obtain ⟨hvV, hvφ'⟩ := Finset.mem_filter.mp (Finset.mem_product.mp huv).2
      have hvφ : φ v < 0 := lt_of_not_ge hvφ'
      have hden : 0 < φ u - φ v := by linarith
      let t : ℝ := φ u / (φ u - φ v)
      refine ⟨(convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ huV)
        (subset_convexHull ℝ _ hvV) ⟨div_nonneg huφ hden.le, (div_le_one hden).mpr (by linarith)⟩,
        ?_⟩
      change 0 ≤ φ (AffineMap.lineMap u v t)
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
      have hzero : (1 - t) * φ u + t * φ v = 0 := by
        dsimp [t]; field_simp [hden.ne']; ring
      linarith
  · intro x ⟨hxC, hxφ⟩
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hxC
    have hsplit_w : ∑ u ∈ Vp, w u + ∑ v ∈ Vn, w v = 1 := by
      rw [← hw1]; exact Finset.sum_filter_add_sum_filter_not V (fun v ↦ 0 ≤ φ v) w
    have hsplit_x : ∑ u ∈ Vp, w u • u + ∑ v ∈ Vn, w v • v = x := by
      rw [← hwx]; exact Finset.sum_filter_add_sum_filter_not V (fun v ↦ 0 ≤ φ v) (fun v ↦ w v • v)
    have hφ_comb : φ x = ∑ v ∈ V, w v * φ v := by
      have hlin : ∀ y : E, φ y = φ.linear y + φ 0 := fun y ↦ by
        simpa only [vadd_eq_add, add_zero] using φ.map_vadd 0 y
      rw [← hwx, hlin (∑ v ∈ V, w v • v), map_sum]
      simp_rw [map_smul, smul_eq_mul]
      have h0 : φ 0 = ∑ v ∈ V, w v * φ 0 := by rw [← Finset.sum_mul, hw1, one_mul]
      rw [h0, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [hlin v]; ring
    have hφ_split : φ x = (∑ u ∈ Vp, w u * φ u) - ∑ v ∈ Vn, w v * (-φ v) := by
      rw [hφ_comb,
        ← Finset.sum_filter_add_sum_filter_not V (fun v ↦ 0 ≤ φ v) (fun v ↦ w v * φ v)]
      simp only [Vp, Vn, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    let A : ℝ := ∑ u ∈ Vp, w u * φ u
    let B : ℝ := ∑ v ∈ Vn, w v * (-φ v)
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun u hu ↦
      mul_nonneg (hw0 u (Finset.mem_filter.mp hu).1) (Finset.mem_filter.mp hu).2
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun v hv ↦
      mul_nonneg (hw0 v (Finset.mem_filter.mp hv).1)
        (neg_nonneg.mpr (lt_of_not_ge (Finset.mem_filter.mp hv).2).le)
    have hBA : B ≤ A := by change 0 ≤ φ x at hxφ; linarith
    rcases eq_or_lt_of_le hA_nn with hA0 | hApos
    · have hB0 : B = 0 := le_antisymm (hBA.trans hA0.symm.le) hB_nn
      have hvn0 : ∀ v ∈ Vn, w v = 0 := fun v hv ↦ by
        have hterm : w v * (-φ v) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
            mul_nonneg (hw0 z (Finset.mem_filter.mp hz).1)
              (neg_nonneg.mpr (lt_of_not_ge (Finset.mem_filter.mp hz).2).le)).mp hB0 v hv
        exact (mul_eq_zero.mp hterm).resolve_right
          (neg_pos.mpr (lt_of_not_ge (Finset.mem_filter.mp hv).2)).ne'
      have hsum_Vp : ∑ u ∈ Vp, w u = 1 := by
        have h0 : ∑ v ∈ Vn, w v = 0 := Finset.sum_eq_zero hvn0
        linarith
      have hx_Vp : ∑ u ∈ Vp, w u • u = x := by
        have h0 : ∑ v ∈ Vn, w v • v = 0 := Finset.sum_eq_zero fun v hv ↦ by simp [hvn0 v hv]
        rw [← hsplit_x, h0, add_zero]
      exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left)
        (Finset.mem_convexHull'.mpr ⟨w, fun u hu ↦ hw0 u (Finset.mem_filter.mp hu).1,
          hsum_Vp, hx_Vp⟩)
    · let ι := {u // u ∈ Vp} ⊕ ({u // u ∈ Vp} × {v // v ∈ Vn})
      let c : ι → ℝ := Sum.elim (fun u ↦ w u.val * (1 - B / A))
        (fun p ↦ w p.1.val * w p.2.val * (φ p.1.val - φ p.2.val) / A)
      let f : ι → E := Sum.elim (fun u ↦ u.val) (fun p ↦ cross (p.1.val, p.2.val))
      have hc_nn : ∀ i : ι, 0 ≤ c i := by
        rintro (u | ⟨u, v⟩)
        · exact mul_nonneg (hw0 u.val (Finset.mem_filter.mp u.property).1)
            (sub_nonneg.mpr ((div_le_one hApos).mpr hBA))
        · have huφ := (Finset.mem_filter.mp u.property).2
          have hvφ := lt_of_not_ge (Finset.mem_filter.mp v.property).2
          exact div_nonneg (mul_nonneg (mul_nonneg (hw0 u.val (Finset.mem_filter.mp u.property).1)
            (hw0 v.val (Finset.mem_filter.mp v.property).1)) (by linarith)) hApos.le
      have hf_mem : ∀ i : ι, f i ∈ (V' : Set E) := by
        rintro (u | ⟨u, v⟩)
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _ u.property)
        · exact Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image_of_mem cross (Finset.mem_product.mpr ⟨u.property, v.property⟩)))
      have hA_att : ∑ u : {u // u ∈ Vp}, w u.val * φ u.val = A := by
        rw [Finset.univ_eq_attach, Finset.sum_attach Vp (fun u ↦ w u * φ u)]
      have hB_att : ∑ v : {v // v ∈ Vn}, w v.val * (-φ v.val) = B := by
        rw [Finset.univ_eq_attach, Finset.sum_attach Vn (fun v ↦ w v * (-φ v))]
      have hc_sum : ∑ i : ι, c i = 1 := by
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [c, Sum.elim_inl, Sum.elim_inr]
        have h1 : ∑ u : {u // u ∈ Vp}, w u.val * (1 - B / A) = (∑ u ∈ Vp, w u) * (1 - B / A) := by
          rw [← Finset.sum_mul, Finset.univ_eq_attach, Finset.sum_attach Vp w]
        have h2 : (∑ u : {u // u ∈ Vp}, ∑ v : {v // v ∈ Vn},
            w u.val * w v.val * (φ u.val - φ v.val) / A) =
            (A * (∑ v ∈ Vn, w v) + (∑ u ∈ Vp, w u) * B) / A := by
          have hterm : ∀ (u : {u // u ∈ Vp}) (v : {v // v ∈ Vn}),
              w u.val * w v.val * (φ u.val - φ v.val) / A =
              ((w u.val * φ u.val) * w v.val + w u.val * (w v.val * (-φ v.val))) / A :=
                fun _ _ ↦ by ring
          simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, hA_att, hB_att, Finset.univ_eq_attach, Finset.sum_attach Vp w,
            Finset.sum_attach Vn w]
        rw [h1, h2]
        field_simp [hApos.ne']
        linear_combination A * hsplit_w
      have hcomb : ∑ i : ι, c i • f i = x := by
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [c, f, Sum.elim_inl, Sum.elim_inr]
        have hcross : ∀ (u : {u // u ∈ Vp}) (v : {v // v ∈ Vn}),
            (w u.val * w v.val * (φ u.val - φ v.val) / A) • cross (u.val, v.val) =
            (w u.val * (w v.val * (-φ v.val)) / A) • u.val +
              ((w u.val * φ u.val / A) * w v.val) • v.val := fun u v ↦ by
          have huφ := (Finset.mem_filter.mp u.property).2
          have hvφ := lt_of_not_ge (Finset.mem_filter.mp v.property).2
          have hden : φ u.val - φ v.val ≠ 0 := by linarith
          dsimp [cross]
          rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul]
          congr 1
          · congr 1
            field_simp [hden, hApos.ne']
            ring
          · congr 1
            field_simp [hden, hApos.ne']
        simp_rw [hcross, Finset.sum_add_distrib, ← Finset.sum_smul]
        have hVp_eq : (∑ u : {u // u ∈ Vp}, (w u.val * (1 - B / A)) • u.val) +
            (∑ u : {u // u ∈ Vp}, (∑ v : {v // v ∈ Vn},
              w u.val * (w v.val * (-φ v.val)) / A) • u.val) =
            ∑ u ∈ Vp, w u • u := by
          rw [← Finset.sum_add_distrib]
          have hterm : ∀ u : {u // u ∈ Vp},
              (w u.val * (1 - B / A)) • u.val +
                (∑ v : {v // v ∈ Vn}, w u.val * (w v.val * (-φ v.val)) / A) • u.val =
              w u.val • u.val := fun u ↦ by
            rw [← add_smul]
            congr 1
            have hsum_v : (∑ v : {v // v ∈ Vn}, w u.val * (w v.val * (-φ v.val)) / A) =
                w u.val * B / A := by
              simp_rw [← Finset.sum_div, ← Finset.mul_sum, hB_att]
            rw [hsum_v]
            field_simp [hApos.ne']
            ring
          simp_rw [hterm, Finset.univ_eq_attach]
          exact Finset.sum_attach Vp (fun u ↦ w u • u)
        have hVn_eq : (∑ u : {u // u ∈ Vp}, ∑ v : {v // v ∈ Vn},
            ((w u.val * φ u.val / A) * w v.val) • v.val) = ∑ v ∈ Vn, w v • v := by
          rw [Finset.sum_comm]
          have hterm : ∀ v : {v // v ∈ Vn},
              (∑ u : {u // u ∈ Vp},
                ((w u.val * φ u.val / A) * w v.val) • v.val) = w v.val • v.val :=
                fun v ↦ by
            rw [← Finset.sum_smul]
            congr 1
            have hsum_u : (∑ u : {u // u ∈ Vp}, (w u.val * φ u.val / A) * w v.val) =
                (A / A) * w v.val := by
              simp_rw [← Finset.sum_mul, ← Finset.sum_div, hA_att]
            rw [hsum_u, div_self hApos.ne', one_mul]
          simp_rw [hterm, Finset.univ_eq_attach]
          exact Finset.sum_attach Vn (fun v ↦ w v • v)
        rw [← add_assoc, hVp_eq, hVn_eq, hsplit_x]
      rw [← hcomb]
      exact (convex_convexHull ℝ (V' : Set E)).sum_mem
        (fun i _ ↦ hc_nn i) hc_sum (fun i _ ↦ subset_convexHull ℝ _ (hf_mem i))

/-- Intersecting a convex polytope in a real vector space with a closed affine half-space
`{x | φ x ≤ 0}` produces a convex polytope. -/
theorem IsPolytope.inter_affine_nonpos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex.IsPolytope C) (φ : E →ᵃ[ℝ] ℝ) :
    Convex.IsPolytope (C ∩ {x | φ x ≤ 0}) := by
  have h : {x : E | φ x ≤ 0} = {x : E | 0 ≤ (-φ) x} := by ext x; simp
  rw [h]
  exact hC.inter_affine_nonneg (-φ)

/-- Intersecting a planar convex polytope with `orientedHalfPlanePos P θ` produces a planar
convex polytope. -/
theorem IsPolytope.inter_orientedHalfPlanePos {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex.IsPolytope C) (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Convex.IsPolytope (C ∩ orientedHalfPlanePos P θ) := by
  have h : orientedHalfPlanePos P θ =
      {x | mkAffine (Real.sin θ) (-Real.cos θ)
        (Real.cos θ * P 1 - Real.sin θ * P 0) x ≤ 0} := by
    ext x; simp [inner_sub_orientedNormal]
  rw [h]
  exact hC.inter_affine_nonpos _

/-- Intersecting a planar convex polytope with `orientedHalfPlaneNeg P θ` produces a planar
convex polytope. -/
theorem IsPolytope.inter_orientedHalfPlaneNeg {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex.IsPolytope C) (P : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Convex.IsPolytope (C ∩ orientedHalfPlaneNeg P θ) := by
  have h : orientedHalfPlaneNeg P θ =
      {x | 0 ≤ mkAffine (Real.sin θ) (-Real.cos θ)
        (Real.cos θ * P 1 - Real.sin θ * P 0) x} := by
    ext x; simp [inner_sub_orientedNormal]
  rw [h]
  exact hC.inter_affine_nonneg _

end PolytopeSlicing

end Convex

namespace EuclideanGeometry

/-! ### Section 3: Continuous Angular Bisection and Parallel Slab Equipartition -/

section BisectionAndSlabs

private lemma continuous_volumeReal_inter_mkAffine_nonpos
    {C : Set E2} (hC_bdd : Bornology.IsBounded C)
    (hC_meas : NullMeasurableSet C MeasureTheory.volume)
    {a b c : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hne : ∀ t, a t ≠ 0 ∨ b t ≠ 0 ∨ c t ≠ 0) :
    Continuous
      (fun t ↦ MeasureTheory.volume.real (C ∩ {x : E2 | mkAffine (a t) (b t) (c t) x ≤ 0})) := by
  obtain ⟨C₀, hC₀_meas, hC_ae⟩ := hC_meas
  obtain ⟨R, hCR⟩ := hC_bdd.subset_closedBall 0
  have hC_lt_top : MeasureTheory.volume C < ⊤ :=
    lt_of_le_of_lt (measure_mono hCR) (isCompact_closedBall (0 : E2) R).measure_lt_top
  have hC₀_lt_top : MeasureTheory.volume C₀ < ⊤ := by rwa [← measure_congr hC_ae]
  let H : ℝ → Set E2 := fun t ↦ {x : E2 | mkAffine (a t) (b t) (c t) x ≤ 0}
  have hH_meas : ∀ t, MeasurableSet (H t) := fun t ↦
    (isClosed_le (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).add
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))).add continuous_const)
      continuous_const).measurableSet
  have hf_eq : ∀ t, MeasureTheory.volume.real (C ∩ H t) =
      ∫ x, (C₀ ∩ H t).indicator (1 : E2 → ℝ) x := fun t ↦ by
    rw [integral_indicator_one (hC₀_meas.inter (hH_meas t))]
    exact measureReal_congr (hC_ae.inter EventuallyEqSet.rfl)
  rw [show (fun t ↦ MeasureTheory.volume.real (C ∩ {x : E2 | mkAffine (a t) (b t) (c t) x ≤ 0})) =
      fun t ↦ ∫ x, (C₀ ∩ H t).indicator (1 : E2 → ℝ) x from funext hf_eq]
  rw [continuous_iff_continuousAt]
  intro t₀
  let bound : E2 → ℝ := C₀.indicator (1 : E2 → ℝ)
  have hbound_int : Integrable bound MeasureTheory.volume :=
    (integrable_indicator_iff hC₀_meas).mpr (integrableOn_const hC₀_lt_top.ne)
  have hnull : MeasureTheory.volume {x : E2 | mkAffine (a t₀) (b t₀) (c t₀) x = 0} = 0 :=
    volume_mkAffine_eq_zero (hne t₀)
  refine tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun t ↦
      (measurable_const.indicator (hC₀_meas.inter (hH_meas t))).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ ?_) hbound_int ?_
  · by_cases hx : x ∈ C₀ ∩ H t
    · simp [bound, hx, hx.1]
    · simp only [bound, indicator_of_notMem hx, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    simp only [mem_compl_iff, Set.mem_ofPred_eq] at hx
    have hcont_g : Continuous (fun t ↦ mkAffine (a t) (b t) (c t) x) :=
      ((ha.mul continuous_const).add (hb.mul continuous_const)).add hc
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hxH0 : x ∈ H t₀ := hlt.le
      have hev : ∀ᶠ t in 𝓝 t₀, x ∈ H t :=
        (hcont_g.tendsto t₀).eventually (Iio_mem_nhds hlt) |>.mono fun _ ht ↦ ht.le
      refine tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ?_)
      by_cases hxC : x ∈ C₀ <;> simp [hxC, ht, hxH0]
    · have hxH0 : x ∉ H t₀ := not_le.mpr hgt
      have hev : ∀ᶠ t in 𝓝 t₀, x ∉ H t :=
        (hcont_g.tendsto t₀).eventually (Ioi_mem_nhds hgt) |>.mono fun _ ht ↦ not_le.mpr ht
      refine tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ?_)
      simp [ht, hxH0]

/-- **Planar Angular Bisection Theorem**: for any bounded null-measurable set `C ⊆ ℝ²` and any
point `P ∈ ℝ²`, there exists `θ ∈ [0, π]` whose closed positive and negative half-planes through
`P` each capture half of the Lebesgue area of `C`. -/
theorem exists_orientedHalfPlane_bisect_volumeReal
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC_bdd : Bornology.IsBounded C)
    (hC_meas : MeasureTheory.NullMeasurableSet C MeasureTheory.volume)
    (P : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ ∈ Set.Icc 0 Real.pi,
      MeasureTheory.volume.real (C ∩ orientedHalfPlanePos P θ) =
        MeasureTheory.volume.real C / 2 ∧
      MeasureTheory.volume.real (C ∩ orientedHalfPlaneNeg P θ) =
        MeasureTheory.volume.real C / 2 := by
  obtain ⟨R, hCR⟩ := hC_bdd.subset_closedBall 0
  have hC_ne_top : MeasureTheory.volume C ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hCR) (isCompact_closedBall (0 : E2) R).measure_lt_top).ne
  let f : ℝ → ℝ := fun θ ↦ MeasureTheory.volume.real (C ∩ orientedHalfPlanePos P θ)
  have hf_eq : f = fun θ ↦ MeasureTheory.volume.real
      (C ∩ {x : E2 | mkAffine (Real.sin θ) (-Real.cos θ)
        (Real.cos θ * P 1 - Real.sin θ * P 0) x ≤ 0}) := by
    ext θ
    exact congrArg (fun S : Set E2 ↦ MeasureTheory.volume.real (C ∩ S))
      (by ext x; simp [inner_sub_orientedNormal])
  have hf_cont : Continuous f := by
    rw [hf_eq]
    refine continuous_volumeReal_inter_mkAffine_nonpos hC_bdd hC_meas
      Real.continuous_sin Real.continuous_cos.neg
      ((Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const))
      fun θ ↦ ?_
    by_contra h0
    push Not at h0
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [h0.1, neg_eq_zero.mp h0.2.1] at h1
    norm_num at h1
  have hsum : ∀ θ : ℝ,
      f θ + MeasureTheory.volume.real (C ∩ orientedHalfPlaneNeg P θ) =
        MeasureTheory.volume.real C := fun θ ↦ by
    have hunion : (C ∩ orientedHalfPlanePos P θ) ∪ (C ∩ orientedHalfPlaneNeg P θ) = C := by
      rw [← Set.inter_union_distrib_left, orientedHalfPlanePos_union_neg, Set.inter_univ]
    have hinter_sub : (C ∩ orientedHalfPlanePos P θ) ∩ (C ∩ orientedHalfPlaneNeg P θ) ⊆
        orientedHalfPlanePos P θ ∩ orientedHalfPlaneNeg P θ := fun x hx ↦ ⟨hx.1.2, hx.2.2⟩
    have hinter_null : MeasureTheory.volume
        ((C ∩ orientedHalfPlanePos P θ) ∩ (C ∩ orientedHalfPlaneNeg P θ)) = 0 :=
      measure_mono_null hinter_sub (volume_orientedHalfPlanePos_inter_neg P θ)
    have hinter_real : MeasureTheory.volume.real
        ((C ∩ orientedHalfPlanePos P θ) ∩ (C ∩ orientedHalfPlaneNeg P θ)) = 0 := by
      simp [Measure.real, hinter_null]
    have hadd := measureReal_union_add_inter₀
      (hC_meas.inter (measurableSet_orientedHalfPlaneNeg P θ).nullMeasurableSet)
      (measure_ne_top_of_subset (Set.inter_subset_left : C ∩ orientedHalfPlanePos P θ ⊆ C)
        hC_ne_top)
      (measure_ne_top_of_subset (Set.inter_subset_left : C ∩ orientedHalfPlaneNeg P θ ⊆ C)
        hC_ne_top)
    rw [hunion, hinter_real, add_zero] at hadd
    dsimp [f]
    linarith
  have hpi : f Real.pi = MeasureTheory.volume.real C - f 0 := by
    have h0 := hsum 0
    have hpos_pi : orientedHalfPlanePos P Real.pi = orientedHalfPlaneNeg P 0 := by
      simpa using orientedHalfPlanePos_add_pi P 0
    dsimp [f] at h0 ⊢
    rw [hpos_pi]
    linarith
  have hex : ∃ θ ∈ Set.Icc 0 Real.pi, f θ = MeasureTheory.volume.real C / 2 := by
    rcases le_total (f 0) (MeasureTheory.volume.real C / 2) with hle | hge
    · exact intermediate_value_Icc Real.pi_pos.le hf_cont.continuousOn ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hf_cont.continuousOn ⟨by linarith, hge⟩
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := hex
  exact ⟨θ, hθ_mem, hθ_eq, by linarith [hsum θ]⟩

/-- **Planar Polytope Bisection Theorem**: any planar convex polytope `C` and point `P ∈ C` admit
two planar convex polytopes `C₁, C₂ ⊆ C` containing `P` whose union is `C` and whose Lebesgue
areas each equal half the area of `C`. -/
theorem exists_planarPolytope_halfPlane_bisect {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex.IsPolytope C) {P : EuclideanSpace ℝ (Fin 2)} (hP : P ∈ C) :
    ∃ C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2)),
      Convex.IsPolytope C₁ ∧ Convex.IsPolytope C₂ ∧
      C₁ ⊆ C ∧ C₂ ⊆ C ∧ P ∈ C₁ ∧ P ∈ C₂ ∧ C = C₁ ∪ C₂ ∧
      MeasureTheory.volume.real C₁ = MeasureTheory.volume.real C / 2 ∧
      MeasureTheory.volume.real C₂ = MeasureTheory.volume.real C / 2 := by
  obtain ⟨θ, -, hpos_vol, hneg_vol⟩ :=
    exists_orientedHalfPlane_bisect_volumeReal hC.isBounded
      (hC.convex.nullMeasurableSet MeasureTheory.volume) P
  refine ⟨C ∩ orientedHalfPlanePos P θ, C ∩ orientedHalfPlaneNeg P θ,
    hC.inter_orientedHalfPlanePos P θ, hC.inter_orientedHalfPlaneNeg P θ,
    Set.inter_subset_left, Set.inter_subset_left,
    ⟨hP, self_mem_orientedHalfPlanePos P θ⟩, ⟨hP, self_mem_orientedHalfPlaneNeg P θ⟩,
    ?_, hpos_vol, hneg_vol⟩
  rw [← Set.inter_union_distrib_left, orientedHalfPlanePos_union_neg, Set.inter_univ]

private lemma exists_monotone_partition_points {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) (ha : g a = 0) (hb : g b = 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ t : Fin (m + 1) → ℝ,
      t 0 = a ∧ t (Fin.last m) = b ∧
      (∀ j : Fin m, t j.castSucc ≤ t j.succ) ∧
      (∀ k : Fin (m + 1), g (t k) = (k.val : ℝ) / m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hstep : ∀ n : ℕ, n ≤ m →
      ∃ t : Fin (n + 1) → ℝ,
        t 0 = a ∧ t (Fin.last n) ≤ b ∧
        (∀ j : Fin n, t j.castSucc ≤ t j.succ) ∧
        (∀ k : Fin (n + 1), g (t k) = (k.val : ℝ) / m) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun _ ↦ a, rfl, hab, fun j ↦ Fin.elim0 j, fun k ↦ by
        obtain rfl : k = 0 := Fin.eq_zero k
        simp [ha]⟩
    | succ n ih =>
      intro hnm
      obtain ⟨t₀, ht₀_zero, ht₀_last, ht₀_mono, ht₀_val⟩ := ih (Nat.le_of_succ_le hnm)
      set x₀ : ℝ := t₀ (Fin.last n)
      have hx₀_val : g x₀ = (n : ℝ) / m := by simpa [x₀] using ht₀_val (Fin.last n)
      have hle1 : (n : ℝ) / m ≤ ((n + 1 : ℕ) : ℝ) / m := by
        gcongr; exact_mod_cast Nat.le_succ n
      have hle2 : ((n + 1 : ℕ) : ℝ) / m ≤ 1 := by
        rw [div_le_one hm_pos]; exact_mod_cast hnm
      obtain ⟨x₁, hx₁_mem, hx₁_val⟩ :=
        intermediate_value_Icc ht₀_last hg.continuousOn ⟨hx₀_val ▸ hle1, hb ▸ hle2⟩
      refine ⟨Fin.snoc t₀ x₁, ?_, ?_, ?_, ?_⟩
      · simpa using ht₀_zero
      · simpa using hx₁_mem.2
      · intro j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simpa [Fin.snoc_last, x₀] using hx₁_mem.1
        · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact ht₀_mono j'
      · intro k
        refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · simpa using hx₁_val
        · simpa using ht₀_val k'
  obtain ⟨t₀, ht₀_zero, ht₀_last, ht₀_mono, ht₀_val⟩ := hstep m le_rfl
  refine ⟨Function.update t₀ (Fin.last m) b, ?_, ?_, ?_, ?_⟩
  · have hne : (0 : Fin (m + 1)) ≠ Fin.last m := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    simp [Function.update, hne, ht₀_zero]
  · simp
  · intro j
    have hj1 : j.castSucc ≠ Fin.last m :=
      ne_of_lt (lt_of_lt_of_le j.castSucc_lt_succ (Fin.le_last _))
    rw [Function.update_of_ne hj1]
    by_cases hj : j.succ = Fin.last m
    · rw [hj, Function.update_self]
      exact (ht₀_mono j).trans (hj ▸ ht₀_last)
    · rw [Function.update_of_ne hj]
      exact ht₀_mono j
  · intro k
    by_cases hk : k = Fin.last m
    · subst hk; simp [hb, div_self hm_pos.ne']
    · simp [Function.update, hk, ht₀_val k]

private lemma exists_fin_mem_Icc_of_monotone :
    ∀ {m : ℕ} (_ : 1 ≤ m) (t : Fin (m + 1) → ℝ),
      (∀ j : Fin m, t j.castSucc ≤ t j.succ) →
      ∀ x : ℝ, t 0 ≤ x → x ≤ t (Fin.last m) →
      ∃ j : Fin m, t j.castSucc ≤ x ∧ x ≤ t j.succ
  | 0, hm, _, _, _, _, _ => absurd hm (by omega)
  | 1, _, t, _, x, hx0, hx1 => ⟨0, hx0, hx1⟩
  | k + 2, _, t, hmono, x, hx0, hx1 => by
    rcases le_total x (t (Fin.last (k + 1)).castSucc) with hle | hge
    · obtain ⟨j, hj1, hj2⟩ := exists_fin_mem_Icc_of_monotone (m := k + 1) (by omega)
        (t ∘ Fin.castSucc) (fun j ↦ hmono j.castSucc) x hx0 hle
      exact ⟨j.castSucc, hj1, hj2⟩
    · exact ⟨Fin.last (k + 1), hge, by simpa using hx1⟩

/-- **Parallel Slab Equipartition Theorem**: any bounded convex set `C ⊆ ℝ²` of Lebesgue area `1`
can be partitioned into `m ≥ 1` convex parallel slabs `S j ⊆ C` (`j : Fin m`), each of Lebesgue
area `m⁻¹`, whose union equals `C`. -/
theorem exists_convex_slab_partition
    {m : ℕ} (hm : 1 ≤ m) {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC_bdd : Bornology.IsBounded C) (hC_conv : Convex ℝ C)
    (hC_vol : MeasureTheory.volume.real C = 1) :
    ∃ S : Fin m → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ j : Fin m, Convex ℝ (S j)) ∧
      (∀ j : Fin m, S j ⊆ C) ∧
      (∀ j : Fin m, MeasureTheory.volume.real (S j) = (m : ℝ)⁻¹) ∧
      ⋃ j : Fin m, S j = C := by
  have hC_meas : NullMeasurableSet C MeasureTheory.volume :=
    hC_conv.nullMeasurableSet MeasureTheory.volume
  obtain ⟨R, hCR⟩ := hC_bdd.subset_closedBall 0
  let R₁ : ℝ := max R 0
  have hCR₁ : ∀ p ∈ C, -R₁ ≤ p 0 ∧ p 0 ≤ R₁ := fun p hp ↦
    abs_le.mp ((PiLp.norm_apply_le p 0).trans
      ((mem_closedBall_zero_iff.mp (hCR hp)).trans (le_max_left R 0)))
  have hC_ne_top : MeasureTheory.volume C ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hCR) (isCompact_closedBall (0 : E2) R).measure_lt_top).ne
  let g : ℝ → ℝ := fun t ↦ MeasureTheory.volume.real (C ∩ {p : E2 | p 0 ≤ t})
  have hg_eq : g = fun t ↦ MeasureTheory.volume.real (C ∩ {p : E2 | mkAffine 1 0 (-t) p ≤ 0}) := by
    ext t
    refine congrArg (fun S : Set E2 ↦ MeasureTheory.volume.real (C ∩ S)) (by
      ext p; simp only [Set.mem_ofPred_eq, mkAffine_apply]; constructor <;> intro h <;> linarith)
  have hg_cont : Continuous g := by
    rw [hg_eq]
    exact continuous_volumeReal_inter_mkAffine_nonpos hC_bdd hC_meas
      continuous_const continuous_const continuous_neg (fun _ ↦ Or.inl one_ne_zero)
  let a : ℝ := -(R₁ + 1)
  let b : ℝ := R₁
  have ha : g a = 0 := by
    have hempty : C ∩ {p : E2 | p 0 ≤ a} = ∅ := by
      ext p
      simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hp; linarith [(hCR₁ p hp).1]
    simp [g, hempty]
  have hb : g b = 1 := by
    have huniv : C ∩ {p : E2 | p 0 ≤ b} = C := by
      ext p; simp only [mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hp; exact (hCR₁ p hp).2
    simp [g, huniv, hC_vol]
  obtain ⟨t, ht0, htm, ht_mono, ht_val⟩ :=
    exists_monotone_partition_points hg_cont (by dsimp [a, b]; linarith [le_max_right R 0]) ha hb hm
  let S : Fin m → Set E2 := fun j ↦ C ∩ {p : E2 | t j.castSucc ≤ p 0 ∧ p 0 ≤ t j.succ}
  refine ⟨S, ?_, fun _ ↦ Set.inter_subset_left, ?_, ?_⟩
  · intro j
    have hslab : {p : E2 | t j.castSucc ≤ p 0 ∧ p 0 ≤ t j.succ} =
        {p : E2 | 0 ≤ mkAffine 1 0 (-t j.castSucc) p} ∩
          {p : E2 | mkAffine 1 0 (-t j.succ) p ≤ 0} := by
      ext p; simp only [mem_inter_iff, Set.mem_ofPred_eq, mkAffine_apply]
      constructor <;> intro hp <;> exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    dsimp [S]
    rw [hslab]
    exact hC_conv.inter ((convex_setOf_affine_nonneg _).inter (convex_setOf_affine_nonpos _))
  · intro j
    let A : Set E2 := C ∩ {p : E2 | p 0 ≤ t j.succ}
    let B : Set E2 := C ∩ {p : E2 | p 0 ≤ t j.castSucc}
    have hB_sub_A : B ⊆ A := fun p ⟨hpC, hp0⟩ ↦ ⟨hpC, hp0.trans (ht_mono j)⟩
    have hB_meas : NullMeasurableSet B MeasureTheory.volume :=
      hC_meas.inter (isClosed_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)
        continuous_const).measurableSet.nullMeasurableSet
    have hAB_sub : A \ B ⊆ S j := by
      rintro p ⟨⟨hpC, hp_hi⟩, hp_not_lo⟩
      simp only [B, mem_inter_iff, Set.mem_ofPred_eq, not_and, not_le] at hp_not_lo
      exact ⟨hpC, (hp_not_lo hpC).le, hp_hi⟩
    have hS_sdiff : S j \ (A \ B) ⊆ {p : E2 | mkAffine 1 0 (-t j.castSucc) p = 0} := by
      rintro p ⟨⟨hpC, hp_lo, hp_hi⟩, hp_not_AB⟩
      simp only [A, B, Set.mem_sdiff, mem_inter_iff, Set.mem_ofPred_eq, not_and, not_le]
        at hp_not_AB
      have hp_le : p 0 ≤ t j.castSucc := by
        by_contra hlt
        exact hp_not_AB ⟨hpC, hp_hi⟩ (fun _ ↦ not_le.mp hlt)
      simp only [Set.mem_ofPred_eq, mkAffine_apply]; linarith
    have hnull_diff : MeasureTheory.volume.real (S j \ (A \ B)) = 0 := by
      simp [Measure.real, measure_mono_null hS_sdiff (volume_mkAffine_eq_zero (Or.inl one_ne_zero))]
    have hS_eq_AB : MeasureTheory.volume.real (S j) = MeasureTheory.volume.real (A \ B) :=
      (measureReal_eq_measureReal_of_null_sdiff hAB_sub hnull_diff
        (measure_ne_top_of_subset (Set.sdiff_subset.trans Set.inter_subset_left) hC_ne_top)).symm
    have hadd := measureReal_union_add_inter₀ (s := A \ B) hB_meas
      (measure_ne_top_of_subset (Set.sdiff_subset.trans Set.inter_subset_left) hC_ne_top)
      (measure_ne_top_of_subset Set.inter_subset_left hC_ne_top)
    rw [Set.sdiff_union_of_subset hB_sub_A, Set.sdiff_inter_self, measureReal_empty, add_zero]
      at hadd
    have hAB_val : MeasureTheory.volume.real (A \ B) = g (t j.succ) - g (t j.castSucc) := by
      change MeasureTheory.volume.real (A \ B) =
        MeasureTheory.volume.real A - MeasureTheory.volume.real B
      linarith
    rw [hS_eq_AB, hAB_val, ht_val j.succ, ht_val j.castSucc]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  · ext p
    simp only [mem_iUnion, S, mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hpC, _⟩ ↦ hpC, fun hpC ↦ ?_⟩
    have hp_lo : t 0 ≤ p 0 := by rw [ht0]; dsimp [a]; linarith [(hCR₁ p hpC).1]
    have hp_hi : p 0 ≤ t (Fin.last m) := by rw [htm]; exact (hCR₁ p hpC).2
    obtain ⟨j, hj1, hj2⟩ := exists_fin_mem_Icc_of_monotone hm t ht_mono (p 0) hp_lo hp_hi
    exact ⟨j, hpC, hj1, hj2⟩

end BisectionAndSlabs

end EuclideanGeometry
