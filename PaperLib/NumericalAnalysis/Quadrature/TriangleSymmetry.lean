module

public import PaperLib.Geometry.Euclidean.SimplexMetric
public import PaperLib.NumericalAnalysis.SimplexSpline.Bivariate
public import PaperLib.NumericalAnalysis.SimplexSpline.SmoothingCofactor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Integral.FullSimplex
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Symmetric Triangle Quadrature Rules and Classical Hammer--Stroud Formulas

This module develops $S_3$-symmetric quadrature rules on arbitrary planar affine triangles
$T$ in `EuclideanSpace ℝ (Fin 2)`:

1. **Barycentric point map and $S_3$ affine symmetries**:
   `Quadrature.triPoint` and `Quadrature.triPermEquiv` (the unique affine self-equivalence of
   $\mathbb{R}^2$ permuting the vertices of $T$ by $\sigma \in \mathfrak{S}_3$), with group
   action laws, unit Jacobian $|\det| = 1$, closed/open simplex invariance, and
   $\mathfrak{S}_3$-invariance of set integrals over `T.closedSimplex`.
2. **General $n$-node triangle quadrature rules**:
   `Quadrature.TriangleQuadRule`, area-scaled evaluation `Quadrature.TriangleQuadRule.eval`,
   linearity (`evalLinear`), polynomial/subspace exactness `Quadrature.TriangleQuadRule.IsExactOn`
   with linear-combination closure, and $\mathfrak{S}_3$ symmetry
   `Quadrature.TriangleQuadRule.IsSymmetric`.
3. **Orbit-decomposed symmetric quadrature rules of type $[n_0, n_1, n_2]$**:
   barycenter `Quadrature.type0Point`, 3-point median orbits `Quadrature.type1Orbit`, 6-point
   general orbits `Quadrature.type2Orbit`, orbit injectivity and $\mathfrak{S}_3$-invariance,
   `Quadrature.SymOrbitQuadRule`, and its coercion `toTriangleQuadRule` with
   `n₀ + 3 * n₁ + 6 * n₂` nodes and automatic $\mathfrak{S}_3$ symmetry.
4. **Exact simplex monomial integration and Hammer--Stroud rules**:
   exact pullback formula `Quadrature.setIntegral_closedSimplex_eq_two_triArea_mul`, exact
   monomial integral `Quadrature.setIntegral_fullSimplex2_monomial`, and the classical
   Hammer--Stroud (1956) 3-node quadratic rule (`Quadrature.hammerStroudQuadratic`, exact on
   `SimplexSpline.polyFun2 2`, sharp at degree $3$) and 4-node cubic rule
   (`Quadrature.hammerStroudCubic`, exact on `SimplexSpline.polyFun2 3`).

## Main declarations

- `Quadrature.triPoint`, `Quadrature.triPoint_mem_closedSimplex`,
  `Quadrature.triPoint_mem_openSimplex`.
- `Quadrature.triPermEquiv`, `Quadrature.triPermEquiv_points`, `Quadrature.triPermEquiv_triPoint`,
  `Quadrature.triPermEquiv_one`, `Quadrature.triPermEquiv_mul`, `Quadrature.triPermEquiv_symm`,
  `Quadrature.abs_det_triPermEquiv`, `Quadrature.triPermEquiv_image_closedSimplex`,
  `Quadrature.triPermEquiv_image_openSimplex`, `Quadrature.setIntegral_comp_triPermEquiv`.
- `Quadrature.TriangleQuadRule`, `Quadrature.TriangleQuadRule.eval`,
  `Quadrature.TriangleQuadRule.evalLinear`, `Quadrature.TriangleQuadRule.IsExactOn`,
  `Quadrature.TriangleQuadRule.IsSymmetric`, `Quadrature.TriangleQuadRule.isSymmetric_of_node_perm`.
- `Quadrature.type0Point`, `Quadrature.type1Orbit`, `Quadrature.type2Orbit`,
  `Quadrature.type1Orbit_injective`, `Quadrature.type2Orbit_injective`,
  `Quadrature.SymOrbitQuadRule`, `Quadrature.SymOrbitQuadRule.eval`,
  `Quadrature.SymOrbitQuadRule.toTriangleQuadRule`,
  `Quadrature.SymOrbitQuadRule.toTriangleQuadRule_isSymmetric`,
  `Quadrature.SymOrbitQuadRule.eval_comp_triPermEquiv`.
- `Quadrature.setIntegral_closedSimplex_eq_two_triArea_mul`,
  `Quadrature.setIntegral_fullSimplex2_monomial`, `Quadrature.hammerStroudQuadratic`,
  `Quadrature.hammerStroudQuadratic_isExactOn_polyFun2`,
  `Quadrature.hammerStroudQuadratic_not_isExactOn_polyFun2_three`,
  `Quadrature.hammerStroudCubic`, `Quadrature.hammerStroudCubic_isExactOn_polyFun2`.

## References

* Salah Eddargani, Carla Manni, Hendrik Speleers, *Quadrature rules for splines of high
  smoothness on uniformly refined triangles*, arXiv:2412.06678 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory Set WithLp
open scoped Topology

namespace Quadrature

/-! ### 1. Barycentric Point Map and $S_3$ Affine Symmetries of a Planar Triangle -/

section TriangleSymmetry

variable (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))

/-- Barycentric linear combination $\sum_{i=0}^2 \alpha_i T_i$ of the vertices of a planar
triangle `T`. -/
noncomputable def triPoint (α : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin 3, α i • T.points i

/-- Definitional unfolding of `Quadrature.triPoint`. -/
theorem triPoint_def (α : Fin 3 → ℝ) :
    triPoint T α = ∑ i : Fin 3, α i • T.points i := rfl

/-- Evaluating `triPoint` at the $i$-th standard basis indicator recovers vertex `T.points i`. -/
@[simp, grind =]
theorem triPoint_single_one (i : Fin 3) :
    triPoint T (Pi.single i 1) = T.points i := by
  rw [triPoint_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

/-- `triPoint T` is injective on affine weight tuples summing to `1`. -/
theorem triPoint_injective {α β : Fin 3 → ℝ} (hα : ∑ i, α i = 1) (hβ : ∑ i, β i = 1)
    (h : triPoint T α = triPoint T β) : α = β :=
  T.barycentric_coords_injective hα hβ h

/-- A barycentric combination with nonnegative weights summing to `1` lies in `T.closedSimplex`. -/
theorem triPoint_mem_closedSimplex {α : Fin 3 → ℝ} (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) :
    triPoint T α ∈ T.closedSimplex :=
  T.mem_closedSimplex_iff.mpr ⟨α, hα0, hα1, rfl⟩

/-- A barycentric combination with strictly positive weights summing to `1` lies in
`T.openSimplex`. -/
theorem triPoint_mem_openSimplex {α : Fin 3 → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∑ i, α i = 1) :
    triPoint T α ∈ T.openSimplex := by
  rw [T.mem_openSimplex_iff]
  let u : EuclideanSpace ℝ (Fin 2) := toLp 2 (fun i : Fin 2 ↦ α i.succ)
  refine ⟨u, fun i ↦ hα0 i.succ, ?_, ?_⟩
  · rw [Fin.sum_univ_succ] at hα1
    have hu : ∑ i : Fin 2, u i = ∑ i : Fin 2, α i.succ := rfl
    linarith [hα0 0]
  · rw [T.coordMap_eq_sum_coordBarycentric, triPoint_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases i using Fin.cases with
    | zero =>
      rw [Affine.Simplex.coordBarycentric_zero]
      rw [Fin.sum_univ_succ] at hα1
      have hu : ∑ j : Fin 2, u j = ∑ j : Fin 2, α j.succ := rfl
      congr 1; linarith
    | succ j => rfl

/-- `triPoint T α` expressed via the canonical affine coordinate map `T.coordMap` whenever
`∑ i, α i = 1`. -/
theorem triPoint_eq_coordMap {α : Fin 3 → ℝ} (hα : ∑ i, α i = 1) :
    triPoint T α = T.coordMap (toLp 2 (fun i : Fin 2 ↦ α i.succ)) := by
  rw [T.coordMap_eq_sum_coordBarycentric, triPoint_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases i using Fin.cases with
  | zero =>
    rw [Affine.Simplex.coordBarycentric_zero]
    rw [Fin.sum_univ_succ] at hα
    have hu : ∑ j : Fin 2, (toLp 2 (fun k : Fin 2 ↦ α k.succ) : EuclideanSpace ℝ (Fin 2)) j =
        ∑ j : Fin 2, α j.succ := rfl
    congr 1; linarith
  | succ j => rfl

/-- The unique affine self-equivalence of `EuclideanSpace ℝ (Fin 2)` sending each vertex
`T.points i` of a planar triangle `T` to `T.points (σ i)`. -/
noncomputable def triPermEquiv (σ : Equiv.Perm (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    T.coordLinearEquiv.toLinearEquiv.symm.trans (T.reindex σ.symm).coordLinearEquiv.toLinearEquiv
  let b : EuclideanSpace ℝ (Fin 2) := T.points (σ 0) - L (T.points 0)
  { toFun := fun x ↦ L x + b
    invFun := fun y ↦ L.symm (y - b)
    left_inv := fun x ↦ by simp
    right_inv := fun y ↦ by simp
    linear := L
    map_vadd' := fun p v ↦ by
      change L (v + p) + b = L v + (L p + b)
      rw [map_add]
      abel }

/-- Definitional evaluation formula for `Quadrature.triPermEquiv` in terms of `T.coordLinearEquiv`
and the vertex-permuted triangle. -/
theorem triPermEquiv_def (σ : Equiv.Perm (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    triPermEquiv T σ x =
      (T.reindex σ.symm).coordLinearEquiv (T.coordLinearEquiv.symm x) +
        (T.points (σ 0) -
          (T.reindex σ.symm).coordLinearEquiv (T.coordLinearEquiv.symm (T.points 0))) := rfl

/-- `triPermEquiv T σ` sends vertex `T.points i` to `T.points (σ i)`. -/
@[simp, grind =]
theorem triPermEquiv_points (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    triPermEquiv T σ (T.points i) = T.points (σ i) := by
  cases i using Fin.cases with
  | zero =>
    rw [triPermEquiv_def]
    abel
  | succ j =>
    have hdiff : T.points j.succ - T.points 0 =
        T.coordLinearEquiv (EuclideanSpace.single j (1 : ℝ)) := by
      simp [Affine.Simplex.coordLinearEquiv_apply]
    have hsymm : T.coordLinearEquiv.symm (T.points j.succ - T.points 0) =
        EuclideanSpace.single j (1 : ℝ) := by
      rw [hdiff, ContinuousLinearEquiv.symm_apply_apply]
    have hlin : (T.reindex σ.symm).coordLinearEquiv
        (T.coordLinearEquiv.symm (T.points j.succ)) -
        (T.reindex σ.symm).coordLinearEquiv (T.coordLinearEquiv.symm (T.points 0)) =
        T.points (σ j.succ) - T.points (σ 0) := by
      rw [← map_sub, ← map_sub, hsymm, Affine.Simplex.coordLinearEquiv_apply,
        Affine.Simplex.coordLinear_single, one_smul]
      simp
    rw [triPermEquiv_def]
    have hcomb := congrArg (· + T.points (σ 0)) hlin
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hcomb

/-- Uniqueness: any two affine self-maps of `ℝ²` agreeing on the three vertices of `T` are equal.
-/
theorem affineMap_eq_of_eq_on_vertices
    {f g : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i : Fin 3, f (T.points i) = g (T.points i)) : f = g := by
  have hlin : f.linear = g.linear := by
    ext v
    have hv := T.coordLinearEquiv.apply_symm_apply v
    set u := T.coordLinearEquiv.symm v
    have hcoord : v = ∑ j : Fin 2, u j • (T.points j.succ - T.points 0) := by
      simpa [Affine.Simplex.coordLinearEquiv_apply, Affine.Simplex.coordLinear_apply] using hv.symm
    have hedge (j : Fin 2) :
        f.linear (T.points j.succ - T.points 0) = g.linear (T.points j.succ - T.points 0) := by
      have hf := f.linear_apply_vsub (T.points j.succ) (T.points 0)
      have hg := g.linear_apply_vsub (T.points j.succ) (T.points 0)
      rw [vsub_eq_sub, vsub_eq_sub] at hf hg
      rw [hf, hg, h j.succ, h 0]
    have hvec : f.linear v = g.linear v := by
      rw [hcoord, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, hedge j]
    exact congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p _) hvec
  apply AffineMap.ext
  intro x
  have hf := f.map_vadd (T.points 0) (x - T.points 0)
  have hg := g.map_vadd (T.points 0) (x - T.points 0)
  simp only [vadd_eq_add, sub_add_cancel] at hf hg
  rw [hf, hg, hlin, h 0]

/-- Action of `triPermEquiv T σ` on barycentric points `triPoint T α` (when `∑ i, α i = 1`):
`triPermEquiv T σ (triPoint T α) = triPoint T (α ∘ σ.symm)`. -/
@[simp, grind =]
theorem triPermEquiv_triPoint (σ : Equiv.Perm (Fin 3)) {α : Fin 3 → ℝ} (hα : ∑ i, α i = 1) :
    triPermEquiv T σ (triPoint T α) = triPoint T (α ∘ σ.symm) := by
  have haff : triPoint T α = Finset.univ.affineCombination ℝ T.points α :=
    (T.affineCombination_univ_eq_sum_smul hα).symm
  change (triPermEquiv T σ).toAffineMap (triPoint T α) = triPoint T (α ∘ σ.symm)
  rw [haff, Finset.map_affineCombination _ _ _ hα,
    Finset.affineCombination_eq_linear_combination _ _ _ hα, triPoint_def]
  simp only [Function.comp_apply, AffineEquiv.coe_toAffineMap, triPermEquiv_points]
  refine (Equiv.sum_comp σ.symm (fun i ↦ α i • T.points (σ i))).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- The identity permutation acts trivially: `triPermEquiv T 1 = AffineEquiv.refl ℝ _`. -/
@[simp, grind =]
theorem triPermEquiv_one : triPermEquiv T 1 = AffineEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  apply AffineEquiv.ext
  intro x
  have hmap : (triPermEquiv T 1).toAffineMap = AffineMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    affineMap_eq_of_eq_on_vertices T fun i ↦ by simp
  exact congrArg (fun f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) ↦ f x) hmap

/-- Composition law: `triPermEquiv T (σ * τ) = (triPermEquiv T τ).trans (triPermEquiv T σ)`. -/
theorem triPermEquiv_mul (σ τ : Equiv.Perm (Fin 3)) :
    triPermEquiv T (σ * τ) = (triPermEquiv T τ).trans (triPermEquiv T σ) := by
  apply AffineEquiv.ext
  intro x
  have hmap : (triPermEquiv T (σ * τ)).toAffineMap =
      ((triPermEquiv T τ).trans (triPermEquiv T σ)).toAffineMap :=
    affineMap_eq_of_eq_on_vertices T fun i ↦ by simp
  exact congrArg (fun f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) ↦ f x) hmap

/-- Pointwise composition law:
`triPermEquiv T (σ * τ) x = triPermEquiv T σ (triPermEquiv T τ x)`. -/
@[simp, grind =]
theorem triPermEquiv_mul_apply (σ τ : Equiv.Perm (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    triPermEquiv T (σ * τ) x = triPermEquiv T σ (triPermEquiv T τ x) := by
  rw [triPermEquiv_mul]; rfl

/-- Inverse law: `(triPermEquiv T σ).symm = triPermEquiv T σ⁻¹`. -/
@[simp, grind =]
theorem triPermEquiv_symm (σ : Equiv.Perm (Fin 3)) :
    (triPermEquiv T σ).symm = triPermEquiv T σ⁻¹ := by
  apply AffineEquiv.ext
  intro x
  apply (triPermEquiv T σ).injective
  rw [AffineEquiv.apply_symm_apply, ← triPermEquiv_mul_apply, mul_inv_cancel, triPermEquiv_one]
  rfl

/-- Every non-degenerate planar triangle `T` has strictly positive unsigned area. -/
theorem triArea_pos : 0 < SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) := by
  have hdet : LinearMap.det T.coordLinear =
      2 * SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2) := by
    have h := SimplexSpline.signedArea_affineMap T.coordMap 0
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    have h01 : SimplexSpline.signedArea (0 : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = 1 / 2 := by
      simp [SimplexSpline.signedArea_def]
    rw [T.coordMap_zero, T.coordMap_single_one 0, T.coordMap_single_one 1,
      T.coordMap_linear, h01] at h
    change SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2) =
      LinearMap.det T.coordLinear * (1 / 2) at h
    linarith
  have hne : LinearMap.det T.coordLinear ≠ 0 := T.orientationDet_ne_zero
  rw [SimplexSpline.triArea_pos_iff]
  intro h0
  exact hne (by rw [hdet, h0, mul_zero])

/-- The linear part of `triPermEquiv T σ` has determinant of absolute value `1`. -/
@[simp, grind =]
theorem abs_det_triPermEquiv (σ : Equiv.Perm (Fin 3)) :
    |LinearMap.det (triPermEquiv T σ).linear.toLinearMap| = 1 := by
  have harea : SimplexSpline.triArea (T.points (σ 0)) (T.points (σ 1)) (T.points (σ 2)) =
      SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) := by
    have h01 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
    have h02 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
    have h12 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
    generalize σ 0 = x at h01 h02
    generalize σ 1 = y at h01 h12
    generalize σ 2 = z at h02 h12
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h01 h02 h12 ⊢
    all_goals first
      | exact absurd rfl h01
      | exact absurd rfl h02
      | exact absurd rfl h12
      | exact SimplexSpline.triArea_swap _ _ _
      | exact SimplexSpline.triArea_swap_left _ _ _
      | exact SimplexSpline.triArea_cycle _ _ _
      | exact (SimplexSpline.triArea_cycle _ _ _).symm
      | exact (SimplexSpline.triArea_swap _ _ _).trans (SimplexSpline.triArea_cycle _ _ _).symm
  have hmap := SimplexSpline.triArea_affineMap (triPermEquiv T σ).toAffineMap
    (T.points 0) (T.points 1) (T.points 2)
  simp only [AffineEquiv.coe_toAffineMap, triPermEquiv_points,
    AffineEquiv.linear_toAffineMap] at hmap
  rw [harea] at hmap
  have hpos := triArea_pos T
  nlinarith

/-- `triPermEquiv T σ` preserves membership in `T.closedSimplex`. -/
@[simp, grind =]
theorem triPermEquiv_mem_closedSimplex_iff (σ : Equiv.Perm (Fin 3))
    {x : EuclideanSpace ℝ (Fin 2)} :
    triPermEquiv T σ x ∈ T.closedSimplex ↔ x ∈ T.closedSimplex := by
  have hfwd : ∀ (τ : Equiv.Perm (Fin 3)) (y : EuclideanSpace ℝ (Fin 2)),
      y ∈ T.closedSimplex → triPermEquiv T τ y ∈ T.closedSimplex := fun τ y hy ↦ by
    obtain ⟨α, hα0, hα1, rfl⟩ := T.mem_closedSimplex_iff.mp hy
    change triPermEquiv T τ (triPoint T α) ∈ T.closedSimplex
    rw [triPermEquiv_triPoint T τ hα1]
    exact triPoint_mem_closedSimplex T (fun i ↦ hα0 (τ.symm i))
      ((Equiv.sum_comp τ.symm α).trans hα1)
  refine ⟨fun h ↦ ?_, hfwd σ x⟩
  have h' := hfwd σ⁻¹ (triPermEquiv T σ x) h
  simpa [← triPermEquiv_mul_apply] using h'

/-- `triPermEquiv T σ` maps `T.closedSimplex` onto itself. -/
@[simp, grind =]
theorem triPermEquiv_image_closedSimplex (σ : Equiv.Perm (Fin 3)) :
    triPermEquiv T σ '' T.closedSimplex = T.closedSimplex := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (triPermEquiv_mem_closedSimplex_iff T σ).mpr hx
  · intro hy
    refine ⟨triPermEquiv T σ⁻¹ y, (triPermEquiv_mem_closedSimplex_iff T σ⁻¹).mpr hy, ?_⟩
    rw [← triPermEquiv_mul_apply, mul_inv_cancel, triPermEquiv_one]
    rfl

/-- `triPermEquiv T σ` as a homeomorphism of `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def triPermHomeomorph (σ : Equiv.Perm (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (triPermEquiv T σ).linear.toContinuousLinearEquiv.toHomeomorph.trans
    (Homeomorph.addRight (triPermEquiv T σ 0))

private lemma triPermHomeomorph_apply (σ : Equiv.Perm (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    triPermHomeomorph T σ x = triPermEquiv T σ x := by
  have h := (triPermEquiv T σ).map_vadd (0 : EuclideanSpace ℝ (Fin 2)) x
  simpa [triPermHomeomorph, vadd_eq_add] using h.symm

/-- `triPermEquiv T σ` maps `T.openSimplex` onto itself. -/
@[simp, grind =]
theorem triPermEquiv_image_openSimplex (σ : Equiv.Perm (Fin 3)) :
    triPermEquiv T σ '' T.openSimplex = T.openSimplex := by
  have hcoe : (triPermHomeomorph T σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      triPermEquiv T σ :=
    funext (triPermHomeomorph_apply T σ)
  rw [Affine.Simplex.openSimplex_def, ← hcoe, Homeomorph.image_interior, hcoe,
    triPermEquiv_image_closedSimplex]

/-- `triPermEquiv T σ` preserves membership in `T.openSimplex`. -/
@[simp, grind =]
theorem triPermEquiv_mem_openSimplex_iff (σ : Equiv.Perm (Fin 3))
    {x : EuclideanSpace ℝ (Fin 2)} :
    triPermEquiv T σ x ∈ T.openSimplex ↔ x ∈ T.openSimplex := by
  have hfwd : ∀ (τ : Equiv.Perm (Fin 3)) (y : EuclideanSpace ℝ (Fin 2)),
      y ∈ T.openSimplex → triPermEquiv T τ y ∈ T.openSimplex := fun τ y hy ↦ by
    rw [← triPermEquiv_image_openSimplex T τ]
    exact Set.mem_image_of_mem _ hy
  refine ⟨fun h ↦ ?_, hfwd σ x⟩
  have h' := hfwd σ⁻¹ (triPermEquiv T σ x) h
  simpa [← triPermEquiv_mul_apply] using h'

/-- **$\mathfrak{S}_3$ integral invariance on a planar triangle**: for any function
$f : \mathbb{R}^2 \to \mathbb{R}$ and vertex permutation $\sigma \in \mathfrak{S}_3$,
$\int_T f(\Phi_\sigma(x))\,dx = \int_T f(x)\,dx$. -/
theorem setIntegral_comp_triPermEquiv (σ : Equiv.Perm (Fin 3))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x in T.closedSimplex, f (triPermEquiv T σ x) = ∫ x in T.closedSimplex, f x := by
  let A : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toAffineMap := (triPermEquiv T σ).toAffineMap
      cont := by
        have hcont : Continuous (triPermHomeomorph T σ) := (triPermHomeomorph T σ).continuous
        exact hcont.congr (triPermHomeomorph_apply T σ) }
  exact A.setIntegral_comp_of_image_eq volume
    T.isCompact_closedSimplex.measure_lt_top.ne (triPermEquiv_image_closedSimplex T σ) f

end TriangleSymmetry

/-! ### 2. General $n$-Node Triangle Quadrature Rules and Symmetry -/

section GeneralQuadrature

/-- An $n$-node quadrature rule on a planar affine triangle `T`, with nodes in `T.closedSimplex`
and normalized weights scaled by `SimplexSpline.triArea` upon evaluation. -/
structure TriangleQuadRule (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) where
  /-- Number of quadrature nodes. -/
  numNodes : ℕ
  /-- Quadrature nodes in `ℝ²`. -/
  nodes : Fin numNodes → EuclideanSpace ℝ (Fin 2)
  /-- Quadrature weights (area-normalized, so exactness on constants corresponds to `∑ w = 1`). -/
  weights : Fin numNodes → ℝ
  /-- Every quadrature node belongs to the closed triangle `T.closedSimplex`. -/
  nodes_mem : ∀ i, nodes i ∈ T.closedSimplex

namespace TriangleQuadRule

variable {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}

/-- Area-scaled evaluation of a triangle quadrature rule `Q` on an integrand `f : ℝ² → ℝ`:
$|T| \sum_{i} w_i f(x_i)$. -/
noncomputable def eval (Q : TriangleQuadRule T) (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) *
    ∑ i : Fin Q.numNodes, Q.weights i * f (Q.nodes i)

/-- Definitional unfolding of `Quadrature.TriangleQuadRule.eval`. -/
theorem eval_def (Q : TriangleQuadRule T) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Q.eval f = SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) *
      ∑ i : Fin Q.numNodes, Q.weights i * f (Q.nodes i) := rfl

/-- Evaluating a triangle quadrature rule at the zero function yields `0`. -/
@[simp, grind =]
theorem eval_zero (Q : TriangleQuadRule T) :
    Q.eval (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = 0 := by
  simp [eval_def]

/-- Triangle quadrature evaluation is additive in the integrand. -/
@[simp, grind =]
theorem eval_add (Q : TriangleQuadRule T) (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Q.eval (f + g) = Q.eval f + Q.eval g := by
  simp only [eval_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Triangle quadrature evaluation is homogeneous under scalar multiplication. -/
@[simp, grind =]
theorem eval_smul (Q : TriangleQuadRule T) (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Q.eval (c • f) = c * Q.eval f := by
  simp only [eval_def, Pi.smul_apply, smul_eq_mul]
  rw [show ∑ i : Fin Q.numNodes, Q.weights i * (c * f (Q.nodes i)) =
      c * ∑ i : Fin Q.numNodes, Q.weights i * f (Q.nodes i) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

/-- Triangle quadrature evaluation distributes over finite sums of functions. -/
theorem eval_sum {ι : Type*} (Q : TriangleQuadRule T) (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 2) → ℝ) :
    Q.eval (∑ j ∈ s, f j) = ∑ j ∈ s, Q.eval (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, eval_add, ih, Finset.sum_insert ha]

/-- Quadrature evaluation `Q.eval` bundled as an `ℝ`-linear functional on `ℝ² → ℝ`. -/
noncomputable def evalLinear (Q : TriangleQuadRule T) :
    (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] ℝ where
  toFun := Q.eval
  map_add' := Q.eval_add
  map_smul' c f := by simp [eval_smul]

/-- Definitional unfolding of `Quadrature.TriangleQuadRule.evalLinear`. -/
theorem evalLinear_def (Q : TriangleQuadRule T) :
    ⇑Q.evalLinear = Q.eval := rfl

/-- Pointwise evaluation of `Quadrature.TriangleQuadRule.evalLinear`. -/
@[simp, grind =]
theorem evalLinear_apply (Q : TriangleQuadRule T) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Q.evalLinear f = Q.eval f := rfl

/-- Quadrature evaluation depends only on values of the integrand on `T.closedSimplex`. -/
theorem eval_congr_on_closedSimplex (Q : TriangleQuadRule T)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hfg : ∀ x ∈ T.closedSimplex, f x = g x) :
    Q.eval f = Q.eval g := by
  rw [eval_def, eval_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfg (Q.nodes i) (Q.nodes_mem i)]

/-- A triangle quadrature rule `Q` is exact on a set of functions `S` if `Q.eval f` equals the
Lebesgue integral `∫ x in T.closedSimplex, f x` for every `f ∈ S`. -/
def IsExactOn (Q : TriangleQuadRule T) (S : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) : Prop :=
  ∀ f ∈ S, Q.eval f = ∫ x in T.closedSimplex, f x

/-- Definitional unfolding of `Quadrature.TriangleQuadRule.IsExactOn`. -/
theorem isExactOn_def (Q : TriangleQuadRule T) (S : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) :
    Q.IsExactOn S = ∀ f ∈ S, Q.eval f = ∫ x in T.closedSimplex, f x := rfl

@[grind =]
theorem isExactOn_iff (Q : TriangleQuadRule T) (S : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) :
    Q.IsExactOn S ↔ ∀ f ∈ S, Q.eval f = ∫ x in T.closedSimplex, f x := Iff.rfl

/-- Exactness is closed under finite linear combinations of `IntegrableOn` functions. -/
theorem eval_sum_smul_eq_integral {ι : Type*} (Q : TriangleQuadRule T) (s : Finset ι)
    (c : ι → ℝ) (g : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hint : ∀ j ∈ s, IntegrableOn (g j) T.closedSimplex)
    (hex : ∀ j ∈ s, Q.eval (g j) = ∫ x in T.closedSimplex, g j x) :
    Q.eval (∑ j ∈ s, c j • g j) = ∫ x in T.closedSimplex, (∑ j ∈ s, c j • g j) x := by
  rw [eval_sum]
  have hsum : (fun x ↦ (∑ j ∈ s, c j • g j) x) = fun x ↦ ∑ j ∈ s, c j * g j x := by
    ext x; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum, integral_finsetSum s (fun j hj ↦ (hint j hj).const_mul (c j))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [eval_smul, hex j hj, integral_const_mul]

/-- If `Q` is exact on a spanning set `G` of `IntegrableOn` functions, then `Q` is exact on
`Submodule.span ℝ G`. -/
theorem isExactOn_span (Q : TriangleQuadRule T) (G : Set (EuclideanSpace ℝ (Fin 2) → ℝ))
    (hint : ∀ g ∈ G, IntegrableOn g T.closedSimplex) (hex : Q.IsExactOn G) :
    Q.IsExactOn (Submodule.span ℝ G : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) := by
  have hint_span : ∀ f ∈ Submodule.span ℝ G, IntegrableOn f T.closedSimplex := fun f hf ↦ by
    induction hf using Submodule.span_induction with
    | mem g hg => exact hint g hg
    | zero => exact integrableOn_zero
    | add _ _ _ _ ix iy => exact ix.add iy
    | smul r _ _ ix => exact ix.smul r
  intro f hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact hex g hg
  | zero => simp
  | add x y hx hy ihx ihy =>
    rw [eval_add, ihx, ihy, ← integral_add (hint_span x hx) (hint_span y hy)]
    rfl
  | smul r x _ ihx =>
    rw [eval_smul, ihx, ← integral_const_mul]
    rfl

/-- A triangle quadrature rule `Q` is $\mathfrak{S}_3$-symmetric if `Q.eval` is invariant under
precomposition with every vertex permutation `triPermEquiv T σ`. -/
def IsSymmetric (Q : TriangleQuadRule T) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 3)) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
    Q.eval (f ∘ triPermEquiv T σ) = Q.eval f

/-- Definitional unfolding of `Quadrature.TriangleQuadRule.IsSymmetric`. -/
theorem isSymmetric_def (Q : TriangleQuadRule T) :
    Q.IsSymmetric = ∀ (σ : Equiv.Perm (Fin 3)) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      Q.eval (f ∘ triPermEquiv T σ) = Q.eval f := rfl

@[grind =]
theorem isSymmetric_iff (Q : TriangleQuadRule T) :
    Q.IsSymmetric ↔ ∀ (σ : Equiv.Perm (Fin 3)) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      Q.eval (f ∘ triPermEquiv T σ) = Q.eval f := Iff.rfl

/-- Sufficient condition for $\mathfrak{S}_3$ symmetry: for every `σ : Equiv.Perm (Fin 3)`,
`triPermEquiv T σ` permutes the nodes of `Q` while preserving their weights. -/
theorem isSymmetric_of_node_perm (Q : TriangleQuadRule T)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), ∃ π : Equiv.Perm (Fin Q.numNodes),
      (∀ i, triPermEquiv T σ (Q.nodes i) = Q.nodes (π i)) ∧
      (∀ i, Q.weights (π i) = Q.weights i)) :
    Q.IsSymmetric := by
  intro σ f
  obtain ⟨π, hnode, hwt⟩ := hperm σ
  rw [eval_def, eval_def]
  congr 1
  calc ∑ i : Fin Q.numNodes, Q.weights i * (f ∘ triPermEquiv T σ) (Q.nodes i)
      = ∑ i : Fin Q.numNodes, Q.weights (π i) * f (Q.nodes (π i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Function.comp_apply, hnode i, hwt i]
    _ = ∑ i : Fin Q.numNodes, Q.weights i * f (Q.nodes i) :=
        Equiv.sum_comp π (fun i ↦ Q.weights i * f (Q.nodes i))

end TriangleQuadRule

end GeneralQuadrature

/-! ### 3. Orbit-Decomposed Symmetric Quadrature Rules of Type `[n₀, n₁, n₂]` -/

section SymmetricOrbits

variable (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))

/-- Type-0 orbit (size 1): the barycenter $(\tfrac13, \tfrac13, \tfrac13)$ of `T`. -/
noncomputable def type0Point : EuclideanSpace ℝ (Fin 2) :=
  triPoint T (fun _ ↦ (1 / 3 : ℝ))

/-- Definitional unfolding of `Quadrature.type0Point`. -/
theorem type0Point_def : type0Point T = triPoint T (fun _ ↦ (1 / 3 : ℝ)) := rfl

/-- `type0Point T` lies in `T.closedSimplex`. -/
theorem type0Point_mem_closedSimplex : type0Point T ∈ T.closedSimplex :=
  triPoint_mem_closedSimplex T (fun _ ↦ by norm_num) (by norm_num [Fin.sum_univ_three])

/-- `type0Point T` lies in `T.openSimplex`. -/
theorem type0Point_mem_openSimplex : type0Point T ∈ T.openSimplex :=
  triPoint_mem_openSimplex T (fun _ ↦ by norm_num) (by norm_num [Fin.sum_univ_three])

/-- `type0Point T` is fixed by every triangle symmetry `triPermEquiv T σ`. -/
@[simp, grind =]
theorem triPermEquiv_type0Point (σ : Equiv.Perm (Fin 3)) :
    triPermEquiv T σ (type0Point T) = type0Point T := by
  rw [type0Point_def, triPermEquiv_triPoint T σ (by norm_num [Fin.sum_univ_three])]
  rfl

/-- Barycentric weight tuple for the $k$-th point of a type-1 (3-point median) orbit. -/
def type1Weights (θ : ℝ) (k : Fin 3) : Fin 3 → ℝ :=
  match k with
  | 0 => ![θ, θ, 1 - 2 * θ]
  | 1 => ![θ, 1 - 2 * θ, θ]
  | 2 => ![1 - 2 * θ, θ, θ]

/-- Definitional unfolding of `Quadrature.type1Weights`. -/
theorem type1Weights_def (θ : ℝ) (k : Fin 3) :
    type1Weights θ k =
      match k with
      | 0 => ![θ, θ, 1 - 2 * θ]
      | 1 => ![θ, 1 - 2 * θ, θ]
      | 2 => ![1 - 2 * θ, θ, θ] := rfl

private lemma sum_type1Weights (θ : ℝ) (k : Fin 3) : ∑ i : Fin 3, type1Weights θ k i = 1 := by
  fin_cases k <;> simp [type1Weights, Fin.sum_univ_three] <;> ring

private lemma type1Weights_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : 2 * θ ≤ 1) (k i : Fin 3) :
    0 ≤ type1Weights θ k i := by
  fin_cases k <;> fin_cases i <;> simp [type1Weights] <;> linarith

/-- Type-1 orbit (size 3): the three permutations of $(\theta, \theta, 1 - 2\theta)$ on `T`. -/
noncomputable def type1Orbit (θ : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ triPoint T (type1Weights θ k)

/-- Definitional unfolding of `Quadrature.type1Orbit`. -/
theorem type1Orbit_def (θ : ℝ) (k : Fin 3) :
    type1Orbit T θ k = triPoint T (type1Weights θ k) := rfl

/-- Explicit values of `type1Orbit T θ` at indices `0, 1, 2`. -/
theorem type1Orbit_apply (θ : ℝ) (k : Fin 3) :
    type1Orbit T θ k =
      match k with
      | 0 => triPoint T ![θ, θ, 1 - 2 * θ]
      | 1 => triPoint T ![θ, 1 - 2 * θ, θ]
      | 2 => triPoint T ![1 - 2 * θ, θ, θ] := by
  rw [type1Orbit_def, type1Weights_def]
  fin_cases k <;> rfl

/-- Every point of `type1Orbit T θ` lies in `T.closedSimplex` when `0 ≤ θ` and `2 * θ ≤ 1`. -/
theorem type1Orbit_mem_closedSimplex {θ : ℝ} (h0 : 0 ≤ θ) (h1 : 2 * θ ≤ 1) (k : Fin 3) :
    type1Orbit T θ k ∈ T.closedSimplex :=
  triPoint_mem_closedSimplex T (type1Weights_nonneg h0 h1 k) (sum_type1Weights θ k)

/-- `type1Orbit T θ` is injective whenever `θ ≠ 1 / 3`. -/
theorem type1Orbit_injective {θ : ℝ} (hθ : θ ≠ 1 / 3) : Function.Injective (type1Orbit T θ) := by
  intro j k hjk
  rw [type1Orbit_def, type1Orbit_def] at hjk
  have hw := triPoint_injective T (sum_type1Weights θ j) (sum_type1Weights θ k) hjk
  have hne : θ ≠ 1 - 2 * θ := fun h ↦ hθ (by linarith)
  fin_cases j <;> fin_cases k
  · rfl
  · exfalso; exact hne (by simpa [type1Weights] using (congr_fun hw 2).symm)
  · exfalso; exact hne (by simpa [type1Weights] using (congr_fun hw 2).symm)
  · exfalso; exact hne (by simpa [type1Weights] using congr_fun hw 2)
  · rfl
  · exfalso; exact hne (by simpa [type1Weights] using (congr_fun hw 1).symm)
  · exfalso; exact hne (by simpa [type1Weights] using congr_fun hw 2)
  · exfalso; exact hne (by simpa [type1Weights] using congr_fun hw 1)
  · rfl

/-- $\mathfrak{S}_3$ invariance of a type-1 orbit: every `triPermEquiv T σ` acts as a permutation
of `Fin 3` on `type1Orbit T θ`. -/
theorem exists_perm_type1Orbit (θ : ℝ) (σ : Equiv.Perm (Fin 3)) :
    ∃ π : Equiv.Perm (Fin 3), ∀ k : Fin 3,
      triPermEquiv T σ (type1Orbit T θ k) = type1Orbit T θ (π k) := by
  let rev : Fin 3 ≃ Fin 3 :=
    { toFun := fun k ↦ match k with | 0 => 2 | 1 => 1 | 2 => 0
      invFun := fun k ↦ match k with | 0 => 2 | 1 => 1 | 2 => 0
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  refine ⟨rev.trans (σ.trans rev.symm), fun k ↦ ?_⟩
  rw [type1Orbit_def, type1Orbit_def, triPermEquiv_triPoint T σ (sum_type1Weights θ k)]
  congr 1; ext j
  have hval : ∀ a b : Fin 3, type1Weights θ a b = if b = rev a then 1 - 2 * θ else θ := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [type1Weights, rev]
  rw [Function.comp_apply, hval, hval]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  by_cases hj : j = σ (rev k)
  · subst hj; simp
  · have hne : σ.symm j ≠ rev k := fun h ↦ hj (by rw [← h, Equiv.apply_symm_apply])
    simp [hj, hne]

/-- Sum of `f` over a type-1 orbit is $\mathfrak{S}_3$-invariant. -/
theorem sum_type1Orbit_comp_triPermEquiv (θ : ℝ) (σ : Equiv.Perm (Fin 3))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∑ k : Fin 3, f (triPermEquiv T σ (type1Orbit T θ k)) =
      ∑ k : Fin 3, f (type1Orbit T θ k) := by
  obtain ⟨π, hπ⟩ := exists_perm_type1Orbit T θ σ
  simp_rw [hπ]
  exact Equiv.sum_comp π (fun k ↦ f (type1Orbit T θ k))

/-- Fixed enumeration `Fin 6 ≃ Equiv.Perm (Fin 3)` of the 6 permutations of `Fin 3`. -/
noncomputable def fin6EquivPerm3 : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  (Fintype.equivFinOfCardEq (by decide : Fintype.card (Equiv.Perm (Fin 3)) = 6)).symm

/-- Definitional unfolding of `Quadrature.fin6EquivPerm3`. -/
theorem fin6EquivPerm3_def :
    fin6EquivPerm3 =
      (Fintype.equivFinOfCardEq (by decide : Fintype.card (Equiv.Perm (Fin 3)) = 6)).symm := rfl

/-- Barycentric weight tuple for the $k$-th point of a type-2 (6-point general) orbit. -/
noncomputable def type2Weights (θ η : ℝ) (k : Fin 6) : Fin 3 → ℝ :=
  ![θ, η, 1 - θ - η] ∘ (fin6EquivPerm3 k).symm

/-- Definitional unfolding of `Quadrature.type2Weights`. -/
theorem type2Weights_def (θ η : ℝ) (k : Fin 6) :
    type2Weights θ η k = ![θ, η, 1 - θ - η] ∘ (fin6EquivPerm3 k).symm := rfl

private lemma sum_type2Weights (θ η : ℝ) (k : Fin 6) : ∑ i : Fin 3, type2Weights θ η k i = 1 := by
  have h := Equiv.sum_comp (fin6EquivPerm3 k).symm ![θ, η, 1 - θ - η]
  change ∑ i : Fin 3, ![θ, η, 1 - θ - η] ((fin6EquivPerm3 k).symm i) = 1
  rw [h]
  simp [Fin.sum_univ_three]

private lemma type2Weights_nonneg {θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hsum : θ + η ≤ 1)
    (k : Fin 6) (i : Fin 3) : 0 ≤ type2Weights θ η k i := by
  rw [type2Weights_def, Function.comp_apply]
  generalize (fin6EquivPerm3 k).symm i = j
  fin_cases j <;> simp <;> linarith

/-- Type-2 orbit (size 6): the six permutations of $(\theta, \eta, 1 - \theta - \eta)$ on `T`. -/
noncomputable def type2Orbit (θ η : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ triPoint T (type2Weights θ η k)

/-- Definitional unfolding of `Quadrature.type2Orbit`. -/
theorem type2Orbit_def (θ η : ℝ) (k : Fin 6) :
    type2Orbit T θ η k = triPoint T (type2Weights θ η k) := rfl

/-- Every point of `type2Orbit T θ η` lies in `T.closedSimplex` when `0 ≤ θ`, `0 ≤ η`, and
`θ + η ≤ 1`. -/
theorem type2Orbit_mem_closedSimplex {θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hsum : θ + η ≤ 1)
    (k : Fin 6) : type2Orbit T θ η k ∈ T.closedSimplex :=
  triPoint_mem_closedSimplex T (type2Weights_nonneg hθ hη hsum k) (sum_type2Weights θ η k)

/-- `type2Orbit T θ η` is injective whenever `θ`, `η`, and `1 - θ - η` are pairwise distinct. -/
theorem type2Orbit_injective {θ η : ℝ} (h1 : θ ≠ η) (h2 : θ ≠ 1 - θ - η)
    (h3 : η ≠ 1 - θ - η) : Function.Injective (type2Orbit T θ η) := by
  have hbase : Function.Injective ![θ, η, 1 - θ - η] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  intro j k hjk
  rw [type2Orbit_def, type2Orbit_def] at hjk
  have hw := triPoint_injective T (sum_type2Weights θ η j) (sum_type2Weights θ η k) hjk
  have hperm : (fin6EquivPerm3 j).symm = (fin6EquivPerm3 k).symm :=
    Equiv.ext fun i ↦ hbase (congr_fun hw i)
  exact fin6EquivPerm3.injective (Equiv.symm_bijective.injective hperm)

/-- $\mathfrak{S}_3$ invariance of a type-2 orbit: every `triPermEquiv T σ` acts as a permutation
of `Fin 6` on `type2Orbit T θ η`. -/
theorem exists_perm_type2Orbit (θ η : ℝ) (σ : Equiv.Perm (Fin 3)) :
    ∃ π : Equiv.Perm (Fin 6), ∀ k : Fin 6,
      triPermEquiv T σ (type2Orbit T θ η k) = type2Orbit T θ η (π k) := by
  let π : Equiv.Perm (Fin 6) :=
    fin6EquivPerm3.trans ((Equiv.mulLeft σ).trans fin6EquivPerm3.symm)
  refine ⟨π, fun k ↦ ?_⟩
  rw [type2Orbit_def, type2Orbit_def, triPermEquiv_triPoint T σ (sum_type2Weights θ η k)]
  congr 1; ext i
  simp only [type2Weights_def, Function.comp_apply, π, Equiv.trans_apply, Equiv.coe_mulLeft,
    Equiv.apply_symm_apply]
  change ![θ, η, 1 - θ - η] ((fin6EquivPerm3 k)⁻¹ (σ⁻¹ i)) =
    ![θ, η, 1 - θ - η] ((σ * fin6EquivPerm3 k)⁻¹ i)
  rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- Sum of `f` over a type-2 orbit is $\mathfrak{S}_3$-invariant. -/
theorem sum_type2Orbit_comp_triPermEquiv (θ η : ℝ) (σ : Equiv.Perm (Fin 3))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∑ k : Fin 6, f (triPermEquiv T σ (type2Orbit T θ η k)) =
      ∑ k : Fin 6, f (type2Orbit T θ η k) := by
  obtain ⟨π, hπ⟩ := exists_perm_type2Orbit T θ η σ
  simp_rw [hπ]
  exact Equiv.sum_comp π (fun k ↦ f (type2Orbit T θ η k))

/-- Symmetric orbit-decomposed quadrature rule of type `[n₀, n₁, n₂]` on a planar triangle `T`,
consisting of `n₀ ≤ 1` barycenter node, `n₁` type-1 (3-point median) orbits, and `n₂` type-2
(6-point general) orbits. -/
structure SymOrbitQuadRule (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (n₀ n₁ n₂ : ℕ) where
  /-- At most one barycenter orbit (`n₀ ≤ 1`). -/
  hn₀ : n₀ ≤ 1
  /-- Area-normalized weight for each type-0 (barycenter) orbit. -/
  w₀ : Fin n₀ → ℝ
  /-- Area-normalized per-node weight for each type-1 orbit. -/
  w₁ : Fin n₁ → ℝ
  /-- Repeated barycentric coordinate `θ` for each type-1 orbit `(θ, θ, 1 - 2θ)`. -/
  θ₁ : Fin n₁ → ℝ
  /-- Nonnegativity `0 ≤ θ₁ j`. -/
  θ₁_nonneg : ∀ j, 0 ≤ θ₁ j
  /-- Simplex bound `2 * θ₁ j ≤ 1`. -/
  θ₁_le_half : ∀ j, 2 * θ₁ j ≤ 1
  /-- Non-degeneracy `θ₁ j ≠ 1 / 3` (ensuring a genuine 3-point orbit). -/
  θ₁_ne_third : ∀ j, θ₁ j ≠ 1 / 3
  /-- Area-normalized per-node weight for each type-2 orbit. -/
  w₂ : Fin n₂ → ℝ
  /-- First barycentric coordinate `θ` for each type-2 orbit `(θ, η, 1 - θ - η)`. -/
  θ₂ : Fin n₂ → ℝ
  /-- Second barycentric coordinate `η` for each type-2 orbit `(θ, η, 1 - θ - η)`. -/
  η₂ : Fin n₂ → ℝ
  /-- Nonnegativity `0 ≤ θ₂ j`. -/
  θ₂_nonneg : ∀ j, 0 ≤ θ₂ j
  /-- Nonnegativity `0 ≤ η₂ j`. -/
  η₂_nonneg : ∀ j, 0 ≤ η₂ j
  /-- Simplex bound `θ₂ j + η₂ j ≤ 1`. -/
  θ₂_add_η₂_le_one : ∀ j, θ₂ j + η₂ j ≤ 1
  /-- Distinctness `θ₂ j ≠ η₂ j`. -/
  θ₂_ne_η₂ : ∀ j, θ₂ j ≠ η₂ j
  /-- Distinctness `θ₂ j ≠ 1 - θ₂ j - η₂ j`. -/
  θ₂_ne_third : ∀ j, θ₂ j ≠ 1 - θ₂ j - η₂ j
  /-- Distinctness `η₂ j ≠ 1 - θ₂ j - η₂ j`. -/
  η₂_ne_third : ∀ j, η₂ j ≠ 1 - θ₂ j - η₂ j

namespace SymOrbitQuadRule

variable {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {n₀ n₁ n₂ : ℕ}

/-- Direct orbit-sum evaluation of a symmetric orbit rule `S` on `f : ℝ² → ℝ`. -/
noncomputable def eval (S : SymOrbitQuadRule T n₀ n₁ n₂)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) *
    ((∑ j : Fin n₀, S.w₀ j * f (type0Point T)) +
     (∑ j : Fin n₁, S.w₁ j * ∑ k : Fin 3, f (type1Orbit T (S.θ₁ j) k)) +
     (∑ j : Fin n₂, S.w₂ j * ∑ k : Fin 6, f (type2Orbit T (S.θ₂ j) (S.η₂ j) k)))

/-- Definitional unfolding of `Quadrature.SymOrbitQuadRule.eval`. -/
theorem eval_def (S : SymOrbitQuadRule T n₀ n₁ n₂) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    S.eval f =
      SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) *
        ((∑ j : Fin n₀, S.w₀ j * f (type0Point T)) +
         (∑ j : Fin n₁, S.w₁ j * ∑ k : Fin 3, f (type1Orbit T (S.θ₁ j) k)) +
         (∑ j : Fin n₂, S.w₂ j * ∑ k : Fin 6, f (type2Orbit T (S.θ₂ j) (S.η₂ j) k))) := rfl

/-- Orbit-sum evaluation is automatically invariant under every triangle symmetry
`triPermEquiv T σ`. -/
@[simp, grind =]
theorem eval_comp_triPermEquiv (S : SymOrbitQuadRule T n₀ n₁ n₂) (σ : Equiv.Perm (Fin 3))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    S.eval (f ∘ triPermEquiv T σ) = S.eval f := by
  rw [eval_def, eval_def]
  congr 1; congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Function.comp_apply, triPermEquiv_type0Point]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      exact sum_type1Orbit_comp_triPermEquiv T (S.θ₁ j) σ f
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    exact sum_type2Orbit_comp_triPermEquiv T (S.θ₂ j) (S.η₂ j) σ f

/-- Equivalence indexing the flattened nodes of an `[n₀, n₁, n₂]` symmetric rule:
`Fin n₀ ⊕ (Fin n₁ × Fin 3) ⊕ (Fin n₂ × Fin 6) ≃ Fin (n₀ + 3 * n₁ + 6 * n₂)`. -/
def orbitIndexEquiv (n₀ n₁ n₂ : ℕ) :
    (Fin n₀ ⊕ (Fin n₁ × Fin 3) ⊕ (Fin n₂ × Fin 6)) ≃ Fin (n₀ + 3 * n₁ + 6 * n₂) :=
  let e1 : (Fin n₁ × Fin 3) ≃ Fin (3 * n₁) :=
    (Equiv.prodComm (Fin n₁) (Fin 3)).trans finProdFinEquiv
  let e2 : (Fin n₂ × Fin 6) ≃ Fin (6 * n₂) :=
    (Equiv.prodComm (Fin n₂) (Fin 6)).trans finProdFinEquiv
  let e12 : ((Fin n₁ × Fin 3) ⊕ (Fin n₂ × Fin 6)) ≃ Fin (3 * n₁ + 6 * n₂) :=
    (Equiv.sumCongr e1 e2).trans finSumFinEquiv
  ((Equiv.sumCongr (Equiv.refl (Fin n₀)) e12).trans finSumFinEquiv).trans
    (finCongr (by omega))

/-- Definitional unfolding of `Quadrature.SymOrbitQuadRule.orbitIndexEquiv`. -/
theorem orbitIndexEquiv_def (n₀ n₁ n₂ : ℕ) :
    orbitIndexEquiv n₀ n₁ n₂ =
      ((Equiv.sumCongr (Equiv.refl (Fin n₀))
          ((Equiv.sumCongr
              ((Equiv.prodComm (Fin n₁) (Fin 3)).trans finProdFinEquiv)
              ((Equiv.prodComm (Fin n₂) (Fin 6)).trans finProdFinEquiv)).trans
            finSumFinEquiv)).trans
        finSumFinEquiv).trans (finCongr (by omega)) := rfl

/-- Expand an orbit-decomposed symmetric quadrature rule `S` of type `[n₀, n₁, n₂]` into a
general `TriangleQuadRule T` with `n₀ + 3 * n₁ + 6 * n₂` nodes. -/
noncomputable def toTriangleQuadRule (S : SymOrbitQuadRule T n₀ n₁ n₂) :
    TriangleQuadRule T where
  numNodes := n₀ + 3 * n₁ + 6 * n₂
  nodes i := match (orbitIndexEquiv n₀ n₁ n₂).symm i with
    | Sum.inl _ => type0Point T
    | Sum.inr (Sum.inl p) => type1Orbit T (S.θ₁ p.1) p.2
    | Sum.inr (Sum.inr p) => type2Orbit T (S.θ₂ p.1) (S.η₂ p.1) p.2
  weights i := match (orbitIndexEquiv n₀ n₁ n₂).symm i with
    | Sum.inl j => S.w₀ j
    | Sum.inr (Sum.inl p) => S.w₁ p.1
    | Sum.inr (Sum.inr p) => S.w₂ p.1
  nodes_mem i := by
    cases (orbitIndexEquiv n₀ n₁ n₂).symm i with
    | inl _ => exact type0Point_mem_closedSimplex T
    | inr x =>
      cases x with
      | inl p =>
        exact type1Orbit_mem_closedSimplex T (S.θ₁_nonneg p.1) (S.θ₁_le_half p.1) p.2
      | inr p =>
        exact type2Orbit_mem_closedSimplex T (S.θ₂_nonneg p.1) (S.η₂_nonneg p.1)
          (S.θ₂_add_η₂_le_one p.1) p.2

/-- The flattened rule has `n₀ + 3 * n₁ + 6 * n₂` nodes. -/
@[simp, grind =]
theorem toTriangleQuadRule_numNodes (S : SymOrbitQuadRule T n₀ n₁ n₂) :
    S.toTriangleQuadRule.numNodes = n₀ + 3 * n₁ + 6 * n₂ := rfl

/-- Evaluating the flattened `TriangleQuadRule` agrees with direct orbit-sum evaluation `S.eval`.
-/
@[simp, grind =]
theorem toTriangleQuadRule_eval (S : SymOrbitQuadRule T n₀ n₁ n₂)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    S.toTriangleQuadRule.eval f = S.eval f := by
  rw [TriangleQuadRule.eval_def, eval_def]
  congr 1
  change ∑ i : Fin (n₀ + 3 * n₁ + 6 * n₂),
    (match (orbitIndexEquiv n₀ n₁ n₂).symm i with
      | Sum.inl j => S.w₀ j
      | Sum.inr (Sum.inl p) => S.w₁ p.1
      | Sum.inr (Sum.inr p) => S.w₂ p.1) *
    f (match (orbitIndexEquiv n₀ n₁ n₂).symm i with
      | Sum.inl _ => type0Point T
      | Sum.inr (Sum.inl p) => type1Orbit T (S.θ₁ p.1) p.2
      | Sum.inr (Sum.inr p) => type2Orbit T (S.θ₂ p.1) (S.η₂ p.1) p.2) = _
  rw [← Equiv.sum_comp (orbitIndexEquiv n₀ n₁ n₂)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  ring

/-- Every orbit-decomposed rule produces an $\mathfrak{S}_3$-symmetric `TriangleQuadRule`. -/
theorem toTriangleQuadRule_isSymmetric (S : SymOrbitQuadRule T n₀ n₁ n₂) :
    S.toTriangleQuadRule.IsSymmetric := by
  intro σ f
  rw [toTriangleQuadRule_eval, eval_comp_triPermEquiv, toTriangleQuadRule_eval]

end SymOrbitQuadRule

end SymmetricOrbits

/-! ### 4. Exact Simplex Monomial Integration and Classical Hammer--Stroud Rules -/

section SimplexIntegration

/-- Change of variables from `T.closedSimplex` to the standard 2-simplex `TauCeti.fullSimplex 2`:
$\int_T f(x)\,dx = 2 |T| \int_{\Delta_2} f(\varphi_T(u))\,du$. -/
theorem setIntegral_closedSimplex_eq_two_triArea_mul
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x in T.closedSimplex, f x =
      2 * SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) *
        ∫ u in TauCeti.fullSimplex 2, f (T.coordMap u) := by
  have hdet : |LinearMap.det T.coordLinear| =
      2 * SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) := by
    have h := SimplexSpline.triArea_affineMap T.coordMap 0
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    have h01 : SimplexSpline.triArea (0 : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = 1 / 2 := by
      simp [SimplexSpline.triArea_def, SimplexSpline.signedArea_def]
    rw [T.coordMap_zero, T.coordMap_single_one 0, T.coordMap_single_one 1,
      T.coordMap_linear, h01] at h
    change SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) =
      |LinearMap.det T.coordLinear| * (1 / 2) at h
    linarith
  have hd : ∀ u ∈ TauCeti.fullSimplex 2,
      HasFDerivWithinAt T.coordMap T.coordLinear.toContinuousLinearMap (TauCeti.fullSimplex 2) u :=
    fun u _ ↦ (T.hasFDerivAt_coordMap u).hasFDerivWithinAt
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    (TauCeti.measurableSet_fullSimplex 2) hd T.coordMap_injective.injOn f
  rw [T.image_coordMap_fullSimplex] at hchg
  rw [hchg]
  have hdet_clm : |T.coordLinear.toContinuousLinearMap.det| =
      2 * SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) := by
    simpa [ContinuousLinearMap.det] using hdet
  simp_rw [hdet_clm, smul_eq_mul]
  rw [integral_const_mul]

/-- Exact 1D beta integral on `[0, 1]`:
$\int_0^1 x^a (1 - x)^b \, dx = \frac{a!\,b!}{(a + b + 1)!}$. -/
private lemma intervalIntegral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction a generalizing b with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
    have h := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ b) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    norm_num at h
    rw [h, Nat.factorial_succ b]
    push_cast
    have hb : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hb1 : ((b : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hb, hb1]
  | succ a ih =>
    let u : ℝ → ℝ := fun x ↦ x ^ (a + 1)
    let u' : ℝ → ℝ := fun x ↦ ((a + 1 : ℕ) : ℝ) * x ^ a
    let v : ℝ → ℝ := fun x ↦ -((1 - x) ^ (b + 1) / ((b + 1 : ℕ) : ℝ))
    let v' : ℝ → ℝ := fun x ↦ (1 - x) ^ b
    have hu : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := fun x _ ↦ by
      simpa [u, u'] using hasDerivAt_pow (a + 1) x
    have hv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) x := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id x).const_sub (1 : ℝ)
      have h2 := h1.pow (b + 1)
      have h3 := (h2.div_const ((b + 1 : ℕ) : ℝ)).neg
      have hne : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      convert h3 using 1
      dsimp only [v']
      rw [Nat.add_sub_cancel]
      field_simp [hne]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((by fun_prop : Continuous u').intervalIntegrable 0 1)
      ((by fun_prop : Continuous v').intervalIntegrable 0 1)
    have hbd : u 1 * v 1 - u 0 * v 0 = 0 := by
      simp [u, v]
    rw [hbd, zero_sub] at hibp
    have hrhs : -(∫ x in (0 : ℝ)..1, u' x * v x) =
        (((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [u', v]
      ring
    change ∫ x in (0 : ℝ)..1, u x * v' x = _
    rw [hibp, hrhs, ih (b + 1)]
    have hfacA : ((a + 1).factorial : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hfacB : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have heqN : a + (b + 1) + 1 = a + 1 + b + 1 := by omega
    rw [heqN, hfacA, hfacB]
    have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hden : ((a + 1 + b + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hb1, hden]

/-- **Exact monomial integral on the standard 2-simplex `TauCeti.fullSimplex 2`**:
$\int_{\Delta_2} u_0^a u_1^b \, du = \frac{a!\,b!}{(a + b + 2)!}$. -/
theorem setIntegral_fullSimplex2_monomial (a b : ℕ) :
    ∫ u in TauCeti.fullSimplex 2, u 0 ^ a * u 1 ^ b =
      (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 2).factorial : ℝ) := by
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 ^ a * u 1 ^ b := by
    have h0 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    fun_prop
  rw [TauCeti.setIntegral_fullSimplex_eq_iterated
    (hcont.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex 2)) 1]
  have hinner (y : Fin 1 → ℝ) (hy : y ∈ TauCeti.coordinateSimplex (Fin 1)) :
      ∫ t in Icc 0 (1 - ∑ k, y k),
        (toLp 2 ((1 : Fin 2).insertNth t y) : EuclideanSpace ℝ (Fin 2)) 0 ^ a *
        (toLp 2 ((1 : Fin 2).insertNth t y) : EuclideanSpace ℝ (Fin 2)) 1 ^ b =
        y 0 ^ a * (1 - y 0) ^ (b + 1) / ((b + 1 : ℕ) : ℝ) := by
    have hy1 : y 0 ≤ 1 := by simpa using ((TauCeti.mem_coordinateSimplex _ _).1 hy).2
    have hsum : ∑ k : Fin 1, y k = y 0 := Fin.sum_univ_one y
    rw [hsum]
    have hval : ∀ t : ℝ,
        (toLp 2 ((1 : Fin 2).insertNth t y) : EuclideanSpace ℝ (Fin 2)) 0 ^ a *
        (toLp 2 ((1 : Fin 2).insertNth t y) : EuclideanSpace ℝ (Fin 2)) 1 ^ b =
        y 0 ^ a * t ^ b := fun t ↦ by
      have h0 : (toLp 2 ((1 : Fin 2).insertNth t y) : EuclideanSpace ℝ (Fin 2)) 0 = y 0 :=
        Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (1 : Fin 2) t y 0
      have h1 : (toLp 2 ((1 : Fin 2).insertNth t y) : EuclideanSpace ℝ (Fin 2)) 1 = t := by
        simp
      rw [h0, h1]
    simp_rw [hval]
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr hy1), integral_pow,
      zero_pow (Nat.succ_ne_zero b), sub_zero]
    push_cast; ring
  rw [setIntegral_congr_fun (TauCeti.isClosed_coordinateSimplex _).measurableSet hinner,
    show TauCeti.coordinateSimplex (Fin 1) = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹'
      Icc (0 : ℝ) 1 by ext y; simp [TauCeti.mem_coordinateSimplex, Fin.forall_fin_one]]
  refine ((volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun x : ℝ ↦ x ^ a * (1 - x) ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) _).trans ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_div, intervalIntegral_pow_mul_one_sub_pow a (b + 1)]
  have hfacB : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have heqN : a + (b + 1) + 1 = a + b + 2 := by omega
  rw [heqN, hfacB]
  have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hden : ((a + b + 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hb1, hden]

/-- Pulling back a bivariate polynomial function `p ∈ SimplexSpline.polyFun2 d` along `T.coordMap`
stays in `SimplexSpline.polyFun2 d`. -/
private lemma comp_coordMap_mem_polyFun2 {d : ℕ}
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : p ∈ SimplexSpline.polyFun2 d) :
    (fun u : EuclideanSpace ℝ (Fin 2) ↦ p (T.coordMap u)) ∈ SimplexSpline.polyFun2 d := by
  obtain ⟨P, hP, rfl⟩ := SimplexSpline.mem_polyFun2_iff.mp hp
  let f : Fin 2 → MvPolynomial (Fin 2) ℝ := fun k ↦
    MvPolynomial.C (T.points 0 k) +
      MvPolynomial.C (T.points 1 k - T.points 0 k) * MvPolynomial.X 0 +
      MvPolynomial.C (T.points 2 k - T.points 0 k) * MvPolynomial.X 1
  have hdegC (c : ℝ) (j : Fin 2) : (MvPolynomial.C c * MvPolynomial.X j).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
  have hfdeg : ∀ k : Fin 2, (f k).totalDegree ≤ 1 := fun k ↦
    (MvPolynomial.totalDegree_add _ _).trans <| max_le
      ((MvPolynomial.totalDegree_add _ _).trans <| max_le (by simp) (hdegC _ 0))
      (hdegC _ 1)
  refine SimplexSpline.mem_polyFun2_iff.mpr
    ⟨MvPolynomial.aeval f P,
      MvPolynomial.aeval_mem_restrictTotalDegree P (fun k _ ↦ hfdeg k) hP, ?_⟩
  ext u
  rw [SimplexSpline.polyEval2_apply, SimplexSpline.polyEval2_apply]
  have hcomp :
      (MvPolynomial.eval (fun i ↦ u i)).comp (MvPolynomial.aeval f).toRingHom =
        MvPolynomial.eval (fun k ↦ T.coordMap u k) := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun k ↦ ?_)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_X, MvPolynomial.eval_X, f, map_add, map_mul, MvPolynomial.eval_C,
      Affine.Simplex.coordMap_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, show (0 : Fin 2).succ = 1 from rfl,
      show (1 : Fin 2).succ = 2 from rfl]
    ring
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℝ →+* ℝ ↦ φ P) hcomp

/-- Exactness criterion on `SimplexSpline.polyFun2 d` via pulled-back reference monomials
`u ↦ u 0 ^ a * u 1 ^ b` with `a + b ≤ d`. -/
private theorem isExactOn_polyFun2_of_ref_monomials {d : ℕ}
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (Q : TriangleQuadRule T)
    (hmono : ∀ a b : ℕ, a + b ≤ d →
      (∑ i : Fin Q.numNodes,
        Q.weights i * ((T.coordLinearEquiv.symm (Q.nodes i - T.points 0)) 0 ^ a *
          (T.coordLinearEquiv.symm (Q.nodes i - T.points 0)) 1 ^ b)) =
      2 * ((a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 2).factorial : ℝ))) :
    Q.IsExactOn (SimplexSpline.polyFun2 d : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) := by
  intro p hp
  have hp' := comp_coordMap_mem_polyFun2 T hp
  obtain ⟨R, hR, hReq⟩ := SimplexSpline.mem_polyFun2_iff.mp hp'
  have hdeg : R.totalDegree ≤ d := (MvPolynomial.mem_restrictTotalDegree (Fin 2) d R).mp hR
  have hnode_inv (i : Fin Q.numNodes) :
      T.coordMap (T.coordLinearEquiv.symm (Q.nodes i - T.points 0)) = Q.nodes i := by
    rw [Affine.Simplex.coordMap_eq_add_coordLinear, ← Affine.Simplex.coordLinearEquiv_apply,
      ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  have hnode_p (i : Fin Q.numNodes) :
      p (Q.nodes i) =
        SimplexSpline.polyEval2 R (T.coordLinearEquiv.symm (Q.nodes i - T.points 0)) := by
    have h1 := congrFun hReq (T.coordLinearEquiv.symm (Q.nodes i - T.points 0))
    rw [hnode_inv i] at h1
    exact h1.symm
  rw [setIntegral_closedSimplex_eq_two_triArea_mul T p, TriangleQuadRule.eval_def]
  have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦ p (T.coordMap u)) = SimplexSpline.polyEval2 R :=
    hReq.symm
  rw [hfun]
  have hRsum : R = ∑ s ∈ R.support, MvPolynomial.monomial s (R.coeff s) := R.as_sum
  have hterm (u : EuclideanSpace ℝ (Fin 2)) : SimplexSpline.polyEval2 R u =
      ∑ s ∈ R.support, R.coeff s * (u 0 ^ (s 0) * u 1 ^ (s 1)) := by
    conv_lhs => rw [hRsum]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [SimplexSpline.polyEval2_apply, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  have hint_term (s : Fin 2 →₀ ℕ) :
      IntegrableOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ R.coeff s * (u 0 ^ (s 0) * u 1 ^ (s 1)))
        (TauCeti.fullSimplex 2) := by
    have h0 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦
      R.coeff s * (u 0 ^ (s 0) * u 1 ^ (s 1))).continuousOn.integrableOn_compact
      (TauCeti.isCompact_fullSimplex 2)
  have hInt : ∫ u in TauCeti.fullSimplex 2, SimplexSpline.polyEval2 R u =
      ∑ s ∈ R.support, R.coeff s *
        (((s 0).factorial : ℝ) * ((s 1).factorial : ℝ) / ((s 0 + s 1 + 2).factorial : ℝ)) := by
    simp_rw [hterm]
    rw [integral_finsetSum R.support (fun s _ ↦ hint_term s)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_const_mul, setIntegral_fullSimplex2_monomial]
  have hQuad : ∑ i : Fin Q.numNodes, Q.weights i * p (Q.nodes i) =
      2 * ∑ s ∈ R.support, R.coeff s *
        (((s 0).factorial : ℝ) * ((s 1).factorial : ℝ) / ((s 0 + s 1 + 2).factorial : ℝ)) := by
    calc ∑ i : Fin Q.numNodes, Q.weights i * p (Q.nodes i)
        = ∑ i : Fin Q.numNodes, ∑ s ∈ R.support,
            R.coeff s * (Q.weights i *
              ((T.coordLinearEquiv.symm (Q.nodes i - T.points 0)) 0 ^ (s 0) *
               (T.coordLinearEquiv.symm (Q.nodes i - T.points 0)) 1 ^ (s 1))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hnode_p i, hterm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ s ∈ R.support, R.coeff s * ∑ i : Fin Q.numNodes, Q.weights i *
            ((T.coordLinearEquiv.symm (Q.nodes i - T.points 0)) 0 ^ (s 0) *
             (T.coordLinearEquiv.symm (Q.nodes i - T.points 0)) 1 ^ (s 1)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ by rw [Finset.mul_sum]
      _ = ∑ s ∈ R.support, R.coeff s *
            (2 * (((s 0).factorial : ℝ) * ((s 1).factorial : ℝ) /
              ((s 0 + s 1 + 2).factorial : ℝ))) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsdeg : s 0 + s 1 ≤ d := by
            have hle := (MvPolynomial.le_totalDegree hs).trans hdeg
            have hsum : s.sum (fun _ e ↦ e) = s 0 + s 1 := by
              rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
            omega
          rw [hmono (s 0) (s 1) hsdeg]
      _ = 2 * ∑ s ∈ R.support, R.coeff s *
            (((s 0).factorial : ℝ) * ((s 1).factorial : ℝ) /
              ((s 0 + s 1 + 2).factorial : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hInt, hQuad]
  ring

/-- Helper: reference coordinate `(T.coordLinearEquiv.symm (triPoint T α - T.points 0))` recovers
`(α 1, α 2)` whenever `∑ i, α i = 1`. -/
private lemma coordLinearEquiv_symm_triPoint_sub_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {α : Fin 3 → ℝ} (hα : ∑ i, α i = 1) :
    T.coordLinearEquiv.symm (triPoint T α - T.points 0) =
      toLp 2 (fun i : Fin 2 ↦ α i.succ) := by
  apply T.coordLinearEquiv.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, Affine.Simplex.coordLinearEquiv_apply,
    ← add_right_inj (T.points 0), add_sub_cancel, ← Affine.Simplex.coordMap_eq_add_coordLinear,
    triPoint_eq_coordMap T hα]

/-- **3-node Hammer--Stroud quadratic rule (1956)** on a planar triangle `T`:
type `[0, 1, 0]` symmetric rule with `θ = 1/6` (nodes at `(1/6, 1/6, 2/3)` and permutations) and
equal weights `w = 1/3`. -/
noncomputable def hammerStroudQuadratic
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    SymOrbitQuadRule T 0 1 0 where
  hn₀ := Nat.zero_le 1
  w₀ := Fin.elim0
  w₁ := fun _ ↦ (1 / 3 : ℝ)
  θ₁ := fun _ ↦ (1 / 6 : ℝ)
  θ₁_nonneg := fun _ ↦ by norm_num
  θ₁_le_half := fun _ ↦ by norm_num
  θ₁_ne_third := fun _ ↦ by norm_num
  w₂ := Fin.elim0
  θ₂ := Fin.elim0
  η₂ := Fin.elim0
  θ₂_nonneg := fun j ↦ j.elim0
  η₂_nonneg := fun j ↦ j.elim0
  θ₂_add_η₂_le_one := fun j ↦ j.elim0
  θ₂_ne_η₂ := fun j ↦ j.elim0
  θ₂_ne_third := fun j ↦ j.elim0
  η₂_ne_third := fun j ↦ j.elim0

/-- Explicit evaluation formula for the 3-node Hammer--Stroud quadratic rule. -/
theorem hammerStroudQuadratic_eval
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (hammerStroudQuadratic T).eval f =
      SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) *
        ((1 / 3 : ℝ) *
          (f (triPoint T ![1 / 6, 1 / 6, 2 / 3]) +
           f (triPoint T ![1 / 6, 2 / 3, 1 / 6]) +
           f (triPoint T ![2 / 3, 1 / 6, 1 / 6]))) := by
  rw [SymOrbitQuadRule.eval_def]
  simp only [hammerStroudQuadratic, Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero,
    Fin.sum_univ_one, Fin.sum_univ_three, type1Orbit_apply]
  norm_num

/-- **Quadratic exactness of the 3-node Hammer--Stroud rule**: exact for all bivariate polynomials
of total degree `≤ 2`. -/
theorem hammerStroudQuadratic_isExactOn_polyFun2
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (hammerStroudQuadratic T).toTriangleQuadRule.IsExactOn
      (SimplexSpline.polyFun2 2 : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) := by
  refine isExactOn_polyFun2_of_ref_monomials (hammerStroudQuadratic T).toTriangleQuadRule ?_
  intro a b hab
  have hsum :
      (∑ i : Fin (hammerStroudQuadratic T).toTriangleQuadRule.numNodes,
        (hammerStroudQuadratic T).toTriangleQuadRule.weights i *
          ((T.coordLinearEquiv.symm
              ((hammerStroudQuadratic T).toTriangleQuadRule.nodes i - T.points 0)) 0 ^ a *
           (T.coordLinearEquiv.symm
              ((hammerStroudQuadratic T).toTriangleQuadRule.nodes i - T.points 0)) 1 ^ b)) =
      (1 / 3 : ℝ) * ((1 / 6 : ℝ) ^ a * (2 / 3 : ℝ) ^ b +
        (2 / 3 : ℝ) ^ a * (1 / 6 : ℝ) ^ b + (1 / 6 : ℝ) ^ a * (1 / 6 : ℝ) ^ b) := by
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      (T.coordLinearEquiv.symm (x - T.points 0)) 0 ^ a *
      (T.coordLinearEquiv.symm (x - T.points 0)) 1 ^ b
    have hev := (hammerStroudQuadratic T).toTriangleQuadRule_eval g
    rw [TriangleQuadRule.eval_def, hammerStroudQuadratic_eval] at hev
    have hmul := mul_left_cancel₀ (triArea_pos T).ne' hev
    rw [hmul]
    dsimp only [g]
    rw [coordLinearEquiv_symm_triPoint_sub_zero T (by norm_num [Fin.sum_univ_three]),
      coordLinearEquiv_symm_triPoint_sub_zero T (by norm_num [Fin.sum_univ_three]),
      coordLinearEquiv_symm_triPoint_sub_zero T (by norm_num [Fin.sum_univ_three])]
    simp [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  rw [hsum]
  have hcases : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
      (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [Nat.factorial]

/-- **Degree sharpness of the 3-node Hammer--Stroud rule**: it is not exact on cubic polynomials
`SimplexSpline.polyFun2 3` on any planar triangle `T`. -/
theorem hammerStroudQuadratic_not_isExactOn_polyFun2_three
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ¬ (hammerStroudQuadratic T).toTriangleQuadRule.IsExactOn
      (SimplexSpline.polyFun2 3 : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) := by
  intro hex
  let L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    ((EuclideanSpace.proj (0 : Fin 2)).toLinearMap.comp
      T.coordLinearEquiv.symm.toLinearMap).toAffineMap.comp
        (AffineMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
          AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (T.points 0))
  let P : MvPolynomial (Fin 2) ℝ := (SimplexSpline.affineToMvPoly L) ^ 3
  have hPmem : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 3 := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_pow _ 3).trans <|
      by have := SimplexSpline.totalDegree_affineToMvPoly_le L; omega
  have hfmem : SimplexSpline.polyEval2 P ∈ SimplexSpline.polyFun2 3 :=
    SimplexSpline.mem_polyFun2_iff.mpr ⟨P, hPmem, rfl⟩
  have hfeval (x : EuclideanSpace ℝ (Fin 2)) : SimplexSpline.polyEval2 P x =
      ((T.coordLinearEquiv.symm (x - T.points 0)) 0) ^ 3 := by
    rw [SimplexSpline.polyEval2_pow, SimplexSpline.polyEval2_affineToMvPoly]
    simp [L]
  have hQ := hex (SimplexSpline.polyEval2 P) hfmem
  rw [(hammerStroudQuadratic T).toTriangleQuadRule_eval, hammerStroudQuadratic_eval,
    setIntegral_closedSimplex_eq_two_triArea_mul T] at hQ
  have hQ' : SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) *
      ((1 / 3 : ℝ) *
        (SimplexSpline.polyEval2 P (triPoint T ![1 / 6, 1 / 6, 2 / 3]) +
         SimplexSpline.polyEval2 P (triPoint T ![1 / 6, 2 / 3, 1 / 6]) +
         SimplexSpline.polyEval2 P (triPoint T ![2 / 3, 1 / 6, 1 / 6]))) =
      SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) *
        (2 * ∫ u in TauCeti.fullSimplex 2, SimplexSpline.polyEval2 P (T.coordMap u)) := by
    linarith [hQ]
  have hcancel := mul_left_cancel₀ (triArea_pos T).ne' hQ'
  have hInt : ∫ u in TauCeti.fullSimplex 2, SimplexSpline.polyEval2 P (T.coordMap u) =
      1 / 20 := by
    have hcongr : (fun u : EuclideanSpace ℝ (Fin 2) ↦ SimplexSpline.polyEval2 P (T.coordMap u)) =
        fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 ^ 3 * u 1 ^ 0 := by
      ext u
      rw [hfeval, Affine.Simplex.coordMap_eq_add_coordLinear, add_sub_cancel_left,
        ← Affine.Simplex.coordLinearEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]
      simp
    rw [hcongr, setIntegral_fullSimplex2_monomial 3 0]
    norm_num [Nat.factorial]
  rw [hInt] at hcancel
  simp only [hfeval] at hcancel
  rw [coordLinearEquiv_symm_triPoint_sub_zero T (by norm_num [Fin.sum_univ_three]),
    coordLinearEquiv_symm_triPoint_sub_zero T (by norm_num [Fin.sum_univ_three]),
    coordLinearEquiv_symm_triPoint_sub_zero T (by norm_num [Fin.sum_univ_three])] at hcancel
  simp only [show (0 : Fin 2).succ = 1 from rfl, Matrix.cons_val_one] at hcancel
  norm_num at hcancel

/-- **4-node Hammer--Stroud cubic rule (1956)** on a planar triangle `T`:
type `[1, 1, 0]` symmetric rule with barycenter weight `-9/16` and type-1 orbit `θ = 1/5`
(nodes `(1/5, 1/5, 3/5)` and permutations) with per-node weight `25/48`. -/
noncomputable def hammerStroudCubic
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    SymOrbitQuadRule T 1 1 0 where
  hn₀ := le_rfl
  w₀ := fun _ ↦ (-9 / 16 : ℝ)
  w₁ := fun _ ↦ (25 / 48 : ℝ)
  θ₁ := fun _ ↦ (1 / 5 : ℝ)
  θ₁_nonneg := fun _ ↦ by norm_num
  θ₁_le_half := fun _ ↦ by norm_num
  θ₁_ne_third := fun _ ↦ by norm_num
  w₂ := Fin.elim0
  θ₂ := Fin.elim0
  η₂ := Fin.elim0
  θ₂_nonneg := fun j ↦ j.elim0
  η₂_nonneg := fun j ↦ j.elim0
  θ₂_add_η₂_le_one := fun j ↦ j.elim0
  θ₂_ne_η₂ := fun j ↦ j.elim0
  θ₂_ne_third := fun j ↦ j.elim0
  η₂_ne_third := fun j ↦ j.elim0

/-- Explicit evaluation formula for the 4-node Hammer--Stroud cubic rule. -/
theorem hammerStroudCubic_eval
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (hammerStroudCubic T).eval f =
      SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) *
        ((-9 / 16 : ℝ) * f (type0Point T) +
         (25 / 48 : ℝ) *
           (f (triPoint T ![1 / 5, 1 / 5, 3 / 5]) +
            f (triPoint T ![1 / 5, 3 / 5, 1 / 5]) +
            f (triPoint T ![3 / 5, 1 / 5, 1 / 5]))) := by
  rw [SymOrbitQuadRule.eval_def]
  simp only [hammerStroudCubic, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Fin.sum_univ_one, Fin.sum_univ_three, type1Orbit_apply]
  norm_num

/-- **Cubic exactness of the 4-node Hammer--Stroud rule**: exact for all bivariate polynomials
of total degree `≤ 3`. -/
theorem hammerStroudCubic_isExactOn_polyFun2
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (hammerStroudCubic T).toTriangleQuadRule.IsExactOn
      (SimplexSpline.polyFun2 3 : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) := by
  refine isExactOn_polyFun2_of_ref_monomials (hammerStroudCubic T).toTriangleQuadRule ?_
  intro a b hab
  have hsum :
      (∑ i : Fin (hammerStroudCubic T).toTriangleQuadRule.numNodes,
        (hammerStroudCubic T).toTriangleQuadRule.weights i *
          ((T.coordLinearEquiv.symm
              ((hammerStroudCubic T).toTriangleQuadRule.nodes i - T.points 0)) 0 ^ a *
           (T.coordLinearEquiv.symm
              ((hammerStroudCubic T).toTriangleQuadRule.nodes i - T.points 0)) 1 ^ b)) =
      (-9 / 16 : ℝ) * ((1 / 3 : ℝ) ^ a * (1 / 3 : ℝ) ^ b) +
      (25 / 48 : ℝ) * ((1 / 5 : ℝ) ^ a * (3 / 5 : ℝ) ^ b +
        (3 / 5 : ℝ) ^ a * (1 / 5 : ℝ) ^ b + (1 / 5 : ℝ) ^ a * (1 / 5 : ℝ) ^ b) := by
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      (T.coordLinearEquiv.symm (x - T.points 0)) 0 ^ a *
      (T.coordLinearEquiv.symm (x - T.points 0)) 1 ^ b
    have hev := (hammerStroudCubic T).toTriangleQuadRule_eval g
    rw [TriangleQuadRule.eval_def, hammerStroudCubic_eval] at hev
    have hmul := mul_left_cancel₀ (triArea_pos T).ne' hev
    rw [hmul]
    dsimp only [g]
    rw [type0Point_def,
      coordLinearEquiv_symm_triPoint_sub_zero T (by norm_num [Fin.sum_univ_three]),
      coordLinearEquiv_symm_triPoint_sub_zero T (by norm_num [Fin.sum_univ_three]),
      coordLinearEquiv_symm_triPoint_sub_zero T (by norm_num [Fin.sum_univ_three]),
      coordLinearEquiv_symm_triPoint_sub_zero T (by norm_num [Fin.sum_univ_three])]
    simp [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  rw [hsum]
  have hcases : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
      (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨
      (a = 3 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [Nat.factorial]

end SimplexIntegration

end Quadrature
