/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Exposed

/-!
# Straszewicz's Theorem, Hyperplane-Normalized Cones, and Maximal Convex Faces

Finite-dimensional real convex geometry covering three pillars:
1. **Straszewicz's theorem and exposed-point interior inclusion**: extreme points of a compact
   convex set lie in the closure of its exposed points, and convex subsets whose closure contains
   the exposed points are dense and absorb both `intrinsicInterior` and `interior`.
2. **Hyperplane-normalized pointed conical hulls**: `PointedCone.hull` of `S ⊆ {x | ℓ x = 1}`
   equals nonnegative multiples of `convexHull`, slices back to `convexHull`, is salient, is closed
   when `S` is compact in finite dimension, has `0` in its frontier, and (when `S` spans the space)
   has interior equal to positive multiples of `intrinsicInterior ℝ (convexHull ℝ S)`.
3. **Convex faces and maximal face exposure**: `Set.IsConvexFace`, `Set.IsMaximalProperFace`,
   absorption on meeting the (intrinsic) interior, extension to maximal proper faces in finite
   dimension, exposedness of maximal proper faces, and dual exposing functionals on convex cones.

## Main declarations

* `Convex.intrinsicInterior_closure_eq`, `Convex.extremePoints_subset_closure_exposedPoints`,
  `Convex.closure_eq_of_exposedPoints_subset_closure`,
  `Convex.intrinsicInterior_subset_of_exposedPoints_subset_closure`,
  `Convex.interior_subset_of_exposedPoints_subset_closure`: Straszewicz's theorem, intrinsic
  interior closure invariance, and exposed-point interior absorption.
* `PointedCone.coe_hull_eq_setOf_smul_convexHull`,
  `PointedCone.coe_hull_inter_hyperplane_eq_convexHull`,
  `PointedCone.salient_hull_of_subset_hyperplane`,
  `PointedCone.isClosed_coe_hull_of_isCompact_of_subset_hyperplane`,
  `PointedCone.span_eq_top_iff_coe_affineSpan_eq_hyperplane`,
  `PointedCone.interior_coe_hull_eq_setOf_pos_smul_intrinsicInterior`,
  `PointedCone.nonempty_interior_coe_hull_of_subset_hyperplane`,
  `PointedCone.zero_mem_frontier_coe_hull_of_subset_hyperplane`: hyperplane-normalized pointed
  conical hull API.
* `Set.IsConvexFace`, `Set.IsMaximalProperFace`,
  `Set.IsConvexFace.eq_self_of_inter_intrinsicInterior_nonempty`,
  `Set.IsConvexFace.eq_self_of_inter_interior_nonempty`,
  `Set.exists_isMaximalProperFace_superset`, `Set.isExposed_of_isMaximalProperFace`,
  `Set.IsMaximalProperFace.zero_mem_of_cone`,
  `Set.exists_dual_exposing_of_isMaximalProperFace_cone`: convex face and maximal face exposure
  API.
* `isMaximalProperFace_Ici_zero_singleton`, `not_isConvexFace_Icc_zero_two_singleton_one`,
  `not_isMaximalProperFace_Ici_zero_empty`, `isMaximalProperFace_univ_empty_and_no_dual`,
  `extremePoints_closedBall_subset_closure_exposedPoints_fin2`: non-vacuity and sharpness
  witnesses on nontrivial carriers.
-/

public section

open Set Filter Topology
open scoped RealInnerProductSpace

/-! ### Section 1: Straszewicz's Theorem and Exposed-Point Interior Inclusion -/

namespace Convex

section StraszewiczInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Inner-product-space version of Straszewicz's theorem: every extreme point of a compact convex
set lies in the closure of its exposed points. -/
private theorem extremePoints_subset_closure_exposedPoints_inner {B : Set E}
    (hB : Convex ℝ B) (hBc : IsCompact B) :
    B.extremePoints ℝ ⊆ closure (B.exposedPoints ℝ) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let S : Set E := B \ Metric.ball x ε
  let K : Set E := convexHull ℝ S
  have hK_comp : IsCompact K := (hBc.diff Metric.isOpen_ball).convexHull
  have hxK : x ∉ K := by
    have hsub : S ⊆ B \ {x} := fun y hy ↦
      ⟨hy.1, fun hyx ↦ hy.2 (hyx.symm ▸ Metric.mem_ball_self hε)⟩
    exact fun hxmem ↦
      (hB.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx).2 (convexHull_mono hsub hxmem)
  obtain ⟨f, c, hfcK, hcfx⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hK_comp.isClosed hxK
  let u : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfu : ∀ y : E, ⟪u, y⟫ = f y := fun y ↦ by simp [u]
  let δ : ℝ := f x - c
  have hδ : 0 < δ := sub_pos.mpr hcfx
  obtain ⟨r, hr⟩ := hBc.isBounded.subset_closedBall x
  let M : ℝ := max r 0
  have hM_bound : ∀ y ∈ B, ‖y - x‖ ≤ M := fun y hy ↦
    (dist_eq_norm y x ▸ Metric.mem_closedBall.mp (hr hy)).trans (le_max_left r 0)
  let R : ℝ := (M ^ 2 + 1) / (2 * δ)
  have hR_pos : 0 < R := div_pos (by positivity) (by positivity)
  have hR_mul : 2 * R * δ = M ^ 2 + 1 := by dsimp only [R]; field_simp
  let q : E := x - R • u
  obtain ⟨w, hwB, hwmax⟩ := hBc.exists_isMaxOn ⟨x, hx.1⟩
    (by fun_prop : ContinuousOn (fun y : E ↦ ‖y - q‖ ^ 2) B)
  have hw_ball : w ∈ Metric.ball x ε := by
    by_contra hw_not_ball
    have huwx : ⟪u, w - x⟫ < -δ := by
      rw [inner_sub_right, hfu w, hfu x]
      linarith [hfcK w (subset_convexHull ℝ S ⟨hwB, hw_not_ball⟩)]
    have hwq : w - q = (w - x) + R • u := by dsimp only [q]; abel
    have hxq : x - q = R • u := by dsimp only [q]; abel
    have hnorm_w : ‖w - q‖ ^ 2 = ‖w - x‖ ^ 2 + 2 * R * ⟪u, w - x⟫ + ‖x - q‖ ^ 2 := by
      rw [hwq, norm_add_sq_real, hxq, real_inner_smul_right, real_inner_comm]
      ring
    have hle : ‖x - q‖ ^ 2 ≤ ‖w - q‖ ^ 2 := hwmax hx.1
    have hwx_sq : ‖w - x‖ ^ 2 ≤ M ^ 2 := by
      nlinarith [hM_bound w hwB, norm_nonneg (w - x)]
    have hprod : 2 * R * ⟪u, w - x⟫ < -(M ^ 2 + 1) := by
      have := mul_lt_mul_of_pos_left huwx (by positivity : 0 < 2 * R)
      linarith
    linarith
  have hw_exp : w ∈ B.exposedPoints ℝ := by
    refine ⟨hwB, InnerProductSpace.toDual ℝ E (w - q), fun y hyB ↦ ?_⟩
    have hyq : y - q = (y - w) + (w - q) := by abel
    have hnorm_y : ‖y - q‖ ^ 2 = ‖y - w‖ ^ 2 + 2 * ⟪w - q, y - w⟫ + ‖w - q‖ ^ 2 := by
      rw [hyq, norm_add_sq_real, real_inner_comm]
    have hle : ‖y - q‖ ^ 2 ≤ ‖w - q‖ ^ 2 := hwmax hyB
    have hdiff : ⟪w - q, y - w⟫ =
        InnerProductSpace.toDual ℝ E (w - q) y - InnerProductSpace.toDual ℝ E (w - q) w := by
      rw [inner_sub_right]
      simp only [InnerProductSpace.toDual_apply_apply]
    refine ⟨by nlinarith [sq_nonneg ‖y - w‖], fun hge ↦ ?_⟩
    have hnorm0 : ‖y - w‖ = 0 := by nlinarith [norm_nonneg (y - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  exact ⟨w, hw_exp, by simpa [dist_comm] using Metric.mem_ball.mp hw_ball⟩

end StraszewiczInner

section StraszewiczNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear equivalence preserves exposed points. -/
private theorem image_exposedPoints_continuousLinearEquiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (B : Set E) :
    e '' B.exposedPoints ℝ = (e '' B).exposedPoints ℝ := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  constructor
  · rintro ⟨z, hz, hzx⟩
    rcases e.injective hzx with rfl
    rw [mem_exposedPoints_iff_exposed_singleton] at hz ⊢
    simpa only [ContinuousLinearEquiv.coe_toContinuousAffineEquiv, image_singleton] using
      hz.image_continuousAffineEquiv e.toContinuousAffineEquiv
  · intro hy
    rw [mem_exposedPoints_iff_exposed_singleton] at hy
    have h := hy.image_continuousAffineEquiv e.symm.toContinuousAffineEquiv
    have himg : e.symm '' (e '' B) = B := by ext z; simp
    have hpt : e.symm '' {e x} = {x} := by simp
    rw [ContinuousLinearEquiv.coe_toContinuousAffineEquiv, himg, hpt,
      ← mem_exposedPoints_iff_exposed_singleton] at h
    exact ⟨x, h, rfl⟩

variable [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, the intrinsic interior of the closure of a convex
set equals its intrinsic interior. -/
theorem intrinsicInterior_closure_eq {s : Set E} (hs : Convex ℝ s) :
    intrinsicInterior ℝ (closure s) = intrinsicInterior ℝ s := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  have hspan : affineSpan ℝ (closure s) = affineSpan ℝ s :=
    le_antisymm
      (affineSpan_le.mpr (closure_minimal (subset_affineSpan ℝ s)
        (affineSpan ℝ s).isClosed_of_finiteDimensional))
      (affineSpan_mono ℝ subset_closure)
  refine subset_antisymm (fun y hy ↦ ?_)
    (TauCeti.intrinsicInterior_mono_of_affineSpan_eq subset_closure hspan.symm)
  obtain ⟨x, hx⟩ := hsne.intrinsicInterior hs
  have hv : y - x ∈ (affineSpan ℝ (closure s)).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hy)
      (subset_closure (intrinsicInterior_subset hx))
  have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy hv
  obtain ⟨ε, hε, hεpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  replace hεpos : 0 < ε := mem_Ioi.mp hεpos
  have hεcl : y + ε • (y - x) ∈ intrinsicClosure ℝ s := by rwa [intrinsicClosure_eq_closure]
  refine hs.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx hεcl
    ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, ?_⟩
  match_scalars
  · field_simp; ring
  · field_simp

/-- **Straszewicz's theorem**: in a finite-dimensional real normed space, every extreme point of a
compact convex set lies in the closure of its exposed points. -/
theorem extremePoints_subset_closure_exposedPoints {B : Set E}
    (hB : Convex ℝ B) (hBc : IsCompact B) :
    B.extremePoints ℝ ⊆ closure (B.exposedPoints ℝ) := by
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (b.equivFun.trans (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv)
      |>.toContinuousLinearEquiv
  have hB' : Convex ℝ (e '' B) := hB.linear_image e.toLinearMap
  have hinner := extremePoints_subset_closure_exposedPoints_inner hB' (hBc.image e.continuous)
  have hcl : e '' closure (B.exposedPoints ℝ) = closure (e '' B.exposedPoints ℝ) :=
    e.toHomeomorph.image_closure (B.exposedPoints ℝ)
  rw [← image_extremePoints e B, ← image_exposedPoints_continuousLinearEquiv e B, ← hcl] at hinner
  exact (Set.image_subset_image_iff e.injective).mp hinner

/-- If `A` is a convex subset of a compact convex set `B` in a finite-dimensional real normed space
and `B.exposedPoints ℝ ⊆ closure A`, then `closure A = B`. -/
theorem closure_eq_of_exposedPoints_subset_closure {A B : Set E}
    (hB : Convex ℝ B) (hBc : IsCompact B) (hA : Convex ℝ A) (hAB : A ⊆ B)
    (hexp : B.exposedPoints ℝ ⊆ closure A) :
    closure A = B := by
  refine subset_antisymm (closure_minimal hAB hBc.isClosed) ?_
  have hext : B.extremePoints ℝ ⊆ closure A :=
    (hB.extremePoints_subset_closure_exposedPoints hBc).trans
      ((closure_mono hexp).trans closure_closure.subset)
  have hcl : closure (convexHull ℝ (B.extremePoints ℝ)) ⊆ closure A :=
    (closure_mono (convexHull_min hext hA.closure)).trans closure_closure.subset
  rwa [closure_convexHull_extremePoints hBc hB] at hcl

/-- If `A` is a convex subset of a compact convex set `B` in a finite-dimensional real normed space
and `B.exposedPoints ℝ ⊆ closure A`, then `intrinsicInterior ℝ B ⊆ A`. -/
theorem intrinsicInterior_subset_of_exposedPoints_subset_closure {A B : Set E}
    (hB : Convex ℝ B) (hBc : IsCompact B) (hA : Convex ℝ A) (hAB : A ⊆ B)
    (hexp : B.exposedPoints ℝ ⊆ closure A) :
    intrinsicInterior ℝ B ⊆ A := by
  rw [← hB.closure_eq_of_exposedPoints_subset_closure hBc hA hAB hexp,
    hA.intrinsicInterior_closure_eq]
  exact intrinsicInterior_subset

/-- If `A` is a convex subset of a compact convex set `B` in a finite-dimensional real normed space
and `B.exposedPoints ℝ ⊆ closure A`, then `interior B ⊆ A`. -/
theorem interior_subset_of_exposedPoints_subset_closure {A B : Set E}
    (hB : Convex ℝ B) (hBc : IsCompact B) (hA : Convex ℝ A) (hAB : A ⊆ B)
    (hexp : B.exposedPoints ℝ ⊆ closure A) :
    interior B ⊆ A :=
  interior_subset_intrinsicInterior.trans
    (hB.intrinsicInterior_subset_of_exposedPoints_subset_closure hBc hA hAB hexp)

end StraszewiczNormed

end Convex

/-! ### Section 2: Hyperplane-Normalized Pointed Conical Hulls -/

namespace PointedCone

section LinearOrderHelper

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- If `S ⊆ {x | ℓ x = 1}`, then every point in `convexHull 𝕜 S` satisfies `ℓ x = 1`. -/
private lemma apply_eq_one_of_mem_convexHull {S : Set E} {ℓ : E →ₗ[𝕜] 𝕜}
    (hS : ∀ x ∈ S, ℓ x = 1) {b : E} (hb : b ∈ convexHull 𝕜 S) : ℓ b = 1 :=
  convexHull_min (s := S) (t := {x | ℓ x = 1}) hS ((convex_singleton 1).linear_preimage ℓ) hb

end LinearOrderHelper

section Algebraic

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- The pointed conical hull of a nonempty set `S` consists of all nonnegative scalar multiples of
elements of `convexHull 𝕜 S`. -/
theorem coe_hull_eq_setOf_smul_convexHull {S : Set E} (hS : S.Nonempty) :
    (PointedCone.hull 𝕜 S : Set E) =
      {z | ∃ t : 𝕜, 0 ≤ t ∧ ∃ b ∈ convexHull 𝕜 S, z = t • b} := by
  ext z
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hz
    rw [PointedCone.mem_hull_set] at hz
    obtain ⟨c, hcsupp, hc0, rfl⟩ := hz
    let t : 𝕜 := ∑ y ∈ c.support, c y
    have ht0 : 0 ≤ t := Finset.sum_nonneg fun y _ ↦ hc0 y
    rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
    · have hzero : ∀ y ∈ c.support, c y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hc0 y).mp ht_eq.symm
      obtain ⟨b₀, hb₀⟩ := hS
      refine ⟨0, le_rfl, b₀, subset_convexHull 𝕜 S hb₀, ?_⟩
      rw [zero_smul, Finsupp.sum]
      exact Finset.sum_eq_zero fun y hy ↦ by rw [hzero y hy, zero_smul]
    · let b : E := ∑ y ∈ c.support, (c y / t) • y
      have hb : b ∈ convexHull 𝕜 S := by
        refine (convex_convexHull 𝕜 S).sum_mem (fun y _ ↦ div_nonneg (hc0 y) ht0) ?_
          (fun y hy ↦ subset_convexHull 𝕜 S (hcsupp hy))
        rw [← Finset.sum_div, div_self ht_pos.ne']
      refine ⟨t, ht0, b, hb, ?_⟩
      rw [Finsupp.sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_smul, mul_div_cancel₀ _ ht_pos.ne']
  · rintro ⟨t, ht, b, hb, rfl⟩
    have hsub : convexHull 𝕜 S ⊆ (PointedCone.hull 𝕜 S : Set E) :=
      convexHull_min PointedCone.subset_hull (PointedCone.hull 𝕜 S).convex
    exact Submodule.smul_mem (PointedCone.hull 𝕜 S) ⟨t, ht⟩ (hsub hb)

/-- If `S ⊆ {x | ℓ x = 1}`, then every point `x ∈ PointedCone.hull 𝕜 S` satisfies `0 ≤ ℓ x`, with
`ℓ x = 0` only when `x = 0`. -/
private lemma apply_nonneg_and_eq_zero_of_mem_hull {S : Set E} {ℓ : E →ₗ[𝕜] 𝕜}
    (hS : ∀ x ∈ S, ℓ x = 1) {x : E} (hx : x ∈ PointedCone.hull 𝕜 S) :
    0 ≤ ℓ x ∧ (ℓ x = 0 → x = 0) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hx0 : x = 0 := by simpa [PointedCone.hull] using hx
    simp [hx0]
  · have hx' : x ∈ (PointedCone.hull 𝕜 S : Set E) := hx
    rw [coe_hull_eq_setOf_smul_convexHull hSne] at hx'
    obtain ⟨t, ht, b, hb, rfl⟩ := hx'
    have hlb : ℓ b = 1 := apply_eq_one_of_mem_convexHull hS hb
    have hlx : ℓ (t • b) = t := by rw [map_smul, smul_eq_mul, hlb, mul_one]
    exact ⟨by rw [hlx]; exact ht, fun h0 ↦ by rw [hlx] at h0; rw [h0, zero_smul]⟩

/-- Intersecting the pointed conical hull of a subset `S ⊆ {x | ℓ x = 1}` with the hyperplane
`{x | ℓ x = 1}` recovers `convexHull 𝕜 S`. -/
theorem coe_hull_inter_hyperplane_eq_convexHull {S : Set E} {ℓ : E →ₗ[𝕜] 𝕜}
    (hS : ∀ x ∈ S, ℓ x = 1) :
    (PointedCone.hull 𝕜 S : Set E) ∩ {x | ℓ x = 1} = convexHull 𝕜 S := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, convexHull_empty,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hx
    have hx0 : x = 0 := by simpa [PointedCone.hull] using hx
    simp [hx0]
  · ext x
    constructor
    · rintro ⟨hx, hlx⟩
      rw [coe_hull_eq_setOf_smul_convexHull hSne] at hx
      obtain ⟨t, -, b, hb, rfl⟩ := hx
      have hlb : ℓ b = 1 := apply_eq_one_of_mem_convexHull hS hb
      have ht1 : t = 1 := by
        rw [Set.mem_ofPred_eq, map_smul, smul_eq_mul, hlb, mul_one] at hlx
        exact hlx
      simpa [ht1] using hb
    · intro hx
      exact ⟨convexHull_min PointedCone.subset_hull (PointedCone.hull 𝕜 S).convex hx,
        apply_eq_one_of_mem_convexHull hS hx⟩

/-- The pointed conical hull of a subset of an affine hyperplane `{x | ℓ x = 1}` is salient:
it contains no nontrivial line through the origin. -/
theorem salient_hull_of_subset_hyperplane {S : Set E} {ℓ : E →ₗ[𝕜] 𝕜}
    (hS : ∀ x ∈ S, ℓ x = 1) :
    ∀ x ∈ PointedCone.hull 𝕜 S, -x ∈ PointedCone.hull 𝕜 S → x = 0 := by
  intro x hx hnx
  have h1 := apply_nonneg_and_eq_zero_of_mem_hull hS hx
  have h2 := apply_nonneg_and_eq_zero_of_mem_hull hS hnx
  rw [map_neg, neg_nonneg] at h2
  exact h1.2 (le_antisymm h2.1 h1.1)

end Algebraic

section AffineSpanHyperplane

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- For a nonempty subset `S` of the affine hyperplane `{x | ℓ x = 1}`, `S` linearly spans the
entire space if and only if its affine span equals `{x | ℓ x = 1}`. -/
theorem span_eq_top_iff_coe_affineSpan_eq_hyperplane {S : Set E} (hS : S.Nonempty)
    {ℓ : E →ₗ[𝕜] 𝕜} (hℓ : ∀ x ∈ S, ℓ x = 1) :
    Submodule.span 𝕜 S = ⊤ ↔ (affineSpan 𝕜 S : Set E) = {x | ℓ x = 1} := by
  obtain ⟨x₀, hx₀⟩ := hS
  have hx₀_aff : x₀ ∈ affineSpan 𝕜 S := subset_affineSpan 𝕜 S hx₀
  have hvspan_ker : ∀ v ∈ vectorSpan 𝕜 S, ℓ v = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun w _ ↦ ℓ w = 0) ?_ (map_zero ℓ)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) hv
    rintro _ ⟨a, ha, b, hb, rfl⟩
    dsimp only
    rw [vsub_eq_sub, map_sub, hℓ a ha, hℓ b hb, sub_self]
  have haff_sub : (affineSpan 𝕜 S : Set E) ⊆ {x | ℓ x = 1} := by
    intro x hx
    have h0 := hvspan_ker (x - x₀)
      (direction_affineSpan 𝕜 S ▸ AffineSubspace.vsub_mem_direction hx hx₀_aff)
    rwa [map_sub, hℓ x₀ hx₀, sub_eq_zero] at h0
  have hvspan_le_span : vectorSpan 𝕜 S ≤ Submodule.span 𝕜 S := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact sub_mem (Submodule.subset_span ha) (Submodule.subset_span hb)
  constructor
  · intro htop
    refine subset_antisymm haff_sub fun x hx ↦ ?_
    have hspan_eq : Submodule.span 𝕜 S = vectorSpan 𝕜 S ⊔ (𝕜 ∙ x₀) := by
      refine le_antisymm ?_
        (sup_le hvspan_le_span (Submodule.span_le.mpr (singleton_subset_iff.mpr
          (Submodule.subset_span hx₀))))
      rw [Submodule.span_le]
      intro y hy
      rw [show y = (y - x₀) + x₀ by abel]
      exact Submodule.add_mem_sup (vsub_mem_vectorSpan 𝕜 hy hx₀)
        (Submodule.mem_span_singleton_self x₀)
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp (show x ∈ vectorSpan 𝕜 S ⊔ (𝕜 ∙ x₀) by
      rw [← hspan_eq, htop]; trivial)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hc : c = 1 := by
      have hx' : ℓ (w + c • x₀) = 1 := hx
      rwa [map_add, hvspan_ker w hw, zero_add, map_smul, smul_eq_mul, hℓ x₀ hx₀, mul_one] at hx'
    rw [hc, one_smul]
    simpa [vadd_eq_add] using
      AffineSubspace.vadd_mem_of_mem_direction (direction_affineSpan 𝕜 S ▸ hw) hx₀_aff
  · intro haff
    rw [eq_top_iff]
    intro v _
    let y : E := v + (1 - ℓ v) • x₀
    have hy : y ∈ (affineSpan 𝕜 S : Set E) := by
      rw [haff, Set.mem_ofPred_eq]
      dsimp only [y]
      rw [map_add, map_smul, smul_eq_mul, hℓ x₀ hx₀, mul_one]
      ring
    have hsub : y - x₀ ∈ vectorSpan 𝕜 S :=
      direction_affineSpan 𝕜 S ▸ AffineSubspace.vsub_mem_direction hy hx₀_aff
    have hv_eq : v = (y - x₀) + (ℓ v) • x₀ := by dsimp only [y]; rw [sub_smul, one_smul]; abel
    rw [hv_eq]
    exact Submodule.add_mem _ (hvspan_le_span hsub)
      (Submodule.smul_mem _ (ℓ v) (Submodule.subset_span hx₀))

end AffineSpanHyperplane

section TopologicalCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper: if `S` is nonempty and `S ⊆ {x | ℓ x = 1}`, then `0 ∉ interior (PointedCone.hull ℝ S)`.
-/
private lemma zero_notMem_interior_hull_of_nonempty {S : Set E} (hS : S.Nonempty)
    {ℓ : StrongDual ℝ E} (hℓ : ∀ x ∈ S, ℓ x = 1) :
    (0 : E) ∉ interior (PointedCone.hull ℝ S : Set E) := by
  intro h0int
  obtain ⟨x₀, hx₀⟩ := hS
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (-ε) • x₀ ∈ (PointedCone.hull ℝ S : Set E) :=
    ((by fun_prop : Continuous fun ε : ℝ ↦ (-ε) • x₀).tendsto' 0 0 (by simp)).eventually
      (mem_interior_iff_mem_nhds.mp h0int)
  obtain ⟨ε, hεC, hεpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  have h0le := (apply_nonneg_and_eq_zero_of_mem_hull (ℓ := ℓ.toLinearMap) hℓ hεC).1
  rw [ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul, hℓ x₀ hx₀, mul_one] at h0le
  linarith [mem_Ioi.mp hεpos]

/-- In a finite-dimensional real normed space, the pointed conical hull of a compact subset `S`
lying in an affine hyperplane `{x | ℓ x = 1}` is closed. -/
theorem isClosed_coe_hull_of_isCompact_of_subset_hyperplane [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsCompact S) {ℓ : StrongDual ℝ E} (hℓ : ∀ x ∈ S, ℓ x = 1) :
    IsClosed (PointedCone.hull ℝ S : Set E) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hbot : (PointedCone.hull ℝ (∅ : Set E) : Set E) = {0} := by
      ext x; simp [PointedCone.hull]
    exact hbot ▸ isClosed_singleton
  have hK : IsCompact (convexHull ℝ S) := hS.convexHull
  refine IsSeqClosed.isClosed fun u z hu hlim ↦ ?_
  have hex : ∀ n, ∃ t : ℝ, 0 ≤ t ∧ ∃ b ∈ convexHull ℝ S, u n = t • b := fun n ↦ by
    have hun := hu n
    rwa [coe_hull_eq_setOf_smul_convexHull hSne] at hun
  choose t ht b hb hub using hex
  have ht_eq : ∀ n, t n = ℓ (u n) := fun n ↦ by
    have hlb : ℓ (b n) = 1 := apply_eq_one_of_mem_convexHull (ℓ := ℓ.toLinearMap) hℓ (hb n)
    rw [hub n, map_smul, smul_eq_mul, hlb, mul_one]
  have ht_lim : Tendsto t atTop (𝓝 (ℓ z)) := by
    rw [show t = fun n ↦ ℓ (u n) from funext ht_eq]
    exact (ℓ.continuous.tendsto z).comp hlim
  have hlz_nonneg : 0 ≤ ℓ z := ge_of_tendsto' ht_lim ht
  obtain ⟨b₀, hb₀, φ, hφ_mono, hb_lim⟩ := hK.tendsto_subseq hb
  have hsub_lim₂ : Tendsto (u ∘ φ) atTop (𝓝 (ℓ z • b₀)) := by
    rw [show u ∘ φ = fun n ↦ t (φ n) • b (φ n) from funext fun n ↦ hub (φ n)]
    exact (ht_lim.comp hφ_mono.tendsto_atTop).smul hb_lim
  have hz_eq : z = ℓ z • b₀ := tendsto_nhds_unique (hlim.comp hφ_mono.tendsto_atTop) hsub_lim₂
  rw [coe_hull_eq_setOf_smul_convexHull hSne]
  exact ⟨ℓ z, hlz_nonneg, b₀, hb₀, hz_eq⟩

/-- For a nonempty set `S ⊆ {x | ℓ x = 1}` spanning the ambient space, the interior of
`PointedCone.hull ℝ S` consists of all positive scalar multiples of points in
`intrinsicInterior ℝ (convexHull ℝ S)`. -/
theorem interior_coe_hull_eq_setOf_pos_smul_intrinsicInterior
    {S : Set E} (hS : S.Nonempty) {ℓ : StrongDual ℝ E} (hℓ : ∀ x ∈ S, ℓ x = 1)
    (hspan : Submodule.span ℝ S = ⊤) :
    interior (PointedCone.hull ℝ S : Set E) =
      {z | ∃ t : ℝ, 0 < t ∧ ∃ b ∈ intrinsicInterior ℝ (convexHull ℝ S), z = t • b} := by
  have haff_K : (affineSpan ℝ (convexHull ℝ S) : Set E) = {x | ℓ x = 1} := by
    rw [affineSpan_convexHull]
    exact (span_eq_top_iff_coe_affineSpan_eq_hyperplane hS
      (ℓ := ℓ.toLinearMap) hℓ).mp hspan
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hz
    have hzC : z ∈ (PointedCone.hull ℝ S : Set E) := interior_subset hz
    rw [coe_hull_eq_setOf_smul_convexHull hS] at hzC
    obtain ⟨t, ht0, b, hb, rfl⟩ := hzC
    have ht_pos : 0 < t := ht0.lt_of_ne' fun ht_zero ↦
      zero_notMem_interior_hull_of_nonempty hS hℓ (by simpa [ht_zero] using hz)
    refine ⟨t, ht_pos, b, ?_, rfl⟩
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ _ hb, ?_⟩
    have hev : ∀ᶠ y in 𝓝 b, t • y ∈ (PointedCone.hull ℝ S : Set E) :=
      ((by fun_prop : Continuous fun y : E ↦ t • y).tendsto b).eventually
        (mem_interior_iff_mem_nhds.mp hz)
    filter_upwards [hev] with y hyC hyaff
    have hyC' : y ∈ (PointedCone.hull ℝ S : Set E) := by
      have hinv : t⁻¹ • (t • y) ∈ PointedCone.hull ℝ S :=
        Submodule.smul_mem (PointedCone.hull ℝ S) ⟨t⁻¹, inv_nonneg.mpr ht_pos.le⟩ hyC
      rwa [inv_smul_smul₀ ht_pos.ne'] at hinv
    have hly : ℓ y = 1 := by
      have : y ∈ (affineSpan ℝ (convexHull ℝ S) : Set E) := hyaff
      rwa [haff_K] at this
    have hmem : y ∈ (PointedCone.hull ℝ S : Set E) ∩ {x | ℓ.toLinearMap x = 1} := ⟨hyC', hly⟩
    rwa [coe_hull_inter_hyperplane_eq_convexHull hℓ] at hmem
  · rintro ⟨t, ht_pos, b, hb, rfl⟩
    have hlb : ℓ b = 1 :=
      apply_eq_one_of_mem_convexHull (ℓ := ℓ.toLinearMap) hℓ (intrinsicInterior_subset hb)
    have hltb : ℓ (t • b) = t := by rw [map_smul, smul_eq_mul, hlb, mul_one]
    have hψ_cont : ContinuousAt (fun w : E ↦ (ℓ w)⁻¹ • w) (t • b) :=
      (ℓ.continuous.continuousAt.inv₀ (hltb.symm ▸ ht_pos.ne')).smul continuousAt_id
    have hψ_val : (ℓ (t • b))⁻¹ • (t • b) = b := by rw [hltb, inv_smul_smul₀ ht_pos.ne']
    have hev_pos : ∀ᶠ w in 𝓝 (t • b), 0 < ℓ w :=
      ℓ.continuous.continuousAt.tendsto.eventually (Ioi_mem_nhds (hltb.symm ▸ ht_pos))
    have hev_K : ∀ᶠ w in 𝓝 (t • b),
        (ℓ w)⁻¹ • w ∈ affineSpan ℝ (convexHull ℝ S) → (ℓ w)⁻¹ • w ∈ convexHull ℝ S :=
      (hψ_cont.tendsto.mono_right (by rw [hψ_val])).eventually
        (TauCeti.mem_intrinsicInterior_iff_eventually.mp hb).2
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hev_pos, hev_K] with w hw_pos hw_imp
    have hlw_ne : ℓ w ≠ 0 := hw_pos.ne'
    have hψ_aff : (ℓ w)⁻¹ • w ∈ affineSpan ℝ (convexHull ℝ S) := by
      change (ℓ w)⁻¹ • w ∈ (affineSpan ℝ (convexHull ℝ S) : Set E)
      rw [haff_K, Set.mem_ofPred_eq, map_smul, smul_eq_mul, inv_mul_cancel₀ hlw_ne]
    rw [coe_hull_eq_setOf_smul_convexHull hS]
    exact ⟨ℓ w, hw_pos.le, (ℓ w)⁻¹ • w, hw_imp hψ_aff, (smul_inv_smul₀ hlw_ne w).symm⟩

/-- In a finite-dimensional real normed space, the pointed conical hull of a nonempty spanning
subset of `{x | ℓ x = 1}` has nonempty interior. -/
theorem nonempty_interior_coe_hull_of_subset_hyperplane [FiniteDimensional ℝ E]
    {S : Set E} (hS : S.Nonempty) {ℓ : StrongDual ℝ E} (hℓ : ∀ x ∈ S, ℓ x = 1)
    (hspan : Submodule.span ℝ S = ⊤) :
    (interior (PointedCone.hull ℝ S : Set E)).Nonempty := by
  rw [interior_coe_hull_eq_setOf_pos_smul_intrinsicInterior hS hℓ hspan]
  obtain ⟨b, hb⟩ := hS.convexHull.intrinsicInterior (convex_convexHull ℝ S)
  exact ⟨b, 1, zero_lt_one, b, hb, (one_smul ℝ b).symm⟩

/-- In a nontrivial real normed space, `0` lies in the frontier of `PointedCone.hull ℝ S` whenever
`S ⊆ {x | ℓ x = 1}`. -/
theorem zero_mem_frontier_coe_hull_of_subset_hyperplane [Nontrivial E]
    {S : Set E} {ℓ : StrongDual ℝ E} (hℓ : ∀ x ∈ S, ℓ x = 1) :
    (0 : E) ∈ frontier (PointedCone.hull ℝ S : Set E) := by
  refine ⟨subset_closure (PointedCone.hull ℝ S).zero_mem, ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · intro h0int
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ε • v ∈ (PointedCone.hull ℝ (∅ : Set E) : Set E) :=
      ((by fun_prop : Continuous fun ε : ℝ ↦ ε • v).tendsto' 0 0 (zero_smul ℝ v)).eventually
        (mem_interior_iff_mem_nhds.mp h0int)
    obtain ⟨ε, hεmem, hεpos⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    have hε0 : ε • v = 0 := by simpa [PointedCone.hull] using hεmem
    rcases smul_eq_zero.mp hε0 with h | h
    · exact (mem_Ioi.mp hεpos).ne' h
    · exact hv h
  · exact zero_notMem_interior_hull_of_nonempty hSne hℓ

end TopologicalCone

end PointedCone

/-! ### Section 3: Convex Faces and Exposure of Maximal Proper Faces -/

namespace Set

section FaceDefs

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A subset `F` of `C` is a *convex face* of `C` if `F` is convex and extreme in `C`. -/
def IsConvexFace (C F : Set E) : Prop :=
  Convex ℝ F ∧ IsExtreme ℝ C F

theorem isConvexFace_def {C F : Set E} :
    Set.IsConvexFace C F ↔ Convex ℝ F ∧ IsExtreme ℝ C F := Iff.rfl

@[simp, grind =]
theorem isConvexFace_iff {C F : Set E} :
    Set.IsConvexFace C F ↔ Convex ℝ F ∧ IsExtreme ℝ C F := Iff.rfl

theorem IsConvexFace.convex {C F : Set E} (h : Set.IsConvexFace C F) : Convex ℝ F := h.1

theorem IsConvexFace.isExtreme {C F : Set E} (h : Set.IsConvexFace C F) : IsExtreme ℝ C F := h.2

theorem IsConvexFace.subset {C F : Set E} (h : Set.IsConvexFace C F) : F ⊆ C := h.2.subset

theorem IsConvexFace.trans {C G F : Set E} (hG : Set.IsConvexFace C G)
    (hF : Set.IsConvexFace G F) : Set.IsConvexFace C F :=
  ⟨hF.1, hG.2.trans hF.2⟩

theorem IsConvexFace.inter {C F G : Set E} (hF : Set.IsConvexFace C F)
    (hG : Set.IsConvexFace C G) : Set.IsConvexFace C (F ∩ G) :=
  ⟨hF.1.inter hG.1, hF.2.inter hG.2⟩

/-- The empty set is a convex face of any set. -/
theorem isConvexFace_empty (C : Set E) : Set.IsConvexFace C ∅ :=
  ⟨convex_empty, ⟨empty_subset C, fun _ _ _ _ _ hz _ ↦ hz.elim⟩⟩

/-- Any convex set is a convex face of itself. -/
theorem isConvexFace_self {C : Set E} (hC : Convex ℝ C) : Set.IsConvexFace C C :=
  ⟨hC, IsExtreme.refl ℝ C⟩

/-- A subset `F` of `C` is a *maximal proper face* of `C` if `F` is a proper convex face of `C`
not strictly contained in any other proper convex face of `C`. -/
def IsMaximalProperFace (C F : Set E) : Prop :=
  Set.IsConvexFace C F ∧ F ≠ C ∧ ∀ G, Set.IsConvexFace C G → G ≠ C → F ⊆ G → G = F

theorem isMaximalProperFace_def {C F : Set E} :
    Set.IsMaximalProperFace C F ↔
      Set.IsConvexFace C F ∧ F ≠ C ∧ ∀ G, Set.IsConvexFace C G → G ≠ C → F ⊆ G → G = F :=
  Iff.rfl

@[simp, grind =]
theorem isMaximalProperFace_iff {C F : Set E} :
    Set.IsMaximalProperFace C F ↔
      Set.IsConvexFace C F ∧ F ≠ C ∧ ∀ G, Set.IsConvexFace C G → G ≠ C → F ⊆ G → G = F :=
  Iff.rfl

theorem IsMaximalProperFace.isConvexFace {C F : Set E} (h : Set.IsMaximalProperFace C F) :
    Set.IsConvexFace C F := h.1

theorem IsMaximalProperFace.ne_self {C F : Set E} (h : Set.IsMaximalProperFace C F) :
    F ≠ C := h.2.1

theorem IsMaximalProperFace.eq_of_subset {C F G : Set E} (h : Set.IsMaximalProperFace C F)
    (hG : Set.IsConvexFace C G) (hGC : G ≠ C) (hFG : F ⊆ G) : G = F :=
  h.2.2 G hG hGC hFG

end FaceDefs

section ExposedFace

variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E]

/-- Every exposed subset of a convex set is a convex face. -/
theorem _root_.IsExposed.isConvexFace {C F : Set E} (hF : IsExposed ℝ C F) (hC : Convex ℝ C) :
    Set.IsConvexFace C F :=
  ⟨hF.convex hC, hF.isExtreme⟩

end ExposedFace

section FaceTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonzero continuous linear functional cannot be maximized on all of a set with nonempty
interior. -/
private lemma toExposed_ne_self_of_ne_zero {C : Set E} (hCint : (interior C).Nonempty)
    {ℓ : StrongDual ℝ E} (hℓne : ℓ ≠ 0) : ℓ.toExposed C ≠ C := by
  intro hGC
  obtain ⟨y₀, hy₀⟩ := hCint
  have ⟨v, hv⟩ : ∃ v : E, 0 < ℓ v := by
    have ⟨v, hv⟩ : ∃ v : E, ℓ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hℓne (ContinuousLinearMap.ext h)
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact ⟨-v, by simpa using neg_pos.mpr hlt⟩
    · exact ⟨v, hgt⟩
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), y₀ + ε • v ∈ C :=
    ((by fun_prop : Continuous fun ε : ℝ ↦ y₀ + ε • v).tendsto' 0 y₀ (by simp)).eventually
      (mem_interior_iff_mem_nhds.mp hy₀)
  obtain ⟨ε, hεC, hεpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  have hy₀G : y₀ ∈ ℓ.toExposed C := hGC.symm ▸ interior_subset hy₀
  have hle : ℓ (y₀ + ε • v) ≤ ℓ y₀ := hy₀G.2 (y₀ + ε • v) hεC
  rw [map_add, map_smul, smul_eq_mul] at hle
  linarith [mul_pos (mem_Ioi.mp hεpos) hv]

/-- A continuous linear functional exposing a subset of a cone vanishes on that subset. -/
private lemma exposing_eq_zero_of_cone {C : Set E} (h0 : (0 : E) ∈ C)
    (hcone : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) {f : StrongDual ℝ E} {x : E}
    (hx : x ∈ f.toExposed C) : f x = 0 := by
  have hge : 0 ≤ f x := by simpa using hx.2 0 h0
  have hle : f ((2 : ℝ) • x) ≤ f x := hx.2 ((2 : ℝ) • x) (hcone x hx.1 2 (by norm_num))
  rw [map_smul, smul_eq_mul] at hle
  linarith

/-- Any convex face meeting the intrinsic interior of `C` equals `C`. -/
theorem IsConvexFace.eq_self_of_inter_intrinsicInterior_nonempty {C F : Set E}
    (hF : Set.IsConvexFace C F) (hne : (F ∩ intrinsicInterior ℝ C).Nonempty) :
    F = C := by
  refine subset_antisymm hF.subset fun y hyC ↦ ?_
  obtain ⟨x, hxF, hxint⟩ := hne
  have hv : x - y ∈ (affineSpan ℝ C).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hxint) hyC
  have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxint hv
  obtain ⟨ε, hεC, hεpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  replace hεpos : 0 < ε := mem_Ioi.mp hεpos
  have hxseg : x ∈ openSegment ℝ y (x + ε • (x - y)) := by
    refine ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, ?_⟩
    match_scalars
    · field_simp; ring
    · field_simp
  exact hF.isExtreme.left_mem_of_mem_openSegment hyC hεC hxF hxseg

/-- Any convex face meeting the interior of `C` equals `C`. -/
theorem IsConvexFace.eq_self_of_inter_interior_nonempty {C F : Set E}
    (hF : Set.IsConvexFace C F) (hne : (F ∩ interior C).Nonempty) :
    F = C :=
  hF.eq_self_of_inter_intrinsicInterior_nonempty
    (hne.mono (inter_subset_inter_right F interior_subset_intrinsicInterior))

/-- Helper for `exists_isMaximalProperFace_superset`: every nonempty proper convex face extends to
a maximal proper face by strong induction on codimension. -/
private theorem exists_isMaximalProperFace_superset_nonempty [FiniteDimensional ℝ E] {C F : Set E}
    (hF : Set.IsConvexFace C F) (hFC : F ≠ C) (hFne : F.Nonempty) :
    ∃ M, Set.IsMaximalProperFace C M ∧ F ⊆ M := by
  suffices ∀ n : ℕ, ∀ G : Set E, Set.IsConvexFace C G → G ≠ C → G.Nonempty →
      Module.finrank ℝ E - Module.finrank ℝ (vectorSpan ℝ G) = n →
      ∃ M, Set.IsMaximalProperFace C M ∧ G ⊆ M from
    this (Module.finrank ℝ E - Module.finrank ℝ (vectorSpan ℝ F)) F hF hFC hFne rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hG hGC hGne hn
    by_cases hmax : ∀ H, Set.IsConvexFace C H → H ≠ C → G ⊆ H → H = G
    · exact ⟨G, ⟨hG, hGC, hmax⟩, Subset.rfl⟩
    · push Not at hmax
      obtain ⟨H, hH, hHC, hGH, hHG⟩ := hmax
      have hG_face_H : Set.IsConvexFace H G := ⟨hG.convex, hG.isExtreme.mono hH.subset hGH⟩
      have hdisj : Disjoint (intrinsicInterior ℝ G) (intrinsicInterior ℝ H) := by
        rw [Set.disjoint_left]
        intro x hxG hxH
        exact hHG (hG_face_H.eq_self_of_inter_intrinsicInterior_nonempty
          ⟨x, intrinsicInterior_subset hxG, hxH⟩).symm
      have hlt : Module.finrank ℝ (vectorSpan ℝ G) < Module.finrank ℝ (vectorSpan ℝ H) :=
        TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior hG.convex hGne hGH hdisj
      have hle : Module.finrank ℝ (vectorSpan ℝ H) ≤ Module.finrank ℝ E :=
        Submodule.finrank_le (vectorSpan ℝ H)
      obtain ⟨M, hM, hHM⟩ := ih _ (by omega) H hH hHC (hGne.mono hGH) rfl
      exact ⟨M, hM, hGH.trans hHM⟩

/-- In a finite-dimensional real normed space, every proper convex face is contained in a maximal
proper face. -/
theorem exists_isMaximalProperFace_superset [FiniteDimensional ℝ E] {C F : Set E}
    (hF : Set.IsConvexFace C F) (hFC : F ≠ C) :
    ∃ M, Set.IsMaximalProperFace C M ∧ F ⊆ M := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · by_cases hmax : ∀ G, Set.IsConvexFace C G → G ≠ C → (∅ : Set E) ⊆ G → G = ∅
    · exact ⟨∅, ⟨hF, hFC, hmax⟩, Subset.rfl⟩
    · push Not at hmax
      obtain ⟨G, hG, hGC, -, hGne⟩ := hmax
      obtain ⟨M, hM, _⟩ := exists_isMaximalProperFace_superset_nonempty hG hGC hGne
      exact ⟨M, hM, empty_subset M⟩
  · exact exists_isMaximalProperFace_superset_nonempty hF hFC hFne

/-- Every maximal proper face of a convex set with nonempty interior is exposed. -/
theorem isExposed_of_isMaximalProperFace {C F : Set E} (hC : Convex ℝ C)
    (hCint : (interior C).Nonempty) (hF : Set.IsMaximalProperFace C F) :
    IsExposed ℝ C F := by
  intro hFne
  have hdisj : Disjoint (interior C) F := by
    rw [Set.disjoint_left]
    intro x hxint hxF
    exact hF.ne_self (hF.isConvexFace.eq_self_of_inter_interior_nonempty ⟨x, hxF, hxint⟩)
  obtain ⟨ℓ, u, hℓne, hC_le, hF_ge⟩ :=
    geometric_hahn_banach_of_nonempty_interior hC hF.isConvexFace.convex hdisj hCint hFne
  have hG_face : Set.IsConvexFace C (ℓ.toExposed C) :=
    ContinuousLinearMap.toExposed.isExposed.isConvexFace hC
  have hFG : F ⊆ ℓ.toExposed C := fun x hxF ↦
    ⟨hF.isConvexFace.subset hxF, fun y hyC ↦ (hC_le y hyC).trans (hF_ge x hxF)⟩
  have hEq : ℓ.toExposed C = F :=
    hF.eq_of_subset hG_face (toExposed_ne_self_of_ne_zero hCint hℓne) hFG
  exact ⟨ℓ, hEq.symm⟩

/-- Every maximal proper face of a proper convex cone (`C ≠ univ`) with nonempty interior contains
the origin `0`. -/
theorem IsMaximalProperFace.zero_mem_of_cone {C F : Set E} (hC : Convex ℝ C)
    (h0 : (0 : E) ∈ C) (hcone : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (hCint : (interior C).Nonempty) (hCne : C ≠ univ) (hF : Set.IsMaximalProperFace C F) :
    (0 : E) ∈ F := by
  have hFne : F.Nonempty := by
    by_contra hFempty
    rw [not_nonempty_iff_eq_empty] at hFempty
    obtain ⟨p, hp⟩ : ∃ p, p ∉ C := by
      by_contra h
      push Not at h
      exact hCne (eq_univ_iff_forall.mpr h)
    obtain ⟨f, hfne, hfC⟩ := geometric_hahn_banach_of_nonempty_interior_point hC
      (fun hp' ↦ hp (interior_subset hp')) hCint
    have hf_nonpos : ∀ y ∈ C, f y ≤ 0 := by
      intro y hy
      by_contra hpos
      push Not at hpos
      let t : ℝ := max 1 ((f p + 1) / f y)
      have hle := hfC (t • y) (hcone y hy t (le_trans zero_le_one (le_max_left _ _)))
      rw [map_smul, smul_eq_mul] at hle
      linarith [(div_le_iff₀ hpos).mp (le_max_right 1 ((f p + 1) / f y))]
    have h0G : (0 : E) ∈ f.toExposed C := ⟨h0, fun y hy ↦ by simpa using hf_nonpos y hy⟩
    have hGF : f.toExposed C = F :=
      hF.eq_of_subset (ContinuousLinearMap.toExposed.isExposed.isConvexFace hC)
        (toExposed_ne_self_of_ne_zero hCint hfne) (by simp [hFempty])
    rw [hGF, hFempty] at h0G
    exact h0G
  obtain ⟨f, hf⟩ := (isExposed_of_isMaximalProperFace hC hCint hF) hFne
  change F = f.toExposed C at hf
  obtain ⟨x₀, hx₀⟩ := hFne
  have hx₀' : x₀ ∈ f.toExposed C := hf ▸ hx₀
  have hfx0 : f x₀ = 0 := exposing_eq_zero_of_cone h0 hcone hx₀'
  exact hf.symm ▸ ⟨h0, fun y hy ↦ by simpa [hfx0] using hx₀'.2 y hy⟩

/-- Any nonempty maximal proper face `F` of a convex cone `C` with nonempty interior is cut out by
a nonzero continuous linear functional `ℓ : StrongDual ℝ E` that is nonnegative on `C`, vanishes
on `F`, and is strictly positive on `C \ F`. -/
theorem exists_dual_exposing_of_isMaximalProperFace_cone {C F : Set E}
    (hC : Convex ℝ C) (h0 : (0 : E) ∈ C)
    (hcone : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (hCint : (interior C).Nonempty)
    (hF : Set.IsMaximalProperFace C F) (hFne : F.Nonempty) :
    ∃ ℓ : StrongDual ℝ E, ℓ ≠ 0 ∧ (∀ x ∈ C, 0 ≤ ℓ x) ∧ (∀ x ∈ F, ℓ x = 0) ∧
      ∀ x ∈ C \ F, 0 < ℓ x := by
  obtain ⟨f, hf⟩ := (isExposed_of_isMaximalProperFace hC hCint hF) hFne
  change F = f.toExposed C at hf
  have hf_zero : ∀ x ∈ F, f x = 0 := fun x hx ↦ exposing_eq_zero_of_cone h0 hcone (hf ▸ hx)
  obtain ⟨x₀, hx₀⟩ := hFne
  have hx₀' : x₀ ∈ f.toExposed C := hf ▸ hx₀
  have hf_nonpos : ∀ x ∈ C, f x ≤ 0 := fun x hx ↦ by
    simpa [hf_zero x₀ hx₀] using hx₀'.2 x hx
  have hf_neg : ∀ x ∈ C \ F, f x < 0 := by
    rintro x ⟨hxC, hxF⟩
    refine (hf_nonpos x hxC).lt_of_ne fun hfx0 ↦ hxF ?_
    exact hf.symm ▸ ⟨hxC, fun y hy ↦ by rw [hfx0]; exact hf_nonpos y hy⟩
  obtain ⟨w, hw⟩ : (C \ F).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    exact hF.ne_self (subset_antisymm hF.isConvexFace.subset h)
  refine ⟨-f, ?_, fun x hx ↦ by simpa using hf_nonpos x hx,
    fun x hx ↦ by simp [hf_zero x hx], fun x hx ↦ by simpa using hf_neg x hx⟩
  intro hneg0
  have hpos : 0 < (-f) w := by simpa using hf_neg w hw
  simp [hneg0] at hpos

end FaceTopology

end Set

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `{0}` is a maximal proper convex face of `Set.Ici (0 : ℝ)`. -/
theorem isMaximalProperFace_Ici_zero_singleton :
    Set.IsMaximalProperFace (Set.Ici (0 : ℝ)) ({0} : Set ℝ) := by
  have hface : Set.IsConvexFace (Set.Ici (0 : ℝ)) ({0} : Set ℝ) := by
    refine ⟨convex_singleton 0, ⟨singleton_subset_iff.mpr le_rfl, ?_⟩⟩
    rintro x hx y hy z hz ⟨a, b, ha, hb, -, hmix⟩
    rw [mem_singleton_iff] at hz ⊢
    rw [hz] at hmix
    have hsum : a * x + b * y = 0 := by simpa [smul_eq_mul] using hmix
    have hax0 : a * x = 0 := by nlinarith [mul_nonneg ha.le hx, mul_nonneg hb.le hy]
    exact (mul_eq_zero.mp hax0).resolve_left ha.ne'
  refine ⟨hface, fun h ↦ ?_, fun G hG hGC h0G ↦ ?_⟩
  · have h1 : (1 : ℝ) ∈ ({0} : Set ℝ) := h.symm ▸ (zero_le_one : (0 : ℝ) ≤ 1)
    norm_num at h1
  · refine subset_antisymm (fun x hxG ↦ ?_) h0G
    rw [mem_singleton_iff]
    by_contra hx0
    have hx_int : x ∈ interior (Set.Ici (0 : ℝ)) := by
      rw [interior_Ici]
      exact lt_of_le_of_ne (hG.subset hxG) (Ne.symm hx0)
    exact hGC (hG.eq_self_of_inter_interior_nonempty ⟨x, hxG, hx_int⟩)

/-- Negative witness for `Set.IsConvexFace`: `{1}` is not a convex face of `Set.Icc (0 : ℝ) 2`. -/
theorem not_isConvexFace_Icc_zero_two_singleton_one :
    ¬ Set.IsConvexFace (Set.Icc (0 : ℝ) 2) ({1} : Set ℝ) := by
  intro h
  have hseg : (1 : ℝ) ∈ openSegment ℝ (0 : ℝ) 2 :=
    ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ ({1} : Set ℝ) :=
    h.isExtreme.left_mem_of_mem_openSegment (by norm_num) (by norm_num) rfl hseg
  norm_num at h0

/-- Negative witness for `Set.IsMaximalProperFace`: `∅` is not a maximal proper face of
`Set.Ici (0 : ℝ)`. -/
theorem not_isMaximalProperFace_Ici_zero_empty :
    ¬ Set.IsMaximalProperFace (Set.Ici (0 : ℝ)) (∅ : Set ℝ) := by
  intro h
  have h0 := isMaximalProperFace_Ici_zero_singleton
  exact (Set.singleton_nonempty (0 : ℝ)).ne_empty
    (h.eq_of_subset h0.isConvexFace h0.ne_self (empty_subset _))

/-- Sharpness witness for `Set.exists_dual_exposing_of_isMaximalProperFace_cone`: on the improper
cone `Set.univ : Set ℝ`, the empty set is a maximal proper face, yet no nonzero dual functional is
nonnegative on `Set.univ`. -/
theorem isMaximalProperFace_univ_empty_and_no_dual :
    Set.IsMaximalProperFace (Set.univ : Set ℝ) (∅ : Set ℝ) ∧
      ¬ ∃ ℓ : StrongDual ℝ ℝ, ℓ ≠ 0 ∧ ∀ x : ℝ, 0 ≤ ℓ x := by
  refine ⟨⟨Set.isConvexFace_empty _, empty_ne_univ, fun G hG hGu _ ↦ ?_⟩, ?_⟩
  · by_contra hGne
    exact hGu (hG.eq_self_of_inter_interior_nonempty
      (by simpa [interior_univ] using Set.ne_empty_iff_nonempty.mp hGne))
  · rintro ⟨ℓ, hℓne, hnonneg⟩
    refine hℓne (ContinuousLinearMap.ext fun x ↦ ?_)
    have h2 := hnonneg (-x)
    rw [map_neg, neg_nonneg] at h2
    exact le_antisymm h2 (hnonneg x)

/-- Active witness on `EuclideanSpace ℝ (Fin 2)`: the closed unit ball in `ℝ²` satisfies the
hypotheses of Straszewicz's theorem, and its extreme points lie in the closure of its exposed
points. -/
theorem extremePoints_closedBall_subset_closure_exposedPoints_fin2 :
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).extremePoints ℝ ⊆
      closure ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exposedPoints ℝ) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).extremePoints_subset_closure_exposedPoints
    (isCompact_closedBall _ _)

end Witnesses
