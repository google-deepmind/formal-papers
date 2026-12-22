/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.Straszewicz
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.KreinMilman

/-!
# Milman's Converse and the Minkowski–Carathéodory Theorem

Compact-generator corollary of Milman's converse
(`TauCeti.extremePoints_closure_convexHull_subset_closure`), the Minkowski–Carathéodory theorem
in finite-dimensional real normed spaces, and sharpness / infinite-extreme-point witnesses:

1. **Compact-generator corollary of Milman's converse**: in a Hausdorff locally convex real
   topological vector space, if `K` is compact and convex, `A ⊆ K` is compact, and
   `closure (convexHull ℝ A) = K`, then `K.extremePoints ℝ ⊆ A`
   (`Convex.extremePoints_subset_of_isCompact_of_closure_convexHull_eq`, proved via
   `TauCeti.extremePoints_closure_convexHull_subset_closure`).
2. **The Minkowski–Carathéodory theorem**: in a finite-dimensional real normed space, every compact
   convex set `K` equals `convexHull ℝ (K.extremePoints ℝ)` without taking topological closure and
   without assuming closedness of `K.extremePoints ℝ` (`Convex.convexHull_extremePoints`).
3. **Sharpness and infinite-extreme-point witnesses**: necessity of `closure A` in Milman's
   converse on `ℝ × ℝ` (`Convex.extremePoints_closedBall_prod_not_subset_ball`), exact convex-hull
   recovery of the Euclidean disk from the unit circle in `EuclideanSpace ℝ (Fin 2)`
   (`Convex.convexHull_sphere_euclideanSpace_fin2`), and necessity of compactness in
   `Convex.convexHull_extremePoints` on `ℝ × ℝ` (`Convex.convexHull_extremePoints_strip_ne`).

## Main declarations

* `Convex.extremePoints_subset_of_isCompact_of_closure_convexHull_eq`: compact-generator corollary
  of Milman's converse to the Krein–Milman theorem.
* `Convex.convexHull_extremePoints`: the Minkowski–Carathéodory theorem on finite-dimensional real
  normed spaces.
* `Convex.extremePoints_closedBall_prod_not_subset_ball`,
  `Convex.convexHull_sphere_euclideanSpace_fin2`,
  `Convex.convexHull_extremePoints_strip_ne`: non-vacuity and hypothesis-sharpness witnesses.

## References

* Arpita Mal, *Joint numerical radius of Tuples: Extreme points, subdifferential set and Gateaux
  derivative*, arXiv:2507.04700 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology

namespace Convex

/-! ### Section 1: Milman's Converse to the Krein–Milman Theorem -/

section MilmanConverse

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- Compact-generator corollary of Milman's converse: in a Hausdorff locally convex real topological
vector space, if `K` is compact and convex, `A ⊆ K` is compact, and `closure (convexHull ℝ A) = K`,
then `K.extremePoints ℝ ⊆ A`. -/
theorem extremePoints_subset_of_isCompact_of_closure_convexHull_eq {K A : Set E}
    (hK_comp : IsCompact K) (_hK_conv : Convex ℝ K) (hA_comp : IsCompact A) (_hAK : A ⊆ K)
    (hcl : closure (convexHull ℝ A) = K) :
    K.extremePoints ℝ ⊆ A := by
  rw [← hcl]
  exact (TauCeti.extremePoints_closure_convexHull_subset_closure (hcl.symm ▸ hK_comp)).trans
    hA_comp.isClosed.closure_eq.subset

end MilmanConverse

/-! ### Section 2: The Minkowski–Carathéodory Theorem -/

section MinkowskiCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Minkowski–Carathéodory theorem**: in a finite-dimensional real normed space, every compact
convex set equals the convex hull of its extreme points (without taking topological closure). -/
theorem convexHull_extremePoints {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    convexHull ℝ (K.extremePoints ℝ) = K := by
  refine subset_antisymm (convexHull_min extremePoints_subset hK_conv) ?_
  suffices ∀ (n : ℕ) (C : Set E), IsCompact C → Convex ℝ C →
      Module.finrank ℝ (vectorSpan ℝ C) ≤ n → C ⊆ convexHull ℝ (C.extremePoints ℝ) from
    this (Module.finrank ℝ (vectorSpan ℝ K)) K hK_comp hK_conv le_rfl
  intro n
  induction n with
  | zero =>
    intro C hC_comp hC_conv hn x hx
    have hint_sub : intrinsicInterior ℝ C ⊆ convexHull ℝ (C.extremePoints ℝ) :=
      hC_conv.intrinsicInterior_subset_of_exposedPoints_subset_closure hC_comp
        (convex_convexHull ℝ _) (convexHull_min extremePoints_subset hC_conv)
        (exposedPoints_subset_extremePoints.trans
          ((subset_convexHull ℝ _).trans subset_closure))
    obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior hC_conv ⟨x, hx⟩
    have hbot : vectorSpan ℝ C = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    have hxx₀ : x - x₀ = 0 := by
      have hmem : x - x₀ ∈ vectorSpan ℝ C :=
        vsub_mem_vectorSpan ℝ hx (intrinsicInterior_subset hx₀)
      rwa [hbot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hxx₀ ▸ hint_sub hx₀
  | succ n ih =>
    intro C hC_comp hC_conv hn x hx
    have hint_sub : intrinsicInterior ℝ C ⊆ convexHull ℝ (C.extremePoints ℝ) :=
      hC_conv.intrinsicInterior_subset_of_exposedPoints_subset_closure hC_comp
        (convex_convexHull ℝ _) (convexHull_min extremePoints_subset hC_conv)
        (exposedPoints_subset_extremePoints.trans
          ((subset_convexHull ℝ _).trans subset_closure))
    by_cases hx_int : x ∈ intrinsicInterior ℝ C
    · exact hint_sub hx_int
    obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior hC_conv ⟨x, hx⟩
    have hx₀C : x₀ ∈ C := intrinsicInterior_subset hx₀
    let W := (affineSpan ℝ C).direction
    let S : Set W := {v : W | x₀ + (v : E) ∈ C}
    have hS_conv : Convex ℝ S := TauCeti.convex_setOf_add_mem hC_conv
    have h0_int : (0 : W) ∈ interior S :=
      mem_interior_iff_mem_nhds.mpr (TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx₀)
    let vₓ : W := ⟨x - x₀, by
      dsimp only [W]
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ hx hx₀C⟩
    have hvₓ_not_int : vₓ ∉ interior S := by
      have hx_fr : x ∈ intrinsicFrontier ℝ C :=
        hC_comp.isClosed.sdiff_intrinsicInterior (𝕜 := ℝ) ▸ ⟨hx, hx_int⟩
      have hvₓ_fr : vₓ ∈ frontier S :=
        (TauCeti.add_mem_intrinsicFrontier_iff vₓ).mp (by simpa [vₓ] using hx_fr)
      exact hvₓ_fr.2
    obtain ⟨ℓ₀, hℓ₀_lt⟩ :=
      geometric_hahn_banach_open_point hS_conv.interior isOpen_interior hvₓ_not_int
    obtain ⟨ℓ, hℓ_ext, -⟩ := exists_extension_norm_eq W ℓ₀
    have hℓ_pos : 0 < ℓ (x - x₀) := by
      have h0 : (0 : ℝ) < ℓ₀ vₓ := by simpa using hℓ₀_lt 0 h0_int
      exact (hℓ_ext vₓ).symm ▸ h0
    have hℓ_le : ∀ y ∈ C, ℓ y ≤ ℓ x := fun y hy ↦ by
      let vy : W := ⟨y - x₀, by
        dsimp only [W]
        rw [direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hy hx₀C⟩
      have hvy_cl : vy ∈ closure (interior S) := by
        rw [hS_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0_int⟩]
        exact subset_closure (by simp [S, vy, hy])
      have hvy_le : ℓ₀ vy ≤ ℓ₀ vₓ :=
        closure_minimal (fun u hu ↦ (hℓ₀_lt u hu).le)
          (isClosed_le ℓ₀.continuous continuous_const) hvy_cl
      have hsub_le : ℓ (y - x₀) ≤ ℓ (x - x₀) := by
        change ℓ (vy : E) ≤ ℓ (vₓ : E)
        rw [hℓ_ext vy, hℓ_ext vₓ]
        exact hvy_le
      linarith [map_sub ℓ y x₀, map_sub ℓ x x₀]
    let F : Set E := {z ∈ C | ∀ y ∈ C, ℓ y ≤ ℓ z}
    have hF_exp : IsExposed ℝ C F := fun _ ↦ ⟨ℓ, rfl⟩
    have hxF : x ∈ F := ⟨hx, hℓ_le⟩
    have hF_const : ∀ z ∈ F, ℓ z = ℓ x := fun z hz ↦
      le_antisymm (hℓ_le z hz.1) (hz.2 x hx)
    have hvspan_le : vectorSpan ℝ F ≤ vectorSpan ℝ C ⊓ LinearMap.ker ℓ.toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      refine ⟨vsub_mem_vectorSpan ℝ ha.1 hb.1, ?_⟩
      change ℓ (a - b) = 0
      rw [map_sub, hF_const a ha, hF_const b hb, sub_self]
    have hker_lt : vectorSpan ℝ C ⊓ LinearMap.ker ℓ.toLinearMap < vectorSpan ℝ C := by
      refine lt_of_le_of_ne inf_le_left fun h_eq ↦ ?_
      have hmem : x - x₀ ∈ vectorSpan ℝ C ⊓ LinearMap.ker ℓ.toLinearMap := by
        rw [h_eq]
        exact vsub_mem_vectorSpan ℝ hx hx₀C
      have hzero : ℓ (x - x₀) = 0 := hmem.2
      linarith
    have hdim_lt : Module.finrank ℝ (vectorSpan ℝ F) < Module.finrank ℝ (vectorSpan ℝ C) :=
      (Submodule.finrank_mono hvspan_le).trans_lt (Submodule.finrank_lt_finrank_of_lt hker_lt)
    have hx_convF : x ∈ convexHull ℝ (F.extremePoints ℝ) :=
      ih F (hF_exp.isCompact hC_comp) (hF_exp.convex hC_conv) (by omega) hxF
    exact convexHull_mono hF_exp.isExtreme.extremePoints_subset_extremePoints hx_convF

end MinkowskiCaratheodory

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Sharpness of `closure A` in Milman's converse on `ℝ × ℝ`: for `K = Metric.closedBall 0 1` and
`A = Metric.ball 0 1` under the product supremum norm, `A ⊆ K` and `closure (convexHull ℝ A) = K`,
so `K.extremePoints ℝ ⊆ closure A`, yet `(1, 1) ∈ K.extremePoints ℝ \ A` and hence
`¬ K.extremePoints ℝ ⊆ A`. -/
theorem extremePoints_closedBall_prod_not_subset_ball :
    Metric.ball (0 : ℝ × ℝ) 1 ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 ∧
      closure (convexHull ℝ (Metric.ball (0 : ℝ × ℝ) 1)) = Metric.closedBall (0 : ℝ × ℝ) 1 ∧
      (Metric.closedBall (0 : ℝ × ℝ) 1).extremePoints ℝ ⊆
        closure (Metric.ball (0 : ℝ × ℝ) 1) ∧
      ((1 : ℝ), (1 : ℝ)) ∈
        (Metric.closedBall (0 : ℝ × ℝ) 1).extremePoints ℝ \ Metric.ball (0 : ℝ × ℝ) 1 ∧
      ¬ (Metric.closedBall (0 : ℝ × ℝ) 1).extremePoints ℝ ⊆ Metric.ball (0 : ℝ × ℝ) 1 := by
  have hcl : closure (convexHull ℝ (Metric.ball (0 : ℝ × ℝ) 1)) =
      Metric.closedBall (0 : ℝ × ℝ) 1 := by
    rw [(convex_ball (0 : ℝ × ℝ) 1).convexHull_eq, closure_ball (0 : ℝ × ℝ) one_ne_zero]
  have hext : (Metric.closedBall (0 : ℝ × ℝ) 1).extremePoints ℝ ⊆
      closure (Metric.ball (0 : ℝ × ℝ) 1) := by
    rw [← hcl]
    exact TauCeti.extremePoints_closure_convexHull_subset_closure
      (hcl.symm ▸ isCompact_closedBall (0 : ℝ × ℝ) 1)
  have hcorner : ((1 : ℝ), (1 : ℝ)) ∈
      (Metric.closedBall (0 : ℝ × ℝ) 1).extremePoints ℝ \ Metric.ball (0 : ℝ × ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [show (0 : ℝ × ℝ) = ((0 : ℝ), (0 : ℝ)) from rfl, ← closedBall_prod_same,
        Real.closedBall_eq_Icc, zero_sub, zero_add, extremePoints_prod,
        Set.extremePoints_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
      exact ⟨Or.inr rfl, Or.inr rfl⟩
    · rw [Metric.mem_ball, Prod.dist_eq]
      norm_num
  exact ⟨Metric.ball_subset_closedBall, hcl, hext, hcorner, fun hsub ↦ hcorner.2 (hsub hcorner.1)⟩

/-- Nontrivial infinite-extreme-point evaluation of `Convex.convexHull_extremePoints` on the
Euclidean plane `EuclideanSpace ℝ (Fin 2)`: the convex hull of the unit circle equals the closed
unit disk. -/
theorem convexHull_sphere_euclideanSpace_fin2 :
    convexHull ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hext : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).extremePoints ℝ =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    StrictConvexSpace.extremePoints_closedBall_eq_sphere
  rw [← hext]
  exact convexHull_extremePoints (isCompact_closedBall _ _) (convex_closedBall _ _)

/-- Sharpness of `IsCompact K` in `Convex.convexHull_extremePoints` on `ℝ × ℝ`: the closed convex
strip `Set.Ici 0 ×ˢ Set.Icc 0 1` is non-compact and does not equal the convex hull of its extreme
points. -/
theorem convexHull_extremePoints_strip_ne :
    IsClosed (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) ∧
      Convex ℝ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) ∧
      convexHull ℝ ((Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1).extremePoints ℝ) ≠
        Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1 := by
  refine ⟨isClosed_Ici.prod isClosed_Icc, (convex_Ici 0).prod (convex_Icc 0 1), fun h_eq ↦ ?_⟩
  have hext_sub : (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1).extremePoints ℝ ⊆
      ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    rw [extremePoints_prod]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨?_, extremePoints_subset hy⟩
    rw [mem_singleton_iff]
    by_contra hx0
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hseg : x ∈ openSegment ℝ (0 : ℝ) (2 * x) :=
      ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, by ring⟩
    have h0x : (0 : ℝ) = x :=
      hx.2 (le_rfl : (0 : ℝ) ∈ Ici 0) (mem_Ici.mpr (by linarith)) hseg
    exact hx0 h0x.symm
  have hhull_sub : convexHull ℝ ((Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1).extremePoints ℝ) ⊆
      ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    convexHull_min hext_sub ((convex_singleton 0).prod (convex_Icc 0 1))
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    hhull_sub (h_eq.symm ▸ ⟨zero_le_one, le_rfl, zero_le_one⟩)
  exact one_ne_zero hmem.1

end Witnesses

end Convex
