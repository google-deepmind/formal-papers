/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Grassmannian
public import PaperLib.Geometry.Riemannian.ProjectiveRoundMetric
public import PaperLib.Topology.Grassmannian.Connectedness
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Grassmannian

import PaperLib.Geometry.Riemannian.WarpedSphereDiameter
import PaperLib.Topology.Grassmannian.ChordalMetric
import PaperLib.Topology.Grassmannian.GapMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Rank-One Grassmannian Isometric to Real Projective Space

This module proves under standard Lean axioms that the rank-one real Grassmannian
`TauCeti.finiteGrassmannian ℝ 1 (n + 1)` equipped with its projector Riemannian metric
`grassmannianMetric 1 (n + 1)` is smoothly Riemannian-isometric to real projective space
`TauCeti.RealProjectiveSpace n` equipped with its constant-curvature-`1` round metric
`roundMetric n`. From this isometry we deduce closed-form intrinsic distance and diameter
formulas on `Gr(1, n + 1)` and establish the exact trigonometric relation
`chordalDist = sin(dist)` together with the sharp comparison `chordalDist ≤ dist` (strict
for distinct lines).

## Main declarations

* `Grassmannian.realProjectiveWithMetricEquiv`,
  `TauCeti.finiteGrassmannian.starProjectionMap_homeomorphFiniteGrassmannian_mk`,
  `TauCeti.finiteGrassmannian.contMDiff_homeomorphFiniteGrassmannian`,
  `TauCeti.finiteGrassmannian.inner_mfderiv_homeomorphFiniteGrassmannian_mk`:
  homeomorphism between metric-carrying copies, rank-one orthogonal projector formula,
  analyticity (`C^ω`) of `RealProjectiveSpace.homeomorphFiniteGrassmannian n`, and tangent
  inner-product preservation.
* `Grassmannian.realProjectiveRiemannianIsometry`,
  `Grassmannian.coe_realProjectiveRiemannianIsometry`,
  `Grassmannian.realProjectiveRiemannianIsometry_projWithMetric_eq_ofUnitVec`,
  `Grassmannian.realProjectiveRiemannianIsometry_symm_ofUnitVec`:
  smooth Riemannian isometry `(RPⁿ, roundMetric n) ≃ (Gr(1, n + 1), grassmannianMetric 1 (n + 1))`
  and unit-vector evaluation rules.
* `TauCeti.finiteGrassmannian.riemannianEDist_ofUnitVec`,
  `TauCeti.finiteGrassmannian.dist_ofUnitVec`,
  `Grassmannian.diam_grassmannian_one_eq_half_pi`:
  exact intrinsic extended distance and metric distance `arccos |⟪u, v⟫|` for unit vectors and
  diameter `π / 2` for `1 ≤ n`.
* `TauCeti.finiteGrassmannian.chordalDist_ofUnitVec_eq_sin_dist`,
  `TauCeti.finiteGrassmannian.chordalDist_le_dist_grassmannian_one`,
  `TauCeti.finiteGrassmannian.chordalDist_lt_dist_grassmannian_one`,
  `Grassmannian.exists_chordalDist_lt_dist_grassmannian_one_two`:
  exact sine law `chordalDist = sin(dist)`, non-strict and strict chordal-vs-geodesic comparisons,
  and a concrete `Gr(1, 2)` witness.

## References

* Jeremy Coulson, Alberto Padoan, Cyrus Mostajeran, *Geometrically robust least squares through
  manifold optimization*, arXiv:2511.03644 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Function Manifold Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix Real RealInnerProductSpace TauCeti

noncomputable section

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

namespace Grassmannian

open TauCeti TauCeti.finiteGrassmannian

/-- For `r ≤ N`, `TauCeti.WithMetric (grassmannianMetric r N)` is connected. -/
theorem connectedSpace_withMetric_grassmannian_of_le {r N : ℕ} (h : r ≤ N) :
    ConnectedSpace (TauCeti.WithMetric (grassmannianMetric r N)) :=
  let _ : ConnectedSpace (finiteGrassmannian ℝ r N) := connectedSpace_real_iff.mpr h
  inferInstance

/-! ### 1. Smoothness and Differential Isometry of `homeomorphFiniteGrassmannian` -/

/-- Canonical homeomorphism between `RealProjectiveSpace n` carrying `roundMetric n` and
`finiteGrassmannian ℝ 1 (n + 1)` carrying `grassmannianMetric 1 (n + 1)`. -/
def realProjectiveWithMetricEquiv (n : ℕ) :
    TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n) ≃ₜ
      TauCeti.WithMetric (grassmannianMetric 1 (n + 1)) :=
  (TauCeti.WithMetric.homeomorph (TauCeti.RealProjectiveSpace.roundMetric n)).trans
    ((RealProjectiveSpace.homeomorphFiniteGrassmannian n).trans
      (TauCeti.WithMetric.homeomorph (grassmannianMetric 1 (n + 1))).symm)

/-- Unfolding identity for `realProjectiveWithMetricEquiv`. -/
theorem realProjectiveWithMetricEquiv_def (n : ℕ) :
    realProjectiveWithMetricEquiv n =
      (TauCeti.WithMetric.homeomorph (TauCeti.RealProjectiveSpace.roundMetric n)).trans
        ((RealProjectiveSpace.homeomorphFiniteGrassmannian n).trans
          (TauCeti.WithMetric.homeomorph (grassmannianMetric 1 (n + 1))).symm) := by
  rfl

/-- Forward evaluation of `realProjectiveWithMetricEquiv n` via
`RealProjectiveSpace.homeomorphFiniteGrassmannian n`. -/
@[simp, grind =]
theorem realProjectiveWithMetricEquiv_apply (n : ℕ)
    (p : TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n)) :
    realProjectiveWithMetricEquiv n p =
      TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1))
        (RealProjectiveSpace.homeomorphFiniteGrassmannian n p.ofWithMetric) := by
  simp [realProjectiveWithMetricEquiv]

/-- Inverse evaluation of `realProjectiveWithMetricEquiv n` via
`(RealProjectiveSpace.homeomorphFiniteGrassmannian n).symm`. -/
@[simp, grind =]
theorem realProjectiveWithMetricEquiv_symm_apply (n : ℕ)
    (q : TauCeti.WithMetric (grassmannianMetric 1 (n + 1))) :
    (realProjectiveWithMetricEquiv n).symm q =
      TauCeti.WithMetric.toWithMetric (TauCeti.RealProjectiveSpace.roundMetric n)
        ((RealProjectiveSpace.homeomorphFiniteGrassmannian n).symm q.ofWithMetric) := by
  simp [realProjectiveWithMetricEquiv]

end Grassmannian

namespace TauCeti.finiteGrassmannian

open Grassmannian

private theorem homeomorphFiniteGrassmannian_mk_eq_ofUnitVec {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    RealProjectiveSpace.homeomorphFiniteGrassmannian n (RealProjectiveSpace.mk n u) =
      ofUnitVec (u : EuclideanSpace ℝ (Fin (n + 1))) (mem_sphere_zero_iff_norm.mp u.property) := by
  rw [RealProjectiveSpace.homeomorphFiniteGrassmannian_mk_eq_frameSpan, ofUnitVec_def]
  congr 1
  refine Subtype.ext <| funext fun i ↦ ?_
  rw [finiteOrthonormalFrame.coe_toFullRankFrame, finiteOrthonormalFrame.coe_toFullRankFrame,
    finiteOrthonormalFrame.coe_sphereHomeomorph_symm_apply]

/-- Rank-one orthogonal projector formula on
`RealProjectiveSpace.homeomorphFiniteGrassmannian n (mk n u)`: projecting `w` onto the line
spanned by `u ∈ Sⁿ` yields `⟪u, w⟫ • u`. -/
theorem starProjectionMap_homeomorphFiniteGrassmannian_mk {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    starProjectionMap
        (RealProjectiveSpace.homeomorphFiniteGrassmannian n (RealProjectiveSpace.mk n u)) w =
      ⟪(u : EuclideanSpace ℝ (Fin (n + 1))), w⟫ • (u : EuclideanSpace ℝ (Fin (n + 1))) := by
  have hu : Orthonormal ℝ (fun _ : Fin 1 ↦ (u : EuclideanSpace ℝ (Fin (n + 1)))) :=
    orthonormal_subsingleton_iff.2 fun _ ↦ mem_sphere_zero_iff_norm.mp u.property
  have hspan : Submodule.span ℝ (Set.range fun _ : Fin 1 ↦ (u : EuclideanSpace ℝ (Fin (n + 1)))) =
      (RealProjectiveSpace.homeomorphFiniteGrassmannian n
        (RealProjectiveSpace.mk n u)).toEuclidean := by
    rw [homeomorphFiniteGrassmannian_mk_eq_ofUnitVec, toEuclidean_ofUnitVec]
    simp [Set.range_const]
  rw [starProjectionMap_def, hu.starProjection_apply_eq_sum hspan, Fin.sum_univ_one]

private theorem exists_coord_ne_zero_of_mem_sphere {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ j₀ : Fin (n + 1), (u : EuclideanSpace ℝ (Fin (n + 1))).ofLp j₀ ≠ 0 := by
  by_contra! hall
  have hu0 : (u : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    ext j
    exact hall j
  have hnorm : ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  rw [hu0, norm_zero] at hnorm
  exact zero_ne_one hnorm

private theorem contMDiffAt_homeomorphFiniteGrassmannian_comp_mk (n : ℕ)
    (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) ω
      (RealProjectiveSpace.homeomorphFiniteGrassmannian n ∘ RealProjectiveSpace.mk n) u₀ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.sphere (0 : E) 1
  have hle : 1 ≤ n + 1 := Nat.le_add_left 1 n
  obtain ⟨j₀, hj₀⟩ := exists_coord_ne_zero_of_mem_sphere u₀
  let m₀ : Fin (1 + (n + 1 - 1)) := (finCongr (Nat.add_sub_of_le hle)).symm j₀
  let σ : Equiv.Perm (Fin (1 + (n + 1 - 1))) := Equiv.swap (Fin.castAdd (n + 1 - 1) 0) m₀
  have hσ0 : finCongr (Nat.add_sub_of_le hle) (σ (Fin.castAdd (n + 1 - 1) 0)) = j₀ := by
    simp [σ, m₀]
  let frm : S → finiteFullRankFrame ℝ 1 (n + 1) :=
    fun u ↦ ((finiteOrthonormalFrame.sphereHomeomorph ℝ (n + 1)).symm u).toFullRankFrame
  have hfrm_apply : ∀ (u : S) (i : Fin 1) (j : Fin (n + 1)),
      (frm u).val i j = (u : E).ofLp j := fun u i j ↦ by
    simp [frm]
  let U : Set S := {u : S | (u : E).ofLp j₀ ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne_fun ((EuclideanSpace.proj j₀).continuous.comp continuous_subtypeVal) continuous_const
  have hu₀_mem : u₀ ∈ U := hj₀
  have hunit_of_ne : ∀ (u : S), (u : E).ofLp j₀ ≠ 0 →
      IsUnit (Matrix.of fun i j : Fin 1 ↦
        (frm u).val i (finCongr (Nat.add_sub_of_le hle) (σ (Fin.castAdd (n + 1 - 1) j)))) := by
    intro u hu
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, Matrix.of_apply, hfrm_apply, hσ0,
      isUnit_iff_ne_zero]
    exact hu
  have hmem_src : ∀ u ∈ U, frameSpan (frm u) ∈ (graphChartAt (𝕜 := ℝ) hle σ).source :=
    fun u hu ↦ (frameSpan_mem_graphChartAt_source_iff hle σ (frm u)).2 (hunit_of_ne u hu)
  let coord : S → (Fin 1 → Fin (n + 1 - 1) → ℝ) :=
    fun u _ k ↦ ((u : E).ofLp j₀)⁻¹ *
      (u : E).ofLp (finCongr (Nat.add_sub_of_le hle) (σ (Fin.natAdd 1 k)))
  have hcoord_smooth : ContMDiffAt (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) ω coord u₀ := by
    have hcoe : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ω ((↑) : S → E) u₀ :=
      contMDiff_coe_sphere.contMDiffAt
    have hproj : ∀ j : Fin (n + 1), ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ω (fun u : S ↦ (u : E).ofLp j) u₀ :=
      fun j ↦ (EuclideanSpace.proj j).contDiff.contMDiff.contMDiffAt.comp u₀ hcoe
    rw [contMDiffAt_pi_module_iff]
    intro i
    rw [contMDiffAt_pi_module_iff]
    intro k
    exact ((hproj j₀).inv₀ hj₀).mul (hproj _)
  have hsymm_smooth : ContMDiff 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
      𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) ω (graphChartAt (𝕜 := ℝ) hle σ).symm :=
    contMDiff_graphChartAt_symm hle σ ω
  have hev : ((graphChartAt (𝕜 := ℝ) hle σ).symm ∘ coord) =ᶠ[𝓝 u₀]
      (RealProjectiveSpace.homeomorphFiniteGrassmannian n ∘ RealProjectiveSpace.mk n) := by
    filter_upwards [hU_open.mem_nhds hu₀_mem] with u (hu : (u : E).ofLp j₀ ≠ 0)
    have hunit := hunit_of_ne u hu
    have hchart : graphChartAt (𝕜 := ℝ) hle σ (frameSpan (frm u)) = coord u := by
      rw [graphChartAt_frameSpan hle σ (frm u) hunit]
      ext i k
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      have hinv1 : (Matrix.of fun a j : Fin 1 ↦
          (frm u).val a (finCongr (Nat.add_sub_of_le hle) (σ (Fin.castAdd (n + 1 - 1) j))))⁻¹ 0 0 =
          ((u : E).ofLp j₀)⁻¹ := by
        rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one, Matrix.smul_apply,
          Matrix.one_apply_eq, Matrix.of_apply, hfrm_apply, hσ0, Ring.inverse_eq_inv',
          smul_eq_mul, mul_one]
      rw [hinv1, Matrix.of_apply, hfrm_apply]
    simp only [Function.comp_apply,
      RealProjectiveSpace.homeomorphFiniteGrassmannian_mk_eq_frameSpan, ← hchart]
    exact (graphChartAt (𝕜 := ℝ) hle σ).left_inv (hmem_src u hu)
  exact (hsymm_smooth.contMDiffAt.comp u₀ hcoord_smooth).congr_of_eventuallyEq hev.symm

/-- `RealProjectiveSpace.homeomorphFiniteGrassmannian n` is analytic (`C^ω`) from
`RealProjectiveSpace n` to `finiteGrassmannian ℝ 1 (n + 1)`. -/
theorem contMDiff_homeomorphFiniteGrassmannian (n : ℕ) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) ω
      (RealProjectiveSpace.homeomorphFiniteGrassmannian n) := by
  intro p
  obtain ⟨u₀, rfl⟩ := RealProjectiveSpace.mk_surjective n p
  exact ((RealProjectiveSpace.isLocalDiffeomorph_mk n u₀).contMDiffAt_comp_iff le_rfl).mp
    (contMDiffAt_homeomorphFiniteGrassmannian_comp_mk n u₀)

private theorem projectorEuclidean_homeomorphFiniteGrassmannian_mk {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (p : Fin (n + 1) × Fin (n + 1)) :
    (projectorEuclidean
        (RealProjectiveSpace.homeomorphFiniteGrassmannian n (RealProjectiveSpace.mk n u))).ofLp p =
      (u : EuclideanSpace ℝ (Fin (n + 1))).ofLp p.1 *
        (u : EuclideanSpace ℝ (Fin (n + 1))).ofLp p.2 := by
  rw [projectorEuclidean_apply, starProjectionMap_homeomorphFiniteGrassmannian_mk]
  have h1 : ⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
      EuclideanSpace.basisFun (Fin (n + 1)) ℝ p.2⟫ =
      (u : EuclideanSpace ℝ (Fin (n + 1))).ofLp p.2 := by
    rw [real_inner_comm]
    simp [EuclideanSpace.basisFun_apply]
  have h2 : ⟪EuclideanSpace.basisFun (Fin (n + 1)) ℝ p.1,
      (u : EuclideanSpace ℝ (Fin (n + 1)))⟫ =
      (u : EuclideanSpace ℝ (Fin (n + 1))).ofLp p.1 := by
    simp [EuclideanSpace.basisFun_apply]
  rw [inner_smul_right, h1, h2, mul_comm]

private def coordCLM {N : ℕ} (i : Fin N) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).toContinuousLinearMap

private theorem coordCLM_apply {N : ℕ} (i : Fin N) (y : EuclideanSpace ℝ (Fin N)) :
    coordCLM i y = y.ofLp i :=
  rfl

private def entryCLM {N : ℕ} (p : Fin N × Fin N) :
    EuclideanSpace ℝ (Fin N × Fin N) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin N ↦ ℝ) p).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × Fin N ↦ ℝ)).toContinuousLinearMap

private theorem entryCLM_apply {N : ℕ} (p : Fin N × Fin N)
    (M : EuclideanSpace ℝ (Fin N × Fin N)) :
    entryCLM p M = M.ofLp p :=
  rfl

private theorem mvfderiv_projectorEuclidean_comp_mk_apply {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v : TangentSpace (𝓡 n) u) (p : Fin (n + 1) × Fin (n + 1)) :
    (mvfderiv (𝓡 n)
      (projectorEuclidean ∘ RealProjectiveSpace.homeomorphFiniteGrassmannian n ∘
        RealProjectiveSpace.mk n) u v).ofLp p =
      (u : EuclideanSpace ℝ (Fin (n + 1))).ofLp p.2 *
        (mvfderiv (𝓡 n)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) u v).ofLp p.1 +
      (u : EuclideanSpace ℝ (Fin (n + 1))).ofLp p.1 *
        (mvfderiv (𝓡 n)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) u v).ofLp p.2 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.sphere (0 : E) 1
  have hmk : MDifferentiableAt (𝓡 n) (𝓡 n) (RealProjectiveSpace.mk n) u :=
    (RealProjectiveSpace.isLocalDiffeomorph_mk n u).mdifferentiableAt (by simp)
  have hrp : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
      (RealProjectiveSpace.homeomorphFiniteGrassmannian n) (RealProjectiveSpace.mk n u) :=
    (contMDiff_homeomorphFiniteGrassmannian n _).mdifferentiableAt (by simp)
  have hP : MDifferentiableAt 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)))
      (projectorEuclidean (r := 1) (N := n + 1))
      (RealProjectiveSpace.homeomorphFiniteGrassmannian n (RealProjectiveSpace.mk n u)) :=
    (contMDiff_projectorEuclidean _).mdifferentiableAt (by simp)
  have hg_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)))
      (projectorEuclidean ∘ RealProjectiveSpace.homeomorphFiniteGrassmannian n ∘
        RealProjectiveSpace.mk n) u :=
    hP.comp u (hrp.comp u hmk)
  have hcoe : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : S → E) u :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  let φ : E → ℝ := fun y ↦ coordCLM p.1 y * coordCLM p.2 y
  have hφ : HasFDerivAt φ
      (coordCLM p.1 (u : E) • coordCLM p.2 + coordCLM p.2 (u : E) • coordCLM p.1) (u : E) :=
    (coordCLM p.1).hasFDerivAt.mul (coordCLM p.2).hasFDerivAt
  have hcomp_p : entryCLM p ∘
      (projectorEuclidean ∘ RealProjectiveSpace.homeomorphFiniteGrassmannian n ∘
        RealProjectiveSpace.mk n) =
      φ ∘ ((↑) : S → E) := by
    ext w
    exact projectorEuclidean_homeomorphFiniteGrassmannian_mk w p
  have hlhs := (entryCLM p).mvfderiv_comp_apply hg_diff v
  rw [entryCLM_apply] at hlhs
  rw [← hlhs, hcomp_p, TauCeti.mvfderiv_comp_apply_of_differentiableAt hφ.differentiableAt hcoe v,
    hφ.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [coordCLM_apply, coordCLM_apply, coordCLM_apply, coordCLM_apply]
  ring

/-- Differential inner-product identity: the pullback of `grassmannianMetric 1 (n + 1)` along
`RealProjectiveSpace.homeomorphFiniteGrassmannian n ∘ RealProjectiveSpace.mk n` equals the round
inner product on `Sⁿ`. -/
theorem inner_mfderiv_homeomorphFiniteGrassmannian_mk {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v w : TangentSpace (𝓡 n) u) :
    (grassmannianMetric 1 (n + 1)).inner
        (RealProjectiveSpace.homeomorphFiniteGrassmannian n (RealProjectiveSpace.mk n u))
        (mfderiv (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
          (RealProjectiveSpace.homeomorphFiniteGrassmannian n)
          (RealProjectiveSpace.mk n u) (mfderiv (𝓡 n) (𝓡 n) (RealProjectiveSpace.mk n) u v))
        (mfderiv (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
          (RealProjectiveSpace.homeomorphFiniteGrassmannian n)
          (RealProjectiveSpace.mk n u) (mfderiv (𝓡 n) (𝓡 n) (RealProjectiveSpace.mk n) u w)) =
      inner ℝ v w := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.sphere (0 : E) 1
  have hmk : MDifferentiableAt (𝓡 n) (𝓡 n) (RealProjectiveSpace.mk n) u :=
    ((RealProjectiveSpace.isLocalDiffeomorph_mk n u).mdifferentiableAt (by simp))
  have hrp : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
      (RealProjectiveSpace.homeomorphFiniteGrassmannian n) (RealProjectiveSpace.mk n u) :=
    (contMDiff_homeomorphFiniteGrassmannian n
      (RealProjectiveSpace.mk n u)).mdifferentiableAt (by simp)
  have hP : MDifferentiableAt 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)))
      (projectorEuclidean (r := 1) (N := n + 1))
      (RealProjectiveSpace.homeomorphFiniteGrassmannian n (RealProjectiveSpace.mk n u)) :=
    (contMDiff_projectorEuclidean _).mdifferentiableAt (by simp)
  have hchain (z : TangentSpace (𝓡 n) u) :
      mvfderiv 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) (projectorEuclidean (r := 1) (N := n + 1))
          (RealProjectiveSpace.homeomorphFiniteGrassmannian n (RealProjectiveSpace.mk n u))
          (mfderiv (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
            (RealProjectiveSpace.homeomorphFiniteGrassmannian n)
            (RealProjectiveSpace.mk n u)
            (mfderiv (𝓡 n) (𝓡 n) (RealProjectiveSpace.mk n) u z)) =
        mvfderiv (𝓡 n)
          (projectorEuclidean ∘ RealProjectiveSpace.homeomorphFiniteGrassmannian n ∘
            RealProjectiveSpace.mk n) u z := by
    have h1 := mfderiv_comp_apply u hrp hmk z
    have h2 := mvfderiv_comp_apply u hP (hrp.comp u hmk) z
    exact (congrArg _ h1.symm).trans h2.symm
  rw [grassmannianMetric_inner_eq_half_projector, hchain v, hchain w]
  let dv : E := mvfderiv (𝓡 n) ((↑) : S → E) u v
  let dw : E := mvfderiv (𝓡 n) ((↑) : S → E) u w
  have horth_v : ∑ i : Fin (n + 1), (u : E).ofLp i * dv.ofLp i = 0 := by
    have h0 := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere u v
    rw [PiLp.inner_apply] at h0
    have hcongr : (∑ i : Fin (n + 1), (u : E).ofLp i * dv.ofLp i) =
        ∑ i : Fin (n + 1), inner ℝ ((u : E).ofLp i) (dv.ofLp i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      exact mul_comm _ _
    exact hcongr.trans h0
  have horth_w : ∑ i : Fin (n + 1), (u : E).ofLp i * dw.ofLp i = 0 := by
    have h0 := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere u w
    rw [PiLp.inner_apply] at h0
    have hcongr : (∑ i : Fin (n + 1), (u : E).ofLp i * dw.ofLp i) =
        ∑ i : Fin (n + 1), inner ℝ ((u : E).ofLp i) (dw.ofLp i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      exact mul_comm _ _
    exact hcongr.trans h0
  have hu_sq : ∑ i : Fin (n + 1), (u : E).ofLp i * (u : E).ofLp i = 1 := by
    have hnorm : ‖(u : E)‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp u.property, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    have hcongr : (∑ i : Fin (n + 1), (u : E).ofLp i * (u : E).ofLp i) =
        ∑ i : Fin (n + 1), ‖(u : E).ofLp i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    exact hcongr.trans hnorm
  have hvw_sum : inner ℝ v w = ∑ i : Fin (n + 1), dv.ofLp i * dw.ofLp i := by
    rw [TauCeti.inner_tangentSpace_sphere, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    exact mul_comm _ _
  have hfrob :
      inner ℝ
        (mvfderiv (𝓡 n)
          (projectorEuclidean ∘ RealProjectiveSpace.homeomorphFiniteGrassmannian n ∘
            RealProjectiveSpace.mk n) u v)
        (mvfderiv (𝓡 n)
          (projectorEuclidean ∘ RealProjectiveSpace.homeomorphFiniteGrassmannian n ∘
            RealProjectiveSpace.mk n) u w) =
      2 * inner ℝ v w := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    have hterm (i j : Fin (n + 1)) :
        inner ℝ
          ((mvfderiv (𝓡 n)
            (projectorEuclidean ∘ RealProjectiveSpace.homeomorphFiniteGrassmannian n ∘
              RealProjectiveSpace.mk n) u v).ofLp (i, j))
          ((mvfderiv (𝓡 n)
            (projectorEuclidean ∘ RealProjectiveSpace.homeomorphFiniteGrassmannian n ∘
              RealProjectiveSpace.mk n) u w).ofLp (i, j)) =
          ((u : E).ofLp j * (u : E).ofLp j) * (dv.ofLp i * dw.ofLp i) +
            ((u : E).ofLp j * dv.ofLp j) * ((u : E).ofLp i * dw.ofLp i) +
            ((u : E).ofLp i * dv.ofLp i) * ((u : E).ofLp j * dw.ofLp j) +
            ((u : E).ofLp i * (u : E).ofLp i) * (dv.ofLp j * dw.ofLp j) := by
      rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        mvfderiv_projectorEuclidean_comp_mk_apply,
        mvfderiv_projectorEuclidean_comp_mk_apply]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ((u : E).ofLp j * (u : E).ofLp j) * (dv.ofLp i * dw.ofLp i)) = inner ℝ v w := by
      simp_rw [← Finset.sum_mul, hu_sq, one_mul, hvw_sum]
    have hs2 : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ((u : E).ofLp j * dv.ofLp j) * ((u : E).ofLp i * dw.ofLp i)) = 0 := by
      simp_rw [← Finset.sum_mul, horth_v, zero_mul, Finset.sum_const_zero]
    have hs3 : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ((u : E).ofLp i * dv.ofLp i) * ((u : E).ofLp j * dw.ofLp j)) = 0 := by
      simp_rw [← Finset.mul_sum, horth_w, mul_zero, Finset.sum_const_zero]
    have hs4 : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ((u : E).ofLp i * (u : E).ofLp i) * (dv.ofLp j * dw.ofLp j)) = inner ℝ v w := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hu_sq, one_mul, hvw_sum]
    rw [hs1, hs2, hs3, hs4]
    ring
  rw [hfrob]
  ring

end TauCeti.finiteGrassmannian

namespace Grassmannian

open TauCeti TauCeti.finiteGrassmannian

private theorem contMDiff_realProjectiveWithMetricEquiv (n : ℕ) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) ω (realProjectiveWithMetricEquiv n) := by
  have heq : ⇑(realProjectiveWithMetricEquiv n) =
      TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) ∘
        RealProjectiveSpace.homeomorphFiniteGrassmannian n ∘ TauCeti.WithMetric.ofWithMetric :=
    funext (realProjectiveWithMetricEquiv_apply n)
  rw [heq]
  exact TauCeti.WithMetric.contMDiff_toWithMetric.comp
    ((contMDiff_homeomorphFiniteGrassmannian n).comp TauCeti.WithMetric.contMDiff_ofWithMetric)

private theorem inner_mfderiv_realProjectiveWithMetricEquiv (n : ℕ)
    (p : TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n))
    (v w : TangentSpace (𝓡 n) p) :
    inner ℝ
      (mfderiv (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) (realProjectiveWithMetricEquiv n) p v)
      (mfderiv (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) (realProjectiveWithMetricEquiv n) p w) =
      inner ℝ v w := by
  obtain ⟨u, hu_eq⟩ := RealProjectiveSpace.surjective_projWithMetric n p
  subst hu_eq
  have hloc_proj := RealProjectiveSpace.isLocalRiemannianIsometry_projWithMetric n
  obtain ⟨e, he⟩ := hloc_proj.exists_linearIsometryEquiv_eq_mfderiv u
  obtain ⟨v₀, rfl⟩ := e.surjective v
  obtain ⟨w₀, rfl⟩ := e.surjective w
  rw [he, he, hloc_proj.inner_mfderiv]
  have hproj_diff : MDifferentiableAt (𝓡 n) (𝓡 n) (RealProjectiveSpace.projWithMetric n) u :=
    hloc_proj.mdifferentiableAt u
  have heq_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
      (realProjectiveWithMetricEquiv n) (RealProjectiveSpace.projWithMetric n u) :=
    (contMDiff_realProjectiveWithMetricEquiv n _).mdifferentiableAt (by simp)
  have hmk_diff : MDifferentiableAt (𝓡 n) (𝓡 n) (RealProjectiveSpace.mk n) u :=
    (RealProjectiveSpace.isLocalDiffeomorph_mk n u).mdifferentiableAt (by simp)
  have hrp_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
      (RealProjectiveSpace.homeomorphFiniteGrassmannian n) (RealProjectiveSpace.mk n u) :=
    (contMDiff_homeomorphFiniteGrassmannian n _).mdifferentiableAt (by simp)
  have hcomp_eq :
      TauCeti.WithMetric.ofWithMetric ∘
        realProjectiveWithMetricEquiv n ∘ RealProjectiveSpace.projWithMetric n =
      RealProjectiveSpace.homeomorphFiniteGrassmannian n ∘ RealProjectiveSpace.mk n := by
    ext x
    simp [RealProjectiveSpace.ofWithMetric_projWithMetric]
  have hvec (z : TangentSpace (𝓡 n) u) :
      mfderiv 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
        TauCeti.WithMetric.ofWithMetric
        (realProjectiveWithMetricEquiv n (RealProjectiveSpace.projWithMetric n u))
        (mfderiv (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) (realProjectiveWithMetricEquiv n)
          (RealProjectiveSpace.projWithMetric n u)
          (mfderiv (𝓡 n) (𝓡 n) (RealProjectiveSpace.projWithMetric n) u z)) =
      mfderiv (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
        (RealProjectiveSpace.homeomorphFiniteGrassmannian n)
        (RealProjectiveSpace.mk n u)
        (mfderiv (𝓡 n) (𝓡 n) (RealProjectiveSpace.mk n) u z) := by
    have hof_diff : MDifferentiableAt 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
        𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
        TauCeti.WithMetric.ofWithMetric
        (realProjectiveWithMetricEquiv n (RealProjectiveSpace.projWithMetric n u)) :=
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric _).mdifferentiableAt
    have hlhs :
        mfderiv (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
          (TauCeti.WithMetric.ofWithMetric ∘
            realProjectiveWithMetricEquiv n ∘ RealProjectiveSpace.projWithMetric n) u z =
        mfderiv 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
          TauCeti.WithMetric.ofWithMetric
          (realProjectiveWithMetricEquiv n (RealProjectiveSpace.projWithMetric n u))
          (mfderiv (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) (realProjectiveWithMetricEquiv n)
            (RealProjectiveSpace.projWithMetric n u)
            (mfderiv (𝓡 n) (𝓡 n) (RealProjectiveSpace.projWithMetric n) u z)) :=
      (mfderiv_comp_apply u hof_diff (heq_diff.comp u hproj_diff) z).trans
        (congrArg _ (mfderiv_comp_apply u heq_diff hproj_diff z))
    rw [← hlhs, hcomp_eq]
    exact mfderiv_comp_apply u hrp_diff hmk_diff z
  have hbase :
      (realProjectiveWithMetricEquiv n (RealProjectiveSpace.projWithMetric n u)).ofWithMetric =
        RealProjectiveSpace.homeomorphFiniteGrassmannian n (RealProjectiveSpace.mk n u) :=
    congrFun hcomp_eq u
  rw [TauCeti.WithMetric.inner_def, hvec v₀, hvec w₀, hbase]
  exact inner_mfderiv_homeomorphFiniteGrassmannian_mk u v₀ w₀

private theorem isLocalDiffeomorph_realProjectiveWithMetricEquiv (n : ℕ) :
    IsLocalDiffeomorph (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) ∞
      (realProjectiveWithMetricEquiv n) := by
  refine TauCeti.isLocalDiffeomorph_of_mfderiv_eq
    ((contMDiff_realProjectiveWithMetricEquiv n).of_le le_top) (by simp) fun p ↦ ?_
  let L := mfderiv (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) (realProjectiveWithMetricEquiv n) p
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv ↦ ?_
    have hinner := inner_mfderiv_realProjectiveWithMetricEquiv n p v v
    rw [hv, inner_zero_left] at hinner
    exact inner_self_eq_zero.1 hinner.symm
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) p) =
      Module.finrank ℝ
        (TangentSpace 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) (realProjectiveWithMetricEquiv n p)) := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      Module.finrank ℝ (Fin 1 → Fin (n + 1 - 1) → ℝ)
    rw [finrank_euclideanSpace_fin, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, one_smul, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Module.finrank_self, smul_eq_mul,
      mul_one, Nat.add_sub_cancel]
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) p) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have : FiniteDimensional ℝ
      (TangentSpace 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) (realProjectiveWithMetricEquiv n p)) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin 1 → Fin (n + 1 - 1) → ℝ))
  refine ⟨(LinearMap.linearEquivOfInjective L.toLinearMap hinj hdim).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v ↦ LinearMap.linearEquivOfInjective_apply hinj hdim v⟩

/-- Canonical smooth Riemannian isometry between `(RealProjectiveSpace n, roundMetric n)` and
`(finiteGrassmannian ℝ 1 (n + 1), grassmannianMetric 1 (n + 1))`. -/
def realProjectiveRiemannianIsometry (n : ℕ) :
    TauCeti.RiemannianIsometry (𝓡 n) 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
      (TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n))
      (TauCeti.WithMetric (grassmannianMetric 1 (n + 1))) where
  toDiffeomorph := (isLocalDiffeomorph_realProjectiveWithMetricEquiv n).diffeomorphOfBijective
    (realProjectiveWithMetricEquiv n).bijective
  inner_mfderiv' p v w := by
    rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]
    exact inner_mfderiv_realProjectiveWithMetricEquiv n p v w

/-- Underlying forward map of `realProjectiveRiemannianIsometry n`. -/
@[simp]
theorem coe_realProjectiveRiemannianIsometry (n : ℕ) :
    ⇑(realProjectiveRiemannianIsometry n) = ⇑(realProjectiveWithMetricEquiv n) := by
  change ⇑(realProjectiveRiemannianIsometry n).toDiffeomorph = _
  simp [realProjectiveRiemannianIsometry]

/-- Evaluating `realProjectiveRiemannianIsometry n` on `projWithMetric n u` yields the metric-copy
point of `ofUnitVec u`. -/
@[simp, grind =]
theorem realProjectiveRiemannianIsometry_projWithMetric_eq_ofUnitVec (n : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    realProjectiveRiemannianIsometry n (RealProjectiveSpace.projWithMetric n u) =
      TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1))
        (ofUnitVec (u : EuclideanSpace ℝ (Fin (n +
            1))) (mem_sphere_zero_iff_norm.mp u.property)) := by
  rw [coe_realProjectiveRiemannianIsometry, realProjectiveWithMetricEquiv_apply,
    RealProjectiveSpace.ofWithMetric_projWithMetric,
    homeomorphFiniteGrassmannian_mk_eq_ofUnitVec]

/-- Evaluating `(realProjectiveRiemannianIsometry n).symm` on `ofUnitVec u hu` recovers
`projWithMetric n ⟨u, ...⟩`. -/
@[simp, grind =]
theorem realProjectiveRiemannianIsometry_symm_ofUnitVec {n : ℕ}
    (u : EuclideanSpace ℝ (Fin (n + 1))) (hu : ‖u‖ = 1) :
    (realProjectiveRiemannianIsometry n).symm
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec u hu)) =
      RealProjectiveSpace.projWithMetric n ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ := by
  have heq := realProjectiveRiemannianIsometry_projWithMetric_eq_ofUnitVec n
    ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  have hsymm := congrArg (realProjectiveRiemannianIsometry n).symm heq
  rw [TauCeti.RiemannianIsometry.symm_apply_apply] at hsymm
  exact hsymm.symm

end Grassmannian

/-! ### 2. Geodesic Distance, Diameter, and Chordal vs. Geodesic Comparison on `Gr(1, n + 1)` -/

namespace TauCeti.finiteGrassmannian

open Grassmannian

private theorem min_arccos_neg (c : ℝ) :
    min (Real.arccos c) (Real.arccos (-c)) = Real.arccos |c| := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, Real.arccos_neg, min_eq_left_iff]
    linarith [Real.arccos_le_pi_div_two.mpr hc]
  · rw [abs_of_nonpos hc, Real.arccos_neg, min_eq_right_iff]
    have hnc : 0 ≤ -c := by linarith
    have hle := Real.arccos_le_pi_div_two.mpr hnc
    rw [Real.arccos_neg] at hle
    linarith

/-- Closed-form Riemannian extended distance on `Gr(1, n + 1)` (`1 ≤ n`) between unit-vector lines:
`riemannianEDist p q = ENNReal.ofReal (arccos |⟪u, v⟫|)`. -/
theorem riemannianEDist_ofUnitVec {n : ℕ} (hn : 1 ≤ n)
    {u v : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Manifold.riemannianEDist 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec u hu))
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec v hv)) =
      ENNReal.ofReal (Real.arccos |⟪u, v⟫|) := by
  let su : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  let sv : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  have hp : TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec u hu) =
      realProjectiveRiemannianIsometry n (RealProjectiveSpace.projWithMetric n su) :=
    (realProjectiveRiemannianIsometry_projWithMetric_eq_ofUnitVec n su).symm
  have hq : TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec v hv) =
      realProjectiveRiemannianIsometry n (RealProjectiveSpace.projWithMetric n sv) :=
    (realProjectiveRiemannianIsometry_projWithMetric_eq_ofUnitVec n sv).symm
  rw [hp, hq, (realProjectiveRiemannianIsometry n).riemannianEDist_eq,
    RealProjectiveSpace.riemannianEDist_projWithMetric_eq_min,
    TauCeti.Manifold.riemannianEDist_sphere_eq_arccos hn,
    TauCeti.Manifold.riemannianEDist_sphere_eq_arccos hn]
  have hneg : ((-sv : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1))) = -v := rfl
  have hcoe_u : (su : EuclideanSpace ℝ (Fin (n + 1))) = u := rfl
  have hcoe_v : (sv : EuclideanSpace ℝ (Fin (n + 1))) = v := rfl
  rw [hcoe_u, hcoe_v, hneg, inner_neg_right, ← ENNReal.ofReal_min, min_arccos_neg]

/-- Closed-form Riemannian distance on `Gr(1, n + 1)` (`1 ≤ n`) between unit-vector lines:
`dist p q = arccos |⟪u, v⟫|`. -/
theorem dist_ofUnitVec {n : ℕ} (hn : 1 ≤ n)
    {u v : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let ms := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
      (TauCeti.WithMetric (grassmannianMetric 1 (n + 1)))
    @dist _ ms.toDist
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec u hu))
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec v hv)) =
      Real.arccos |⟪u, v⟫| := by
  intro ms
  let p := TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec u hu)
  let q := TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec v hv)
  have h := @edist_dist _ ms.toPseudoMetricSpace p q
  change Manifold.riemannianEDist 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ) p q = _ at h
  rw [riemannianEDist_ofUnitVec hn hu hv] at h
  have hfin := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (Real.arccos_nonneg _),
    ENNReal.toReal_ofReal (@dist_nonneg _ ms.toPseudoMetricSpace p q)] at hfin
  exact hfin.symm

private theorem exists_ofUnitVec_eq {N : ℕ} (V : finiteGrassmannian ℝ 1 N) :
    ∃ (u : EuclideanSpace ℝ (Fin N)) (hu : ‖u‖ = 1), ofUnitVec u hu = V := by
  obtain ⟨f, rfl⟩ := frameSpan_toFullRankFrame_surjective V
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (f.val 0)
  have hu : ‖u‖ = 1 := f.property.1 0
  refine ⟨u, hu, ?_⟩
  rw [ofUnitVec_def]
  congr 1
  refine Subtype.ext <| funext fun i ↦ ?_
  rw [finiteOrthonormalFrame.coe_toFullRankFrame, finiteOrthonormalFrame.coe_toFullRankFrame,
    Subsingleton.elim i 0]

end TauCeti.finiteGrassmannian

namespace Grassmannian

open TauCeti TauCeti.finiteGrassmannian

/-- For `1 ≤ n`, the Riemannian diameter of `Gr(1, n + 1)` with `grassmannianMetric 1 (n + 1)`
equals `π / 2`. -/
theorem diam_grassmannian_one_eq_half_pi {n : ℕ} (hn : 1 ≤ n) :
    @Metric.diam (TauCeti.WithMetric (grassmannianMetric 1 (n + 1)))
      (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
        (TauCeti.WithMetric (grassmannianMetric 1 (n + 1)))).toPseudoMetricSpace
      Set.univ = Real.pi / 2 := by
  let ms := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
    (TauCeti.WithMetric (grassmannianMetric 1 (n + 1)))
  let i₀ : Fin (n + 1) := ⟨0, by omega⟩
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  let u₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single i₀ 1
  let u₁ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single i₁ 1
  have hu₀ : ‖u₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 i₀
  have hu₁ : ‖u₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 i₁
  let p₀ := TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec u₀ hu₀)
  let p₁ := TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec u₁ hu₁)
  have hpq : @dist _ ms.toDist p₀ p₁ = Real.pi / 2 := by
    rw [dist_ofUnitVec hn hu₀ hu₁]
    have hxy : ⟪u₀, u₁⟫ = 0 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).2 (by simp [i₀, i₁])
    rw [hxy, abs_zero, Real.arccos_zero]
  refine le_antisymm ?_ ?_
  · refine @Metric.diam_le_of_forall_dist_le _ Set.univ ms.toPseudoMetricSpace (Real.pi / 2)
      (by positivity) fun a _ b _ ↦ ?_
    obtain ⟨u, hu, hau⟩ := exists_ofUnitVec_eq a.ofWithMetric
    obtain ⟨v, hv, hbv⟩ := exists_ofUnitVec_eq b.ofWithMetric
    have ha : a = TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1))
        (ofUnitVec u hu) := by
      rw [hau, TauCeti.WithMetric.toWithMetric_ofWithMetric]
    have hb : b = TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1))
        (ofUnitVec v hv) := by
      rw [hbv, TauCeti.WithMetric.toWithMetric_ofWithMetric]
    rw [ha, hb, dist_ofUnitVec hn hu hv]
    exact Real.arccos_le_pi_div_two.mpr (abs_nonneg _)
  · rw [← hpq]
    let _ := ms.toPseudoMetricSpace
    exact Metric.dist_le_diam_of_mem
      (@isCompact_univ _ ms.toUniformSpace.toTopologicalSpace _).isBounded
      (mem_univ p₀) (mem_univ p₁)

end Grassmannian

namespace TauCeti.finiteGrassmannian

open Grassmannian

/-- Exact sine law on `Gr(1, n + 1)` (`1 ≤ n`): for unit vectors `u, v`, the chordal distance
equals the sine of the intrinsic Riemannian geodesic distance. -/
theorem chordalDist_ofUnitVec_eq_sin_dist {n : ℕ} (hn : 1 ≤ n)
    {u v : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let ms := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
      (TauCeti.WithMetric (grassmannianMetric 1 (n + 1)))
    chordalDist (ofUnitVec u hu) (ofUnitVec v hv) =
      Real.sin (@dist _ ms.toDist
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec u hu))
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec v hv))) := by
  intro ms
  rw [dist_ofUnitVec hn hu hv, Real.sin_arccos, chordalDist_ofUnitVec_eq_sqrt_one_sub_sq hu hv,
    Real.norm_eq_abs]

/-- Sharp upper bound on `Gr(1, n + 1)` (`1 ≤ n`): the chordal distance is bounded above by the
intrinsic Riemannian geodesic distance. -/
theorem chordalDist_le_dist_grassmannian_one {n : ℕ} (hn : 1 ≤ n)
    (V W : finiteGrassmannian ℝ 1 (n + 1)) :
    let ms := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
      (TauCeti.WithMetric (grassmannianMetric 1 (n + 1)))
    chordalDist V W ≤
      @dist _ ms.toDist
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) V)
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) W) := by
  intro ms
  obtain ⟨u, hu, rfl⟩ := exists_ofUnitVec_eq V
  obtain ⟨v, hv, rfl⟩ := exists_ofUnitVec_eq W
  rw [chordalDist_ofUnitVec_eq_sin_dist hn hu hv]
  exact Real.sin_le (@dist_nonneg _ ms.toPseudoMetricSpace _ _)

/-- Strict chordal-vs-geodesic comparison on `Gr(1, n + 1)` (`1 ≤ n`): for distinct lines `V ≠ W`,
`chordalDist V W < dist p q`. -/
theorem chordalDist_lt_dist_grassmannian_one {n : ℕ} (hn : 1 ≤ n)
    {V W : finiteGrassmannian ℝ 1 (n + 1)} (hVW : V ≠ W) :
    let ms := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, Fin 1 → Fin (n + 1 - 1) → ℝ)
      (TauCeti.WithMetric (grassmannianMetric 1 (n + 1)))
    chordalDist V W <
      @dist _ ms.toDist
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) V)
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) W) := by
  intro ms
  obtain ⟨u, hu, rfl⟩ := exists_ofUnitVec_eq V
  obtain ⟨v, hv, rfl⟩ := exists_ofUnitVec_eq W
  have hpq : TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec u hu) ≠
      TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec v hv) :=
    fun h ↦ hVW ((TauCeti.WithMetric.toWithMetric_inj (grassmannianMetric 1 (n + 1))).1 h)
  have hpos : 0 < @dist _ ms.toDist
      (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec u hu))
      (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 (n + 1)) (ofUnitVec v hv)) :=
    @dist_pos _ ms _ _ |>.2 hpq
  rw [chordalDist_ofUnitVec_eq_sin_dist hn hu hv]
  exact Real.sin_lt hpos

end TauCeti.finiteGrassmannian

namespace Grassmannian

open TauCeti TauCeti.finiteGrassmannian

/-- Concrete witness on `Gr(1, 2)`: the two coordinate axes have `dist = π / 2` and
`chordalDist = 1`, witnessing `0 < chordalDist < dist`. -/
theorem exists_chordalDist_lt_dist_grassmannian_one_two :
    let ms := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
      (TauCeti.WithMetric (grassmannianMetric 1 2))
    ∃ V W : finiteGrassmannian ℝ 1 2,
      V ≠ W ∧
      chordalDist V W = 1 ∧
      @dist _ ms.toDist
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) V)
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) W) = Real.pi / 2 ∧
      0 < @dist _ ms.toDist
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) V)
        (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) W) ∧
      chordalDist V W <
        @dist _ ms.toDist
          (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) V)
          (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) W) := by
  intro ms
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hv : ‖v‖ = 1 := by simp [v]
  let V : finiteGrassmannian ℝ 1 2 := ofUnitVec u hu
  let W : finiteGrassmannian ℝ 1 2 := ofUnitVec v hv
  have hchord : chordalDist V W = 1 := chordalDist_e0_e1_eq_one
  have hVW : V ≠ W := chordalDist_pos_iff.1 (by linarith)
  have hdist : @dist _ ms.toDist
      (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) V)
      (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) W) = Real.pi / 2 := by
    rw [dist_ofUnitVec le_rfl hu hv]
    have hinner : ⟪u, v⟫ = 0 := by
      simp [u, v]
    rw [hinner, abs_zero, Real.arccos_zero]
  refine ⟨V, W, hVW, hchord, hdist, ?_, chordalDist_lt_dist_grassmannian_one le_rfl hVW⟩
  rw [hdist]
  positivity

end Grassmannian

end
