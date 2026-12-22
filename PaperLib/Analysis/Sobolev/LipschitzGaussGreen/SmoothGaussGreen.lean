module

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic

import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Exact Smooth Gauss–Green Identities on Bounded Lipschitz Domains

This module establishes exact smooth $C^1(U)$ Gauss–Green divergence and integration-by-parts
identities on bounded Lipschitz domains $\Omega \subset \mathbb{R}^d$
($U \supseteq \overline{\Omega}$ open), both against `(d - 1)`-dimensional Euclidean Hausdorff
measure `μHE[d - 1]` and against `TauCeti.PDE.euclideanSurfaceMeasure Ω` restricted to the reduced
boundary:

1. **Vector-divergence identity**:
   `MeasureTheory.IsBoundedLipschitzDomain.integral_trace_fderiv_eq_integral_inner_outerNormal`
   and its `euclideanSurfaceMeasure` and global $C^1(\mathbb{R}^d)$ variants.
2. **Directional and coordinate partial-derivative identities**:
   `MeasureTheory.IsBoundedLipschitzDomain.integral_fderiv_apply_eq_integral_inner_outerNormal`
   and `MeasureTheory.IsBoundedLipschitzDomain.integral_fderiv_single_eq_integral_outerNormal`.
3. **Product integration-by-parts identities and witness**:
   `MeasureTheory.IsBoundedLipschitzDomain.integral_fderiv_mul_add_eq_integral_inner_outerNormal`,
   `MeasureTheory.IsBoundedLipschitzDomain.integral_fderiv_mul_add_single_eq_integral_outerNormal`,
   and `MeasureTheory.ball_fin_two_smooth_gauss_green_witness`.

## Main declarations

* `TauCeti.PDE.euclideanSurfaceMeasure_restrict_reducedBoundary`.
* `MeasureTheory.IsBoundedLipschitzDomain.integral_trace_fderiv_eq_integral_inner_outerNormal`
  (and `_surface`, `_of_contDiff`),
  `MeasureTheory.IsBoundedLipschitzDomain.integral_fderiv_apply_eq_integral_inner_outerNormal`
  (and `_surface`),
  `MeasureTheory.IsBoundedLipschitzDomain.integral_fderiv_single_eq_integral_outerNormal`
  (and `_surface`),
  `MeasureTheory.IsBoundedLipschitzDomain.integral_fderiv_mul_add_eq_integral_inner_outerNormal`
  (and `_surface`),
  `MeasureTheory.IsBoundedLipschitzDomain.integral_fderiv_mul_add_single_eq_integral_outerNormal`
  (and `_surface`),
  `MeasureTheory.ball_fin_two_smooth_gauss_green_witness`.

## References

* Christopher Wensrich, Sean Holman, William Lionheart, Matias Courdurier, Roxanne Jackson,
  *Uniqueness of solutions in high-energy x-ray based `eigenstrain tomography' and other inverse
  eigenstrain problems: Counter examples and necessary conditions for well-posedness*,
  arXiv:2512.10993 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace TauCeti.PDE

/-- Restricting `TauCeti.PDE.euclideanSurfaceMeasure Ω` to the reduced boundary recovers the
`(d - 1)`-dimensional Euclidean Hausdorff measure restricted to the reduced boundary. -/
theorem euclideanSurfaceMeasure_restrict_reducedBoundary {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    (euclideanSurfaceMeasure Ω).restrict
        (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) =
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) := by
  rw [euclideanSurfaceMeasure_def,
    Measure.restrict_restrict_of_subset TauCeti.reducedBoundary_subset_frontier]

end TauCeti.PDE

namespace MeasureTheory

section SmoothGaussGreen

open TauCeti TauCeti.PDE

/-- **Exact smooth Gauss–Green divergence identity on bounded Lipschitz domains.** For every
bounded Lipschitz domain `Ω ⊆ ℝ^d` and every `C¹` vector field `φ : ℝ^d → ℝ^d` on an open
neighborhood `U` of `closure Ω`, the volume integral of `tr(Dφ)` equals the reduced-boundary
integral of `⟪φ, ν_Ω⟫` against `μHE[d - 1]`. -/
theorem IsBoundedLipschitzDomain.integral_trace_fderiv_eq_integral_inner_outerNormal {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffOn ℝ 1 φ U) :
    ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
        ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
        ∂μHE[d - 1] := by
  let W := EuclideanSpace ℝ (Fin d)
  have hKc : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure (isBoundedLipschitzDomain_iff.mp hΩ).1.closure
  obtain ⟨χ, hχ, _, hχ1, hχc, hχU⟩ := hKc.exists_contDiff_cutoff hU hsub
  let φ' : W → W := fun x ↦ χ x • φ x
  have hφ' : ContDiff ℝ 1 φ' :=
    hφ.contDiff_smul_of_tsupport_subset hU (hχ.of_le (by simp)).contDiffOn hχU
  have h_eq_on : ∀ x ∈ closure Ω, φ' =ᶠ[𝓝 x] φ := fun x hx ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hχ1 hx)] with y hy
    simp [φ', show χ y = 1 from interior_subset hy]
  have hGG :=
    hΩ.hasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal
      hφ' hχc.smul_right (subset_univ _)
  rw [finrank_euclideanSpace_fin] at hGG
  have hLHS : ∫ x in Ω, LinearMap.trace ℝ W (fderiv ℝ φ x : W →ₗ[ℝ] W) =
      ∫ x in Ω, LinearMap.trace ℝ W (fderiv ℝ φ' x : W →ₗ[ℝ] W) :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
      rw [(h_eq_on x (subset_closure hx)).fderiv_eq]
  have hRHS : ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens W) Ω,
        ⟪φ' y, TauCeti.outerNormal volume (⊤ : Opens W) Ω y⟫_ℝ ∂μHE[d - 1] =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens W) Ω,
        ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens W) Ω y⟫_ℝ ∂μHE[d - 1] :=
    setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y hy ↦ by
      rw [(h_eq_on y (frontier_subset_closure (reducedBoundary_subset_frontier hy))).eq_of_nhds]
  exact hLHS.trans (hGG.trans hRHS)

/-- **Exact smooth Gauss–Green divergence identity against `euclideanSurfaceMeasure`.** -/
theorem IsBoundedLipschitzDomain.integral_trace_fderiv_eq_integral_inner_outerNormal_surface
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffOn ℝ 1 φ U) :
    ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
        ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  rw [hΩ.integral_trace_fderiv_eq_integral_inner_outerNormal hU hsub hφ,
    TauCeti.PDE.euclideanSurfaceMeasure_restrict_reducedBoundary]

/-- **Exact smooth Gauss–Green divergence identity for globally `C¹` vector fields.** -/
theorem IsBoundedLipschitzDomain.integral_trace_fderiv_eq_integral_inner_outerNormal_of_contDiff
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
        ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
        ∂μHE[d - 1] :=
  hΩ.integral_trace_fderiv_eq_integral_inner_outerNormal isOpen_univ (subset_univ _) hφ.contDiffOn

/-- **Exact smooth Gauss–Green directional-derivative identity on bounded Lipschitz domains.**
For every `C¹(U)` scalar function `f` on an open neighborhood `U ⊇ closure Ω` and direction `w`,
`∫_Ω Df(x)[w] = ∫_{∂*Ω} f(y) ⟪w, ν_Ω(y)⟫ dμHE[d - 1]`. -/
theorem IsBoundedLipschitzDomain.integral_fderiv_apply_eq_integral_inner_outerNormal {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∫ x in Ω, fderiv ℝ f x w =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
        f y * ⟪w, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
        ∂μHE[d - 1] := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ f x • w
  have hφ : ContDiffOn ℝ 1 φ U := hf.smul contDiffOn_const
  have hGG := hΩ.integral_trace_fderiv_eq_integral_inner_outerNormal hU hsub hφ
  have hLHS : ∫ x in Ω, fderiv ℝ f x w =
      ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    have hfx : DifferentiableAt ℝ f x :=
      (hf.differentiableOn one_ne_zero x (hsub (subset_closure hx))).differentiableAt
        (hU.mem_nhds (hsub (subset_closure hx)))
    have hfd : fderiv ℝ φ x = (fderiv ℝ f x).smulRight w :=
      (hfx.hasFDerivAt.smul_const w).fderiv
    rw [hfd]
    exact (LinearMap.trace_smulRight (fderiv ℝ f x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) w).symm
  have hRHS : (∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
        ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
        ∂μHE[d - 1]) =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
        f y * ⟪w, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
        ∂μHE[d - 1] := by
    refine setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y _ ↦ ?_
    simp [φ, real_inner_smul_left]
  exact hLHS.trans (hGG.trans hRHS)

/-- **Exact smooth Gauss–Green directional-derivative identity against
`euclideanSurfaceMeasure`.** -/
theorem IsBoundedLipschitzDomain.integral_fderiv_apply_eq_integral_inner_outerNormal_surface
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∫ x in Ω, fderiv ℝ f x w =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
        f y * ⟪w, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  rw [hΩ.integral_fderiv_apply_eq_integral_inner_outerNormal hU hsub hf w,
    TauCeti.PDE.euclideanSurfaceMeasure_restrict_reducedBoundary]

/-- **Exact smooth Gauss–Green coordinate partial-derivative identity on bounded Lipschitz
domains.** For every `C¹(U)` scalar function `f` on `U ⊇ closure Ω` and coordinate `i : Fin d`,
`∫_Ω ∂_i f = ∫_{∂*Ω} f(y) (ν_Ω(y))_i dμHE[d - 1]`. -/
theorem IsBoundedLipschitzDomain.integral_fderiv_single_eq_integral_outerNormal {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U) (i : Fin d) :
    ∫ x in Ω, fderiv ℝ f x (EuclideanSpace.single i 1) =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
        f y * TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y i
        ∂μHE[d - 1] := by
  have h := hΩ.integral_fderiv_apply_eq_integral_inner_outerNormal hU hsub hf
    (EuclideanSpace.single i 1)
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using h

/-- **Exact smooth Gauss–Green coordinate partial-derivative identity against
`euclideanSurfaceMeasure`.** -/
theorem IsBoundedLipschitzDomain.integral_fderiv_single_eq_integral_outerNormal_surface {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U) (i : Fin d) :
    ∫ x in Ω, fderiv ℝ f x (EuclideanSpace.single i 1) =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
        f y * TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y i
        ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  rw [hΩ.integral_fderiv_single_eq_integral_outerNormal hU hsub hf i,
    TauCeti.PDE.euclideanSurfaceMeasure_restrict_reducedBoundary]

/-- **Exact smooth Gauss–Green integration-by-parts identity for products** in a direction `w`. -/
theorem IsBoundedLipschitzDomain.integral_fderiv_mul_add_eq_integral_inner_outerNormal {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∫ x in Ω, (fderiv ℝ u x w * v x + u x * fderiv ℝ v x w) =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
        u y * v y * ⟪w, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
        ∂μHE[d - 1] := by
  have h := hΩ.integral_fderiv_apply_eq_integral_inner_outerNormal hU hsub (hu.mul hv) w
  have hLHS : ∫ x in Ω, (fderiv ℝ u x w * v x + u x * fderiv ℝ v x w) =
      ∫ x in Ω, fderiv ℝ (fun y ↦ u y * v y) x w := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    have hux : DifferentiableAt ℝ u x :=
      (hu.differentiableOn one_ne_zero x (hsub (subset_closure hx))).differentiableAt
        (hU.mem_nhds (hsub (subset_closure hx)))
    have hvx : DifferentiableAt ℝ v x :=
      (hv.differentiableOn one_ne_zero x (hsub (subset_closure hx))).differentiableAt
        (hU.mem_nhds (hsub (subset_closure hx)))
    rw [fderiv_fun_mul hux hvx]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  exact hLHS.trans h

/-- **Exact smooth Gauss–Green integration-by-parts identity for products against
`euclideanSurfaceMeasure`.** -/
theorem IsBoundedLipschitzDomain.integral_fderiv_mul_add_eq_integral_inner_outerNormal_surface
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∫ x in Ω, (fderiv ℝ u x w * v x + u x * fderiv ℝ v x w) =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
        u y * v y * ⟪w, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  rw [hΩ.integral_fderiv_mul_add_eq_integral_inner_outerNormal hU hsub hu hv w,
    TauCeti.PDE.euclideanSurfaceMeasure_restrict_reducedBoundary]

/-- **Exact smooth Gauss–Green integration-by-parts identity for products** in coordinate `i`. -/
theorem IsBoundedLipschitzDomain.integral_fderiv_mul_add_single_eq_integral_outerNormal {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    (i : Fin d) :
    ∫ x in Ω, (fderiv ℝ u x (EuclideanSpace.single i 1) * v x +
        u x * fderiv ℝ v x (EuclideanSpace.single i 1)) =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
        u y * v y * TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y i
        ∂μHE[d - 1] := by
  have h := hΩ.integral_fderiv_mul_add_eq_integral_inner_outerNormal hU hsub hu hv
    (EuclideanSpace.single i 1)
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using h

/-- **Exact smooth Gauss–Green integration-by-parts identity for products in coordinate `i`
against `euclideanSurfaceMeasure`.** -/
theorem IsBoundedLipschitzDomain.integral_fderiv_mul_add_single_eq_integral_outerNormal_surface
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    (i : Fin d) :
    ∫ x in Ω, (fderiv ℝ u x (EuclideanSpace.single i 1) * v x +
        u x * fderiv ℝ v x (EuclideanSpace.single i 1)) =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
        u y * v y * TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y i
        ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  rw [hΩ.integral_fderiv_mul_add_single_eq_integral_outerNormal hU hsub hu hv i,
    TauCeti.PDE.euclideanSurfaceMeasure_restrict_reducedBoundary]

/-- **Nontrivial witness on the planar unit ball**: for `f x = x 0` on `ball (0 : ℝ²) 1`, both
sides of the smooth Gauss–Green coordinate identity equal `volume.real (ball 0 1) > 0`. -/
theorem ball_fin_two_smooth_gauss_green_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    (∫ x in Ω, fderiv ℝ f x (EuclideanSpace.single 0 1)) =
        ∫ y in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          f y * TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) Ω y 0
          ∂μHE[1] ∧
      0 < ∫ y in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          f y * TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) Ω y 0
          ∂μHE[1] := by
  intro Ω f
  have hΩ : IsBoundedLipschitzDomain Ω := isBoundedLipschitzDomain_ball (by decide) 0 one_pos
  have hf_cd : ContDiff ℝ 1 f := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hGG := hΩ.integral_fderiv_single_eq_integral_outerNormal isOpen_univ (subset_univ _)
    hf_cd.contDiffOn 0
  rw [TauCeti.reducedBoundary_ball one_pos] at hGG
  have hLHS : ∫ x in Ω, fderiv ℝ f x (EuclideanSpace.single 0 1) = volume.real Ω := by
    have hpt : ∀ x ∈ Ω, fderiv ℝ f x (EuclideanSpace.single 0 1) = 1 := fun x _ ↦ by
      have hp : fderiv ℝ f x =
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv
      rw [hp]; simp
    rw [setIntegral_congr_fun measurableSet_ball hpt, setIntegral_const, smul_eq_mul, mul_one]
  have hpos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
      measure_ball_lt_top.ne
  exact ⟨hGG, hGG ▸ hLHS.symm ▸ hpos⟩

end SmoothGaussGreen

end MeasureTheory

end
