/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.FlatIntervalNeumann.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic

/-!
# Warped-Product Riemannian Manifolds `[a, b] ×_f S^m`

This module under standard Lean axioms constructs the canonical smooth warped-product Riemannian
manifold
`[a, b] ×_f S^m` (`a < b`, `m : ℕ`, smooth strictly positive warping function `f : ℝ → ℝ`) on top of
the flat compact interval `WithMetric (flatIccMetric a b)` and the round unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`, equipped with the metric
`dt² + f(t)² g_{S^m}` via `Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace` and
`TauCeti.WithMetric`.

## Main declarations

* **Metric & instances**: `warpedIntervalSphereMetric`, `warpedIntervalSphereMetric_inner`,
  `isWarpedProduct_warpedIntervalSphere`, `warpedTangentEquiv`, `inner_warpedIntervalSphere_eq`,
  `norm_sq_warpedIntervalSphere_eq`, `connectedSpace_warpedIntervalSphere`.
* **O'Neill Ricci curvature**: `ricciTensor_warpedIntervalSphere_eq`,
  `ricciTensor_warpedIntervalSphere_horizontal`,
  `ricciTensor_warpedIntervalSphere_horizontal_vertical`,
  `ricciTensor_warpedIntervalSphere_vertical`, `ricciTensor_warpedIntervalSphere_self`,
  `ricciTensor_warpedIntervalSphere_ge`.
* **Radial operators, volume & Rayleigh bound**: `mgradient_radial_warpedIntervalSphere`,
  `norm_mgradient_radial`, `hessian_radial_warpedIntervalSphere`, `laplaceBeltrami_radial`,
  `pLaplaceBeltrami_radial`, `sphere_volume_pos`, `integral_radial_warpedIntervalSphere`,
  `volume_warpedIntervalSphere`, `firstNeumannPLaplaceEigenvalue_warpedIntervalSphere_le`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Set Topology Fact.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Canonical Warped-Product Metric and Basic Instances -/

section MetricAndInstances

variable (a b : ℝ) [hab : Fact (a < b)] (m : ℕ) (f : ℝ → ℝ)
  (hf_smooth : ContDiff ℝ ∞ f) (hf_pos : ∀ t ∈ Icc a b, 0 < f t)

/-- The canonical smooth warped-product Riemannian metric `dt² + f(t)² g_{S^m}` on
`WithMetric (flatIccMetric a b) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`. -/
def warpedIntervalSphereMetric :
    ContMDiffRiemannianMetric ((𝓡∂ 1).prod (𝓡 m)) ∞
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))
      (fun p : WithMetric (flatIccMetric a b) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p) :=
  (WithMetric.metric (flatIccMetric a b)).warpedProdTangentSpace
    (f ∘ flatIccCoord a b)
    (hf_smooth.contMDiff.comp (contMDiff_flatIccCoord (a := a) (b := b) (k := ∞)))
    (fun x ↦ by
      rw [Function.comp_apply, flatIccCoord_def]
      exact (hf_pos _ x.ofWithMetric.property).ne')
    ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m)).ofLE le_top)

/-- Inner-product evaluation formula for `warpedIntervalSphereMetric`. -/
@[simp]
theorem warpedIntervalSphereMetric_inner
    (p : WithMetric (flatIccMetric a b) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (v w : TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p) :
    (warpedIntervalSphereMetric a b m f hf_smooth hf_pos).inner p v w =
      inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        f (flatIccCoord a b p.1) ^ 2 *
          inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [warpedIntervalSphereMetric, ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    ContMDiffRiemannianMetric.ofLE_inner]
  rfl

/-- Installing `warpedIntervalSphereMetric` on the product manifold
`WithMetric (flatIccMetric a b) × S^m` makes it an `IsWarpedProduct` with warping function
`f ∘ flatIccCoord a b`. -/
theorem isWarpedProduct_warpedIntervalSphere :
    let _ : RiemannianBundle (fun p : WithMetric (flatIccMetric a b) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p) :=
      ⟨(warpedIntervalSphereMetric a b m f hf_smooth hf_pos).toRiemannianMetric⟩
    IsWarpedProduct (𝓡∂ 1) (𝓡 m)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (f ∘ flatIccCoord a b) := by
  let _ : RiemannianBundle (fun p : WithMetric (flatIccMetric a b) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p) :=
    ⟨(warpedIntervalSphereMetric a b m f hf_smooth hf_pos).toRiemannianMetric⟩
  exact ⟨fun p v w ↦ warpedIntervalSphereMetric_inner a b m f hf_smooth hf_pos p v w⟩

variable {a b m f hf_smooth hf_pos}

/-- Canonical splitting of the tangent space of `WithMetric (warpedIntervalSphereMetric ...)`
into its horizontal (interval) and vertical (spherical) components. -/
def warpedTangentEquiv
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :
    TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p ≃L[ℝ]
      TangentSpace (𝓡∂ 1) p.ofWithMetric.1 × TangentSpace (𝓡 m) p.ofWithMetric.2 :=
  tangentSpaceProdEquiv (I := 𝓡∂ 1) (J := 𝓡 m) p.ofWithMetric

theorem warpedTangentEquiv_def
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :
    warpedTangentEquiv p = tangentSpaceProdEquiv (I := 𝓡∂ 1) (J := 𝓡 m) p.ofWithMetric := by
  rw [warpedTangentEquiv]

@[simp]
theorem warpedTangentEquiv_apply
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (v : TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p) :
    warpedTangentEquiv p v =
      tangentSpaceProdEquiv p.ofWithMetric
        (mfderiv ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) WithMetric.ofWithMetric p v) := by
  rw [WithMetric.mfderiv_ofWithMetric_apply, warpedTangentEquiv_def]; rfl

@[simp]
theorem warpedTangentEquiv_symm_apply
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (u : TangentSpace (𝓡∂ 1) p.ofWithMetric.1)
    (w : TangentSpace (𝓡 m) p.ofWithMetric.2) :
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) WithMetric.ofWithMetric p
        ((warpedTangentEquiv p).symm (u, w)) =
      (tangentSpaceProdEquiv p.ofWithMetric).symm (u, w) := by
  rw [WithMetric.mfderiv_ofWithMetric_apply, warpedTangentEquiv_def]; rfl

/-- The warped-product inner product on `WithMetric (warpedIntervalSphereMetric ...)` splits
orthogonally into its interval and `f(t)²`-scaled spherical parts. -/
theorem inner_warpedIntervalSphere_eq
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (v w : TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p) :
    inner ℝ v w =
      inner ℝ (warpedTangentEquiv p v).1 (warpedTangentEquiv p w).1 +
        f (flatIccCoord a b p.ofWithMetric.1) ^ 2 *
          inner ℝ (warpedTangentEquiv p v).2 (warpedTangentEquiv p w).2 := by
  rw [WithMetric.inner_def, warpedIntervalSphereMetric_inner,
    ← warpedTangentEquiv_apply, ← warpedTangentEquiv_apply]

/-- Squared Riemannian norm of a tangent vector on `WithMetric (warpedIntervalSphereMetric ...)`. -/
theorem norm_sq_warpedIntervalSphere_eq
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (v : TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p) :
    ‖v‖ ^ 2 =
      ‖(warpedTangentEquiv p v).1‖ ^ 2 +
        f (flatIccCoord a b p.ofWithMetric.1) ^ 2 * ‖(warpedTangentEquiv p v).2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_warpedIntervalSphere_eq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- `WithMetric (warpedIntervalSphereMetric ...)` is Hausdorff. -/
instance instT2SpaceWarpedIntervalSphere :
    T2Space (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) := by
  have _ : T2Space (WithMetric (flatIccMetric a b)) :=
    (WithMetric.homeomorph (flatIccMetric a b)).symm.t2Space
  exact (WithMetric.homeomorph (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)).symm.t2Space

/-- `WithMetric (warpedIntervalSphereMetric ...)` is second countable. -/
instance instSecondCountableWarpedIntervalSphere :
    SecondCountableTopology (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) := by
  have _ : SecondCountableTopology (WithMetric (flatIccMetric a b)) :=
    (WithMetric.homeomorph (flatIccMetric a b)).isInducing.secondCountableTopology
  exact (WithMetric.homeomorph
    (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)).isInducing.secondCountableTopology

/-- `WithMetric (warpedIntervalSphereMetric ...)` is nonempty for every `m : ℕ`. -/
instance instNonemptyWarpedIntervalSphere :
    Nonempty (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :=
  ⟨WithMetric.toWithMetric _
    (WithMetric.toWithMetric (flatIccMetric a b) ⊥,
      ⟨EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), by
        rw [mem_sphere_zero_iff_norm]; simp⟩)⟩

/-- `WithMetric (warpedIntervalSphereMetric ...)` is connected whenever `1 ≤ m`. -/
theorem connectedSpace_warpedIntervalSphere (hm : 1 ≤ m) :
    ConnectedSpace (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) := by
  have hIcc : ConnectedSpace (Icc a b) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc hab.out.le)
  have hBase : ConnectedSpace (WithMetric (flatIccMetric a b)) :=
    (WithMetric.homeomorph (flatIccMetric a b)).symm.connectedSpace_iff.mp hIcc
  have hSph : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
    refine isConnected_iff_connectedSpace.mp (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 2 ≤ m + 1 by omega)
  exact (WithMetric.homeomorph
    (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)).symm.connectedSpace_iff.mp inferInstance

/-- Connectedness instance for `WithMetric (warpedIntervalSphereMetric ...)` when `m ≠ 0`. -/
instance instConnectedSpaceWarpedIntervalSphere [NeZero m] :
    ConnectedSpace (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :=
  connectedSpace_warpedIntervalSphere (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))

end MetricAndInstances

/-! ### Section 2: Exact O'Neill Ricci Curvature Formulas on `[a, b] ×_f S^m` -/

section RicciCurvature

variable {a b : ℝ} [hab : Fact (a < b)] {m : ℕ} {f : ℝ → ℝ}
  {hf_smooth : ContDiff ℝ ∞ f} {hf_pos : ∀ t ∈ Icc a b, 0 < f t}

private lemma hessian_comp_flatIccCoord {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (x : WithMetric (flatIccMetric a b)) (u v : TangentSpace (𝓡∂ 1) x) :
    hessian (𝓡∂ 1) (h ∘ flatIccCoord a b) x u v =
      deriv (deriv h) (flatIccCoord a b x) * inner ℝ u v := by
  have _ : IsContMDiffRiemannianBundle (𝓡∂ 1) 1 (EuclideanSpace ℝ (Fin 1))
      (fun y : WithMetric (flatIccMetric a b) ↦ TangentSpace (𝓡∂ 1) y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  rw [(isLocalRiemannianIsometry_flatIccCoord (a := a) (b := b)).hessian_comp
      hh.contMDiff.contMDiffAt,
    hessian_eq_iteratedFDeriv_model_space (by
      rw [show gradient h = deriv h from funext fun y ↦ by
        have h1 : inner ℝ (gradient h y) (1 : ℝ) = fderiv ℝ h y 1 := inner_gradient_left
        change (1 : ℝ) * gradient h y = deriv h y at h1; simpa using h1]
      exact (contDiff_succ_iff_deriv.mp hh).2.2.differentiable one_ne_zero _),
    iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set r : ℝ := NormedSpace.fromTangentSpace (flatIccCoord a b x)
    (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) x u)
  set s : ℝ := NormedSpace.fromTangentSpace (flatIccCoord a b x)
    (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) x v)
  have hf2 : fderiv ℝ (fderiv ℝ h) (flatIccCoord a b x) 1 1 =
      deriv (deriv h) (flatIccCoord a b x) :=
    (show deriv (fun y ↦ fderiv ℝ h y 1) (flatIccCoord a b x) = _ by
      simpa using (((contDiff_succ_iff_fderiv.mp hh).2.2.differentiable one_ne_zero
        (flatIccCoord a b x)).hasFDerivAt.clm_apply
        (hasFDerivAt_const (1 : ℝ) (flatIccCoord a b x))).hasDerivAt.deriv).symm
  have hbilin : fderiv ℝ (fderiv ℝ h) (flatIccCoord a b x) r s =
      r * s * fderiv ℝ (fderiv ℝ h) (flatIccCoord a b x) 1 1 := by
    calc fderiv ℝ (fderiv ℝ h) (flatIccCoord a b x) r s
        = fderiv ℝ (fderiv ℝ h) (flatIccCoord a b x) (r • (1 : ℝ)) (s • (1 : ℝ)) := by simp
      _ = s * (r * fderiv ℝ (fderiv ℝ h) (flatIccCoord a b x) 1 1) := by
          rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      _ = r * s * fderiv ℝ (fderiv ℝ h) (flatIccCoord a b x) 1 1 := by ring
  have hrs : r * s = inner ℝ u v := by
    have hiso := (isLocalRiemannianIsometry_flatIccCoord (a := a) (b := b)).inner_mfderiv x u v
    rw [inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial] at hiso
    simpa only [r, s, mul_comm] using hiso
  rw [hbilin, hf2, hrs, mul_comm]

private lemma isLocalRiemannianIsometry_ofWithMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry I I (WithMetric.ofWithMetric : WithMetric g → M) :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  ⟨WithMetric.contMDiff_ofWithMetric, fun q ↦ by
      rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
    fun q a b ↦ (WithMetric.inner_def q a b).symm⟩

private lemma ricciTensor_warpedProd_withMetric_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (g : ContMDiffRiemannianMetric (I.prod J) ∞ (E × F)
      (fun p : M × N ↦ TangentSpace (I.prod J) p))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hg : ∀ p v w, g.inner p v w =
      inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        φ p.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2)
    [T2Space (WithMetric g)]
    (p : WithMetric g) (u v : TangentSpace (I.prod J) p) :
    (leviCivitaConnection (I.prod J) (WithMetric g)).ricciTensor p u v =
      (leviCivitaConnection I M).ricciTensor p.ofWithMetric.1
          (tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric u).1
          (tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric v).1 -
        (Module.finrank ℝ F : ℝ) / φ p.ofWithMetric.1 *
          hessian I φ p.ofWithMetric.1
            (tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric u).1
            (tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric v).1 +
      (leviCivitaConnection J N).ricciTensor p.ofWithMetric.2
          (tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric u).2
          (tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric v).2 -
        (φ p.ofWithMetric.1 * laplaceBeltrami I φ p.ofWithMetric.1 +
          ((Module.finrank ℝ F : ℝ) - 1) * ‖mgradient I φ p.ofWithMetric.1‖ ^ 2) *
          inner ℝ
            (tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric u).2
            (tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric v).2 := by
  let _ : RiemannianBundle (fun q : M × N ↦ TangentSpace (I.prod J) q) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
      (fun q : M × N ↦ TangentSpace (I.prod J) q) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hiso := isLocalRiemannianIsometry_ofWithMetric g
  have hwarp : IsWarpedProduct I J N φ := ⟨hg⟩
  rw [← hiso.ricciTensor_mfderiv p u v, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply]
  exact hwarp.ricciTensor_eq hφ p.ofWithMetric u v

private lemma ricci_warped_combine {R0 R1 H1 L1 G1 mR f0 f1 f2 i1 i2 : ℝ}
    (hf0 : f0 ≠ 0) (hR0 : R0 = 0) (hH1 : H1 = f2 * i1) (hR1 : R1 = (mR - 1) * i2)
    (hL1 : L1 = f2) (hG1 : G1 = f1 ^ 2) :
    R0 - mR / f0 * H1 + R1 - (f0 * L1 + (mR - 1) * G1) * i2 =
      -mR * (f2 / f0) * i1 + ((mR - 1) * (1 - f1 ^ 2) / f0 ^ 2 - f2 / f0) * (f0 ^ 2 * i2) := by
  subst hR0 hH1 hR1 hL1 hG1
  field_simp [hf0]
  ring

private lemma flatIcc_warped_ricci_terms {f : ℝ → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (x : WithMetric (flatIccMetric a b))
    (u v : TangentSpace (𝓡∂ 1) x) :
    let _ : T2Space (WithMetric (flatIccMetric a b)) :=
      (WithMetric.homeomorph (flatIccMetric a b)).symm.t2Space
    (leviCivitaConnection (𝓡∂ 1) (WithMetric (flatIccMetric a b))).ricciTensor x u v = 0 ∧
      hessian (𝓡∂ 1) (f ∘ flatIccCoord a b) x u v =
        deriv (deriv f) (flatIccCoord a b x) * inner ℝ u v ∧
      laplaceBeltrami (𝓡∂ 1) (f ∘ flatIccCoord a b) x =
        deriv (deriv f) (flatIccCoord a b x) ∧
      ‖mgradient (𝓡∂ 1) (f ∘ flatIccCoord a b) x‖ ^ 2 =
        deriv f (flatIccCoord a b x) ^ 2 := by
  let _ : T2Space (WithMetric (flatIccMetric a b)) :=
    (WithMetric.homeomorph (flatIccMetric a b)).symm.t2Space
  have hf2 : ContDiff ℝ 2 f := hf_smooth.of_le (by simp)
  have hf_diff : DifferentiableAt ℝ f (flatIccCoord a b x) :=
    (hf_smooth.differentiable (by simp)) _
  refine ⟨?_, hessian_comp_flatIccCoord hf2 x u v, laplaceBeltrami_comp_flatIccCoord hf2, ?_⟩
  · rw [(leviCivitaConnection (𝓡∂ 1)
        (WithMetric (flatIccMetric a b))).ricciTensor_eq_zero_of_finrank_le_one x
      (by rw [finrank_euclideanSpace_fin])]
    simp
  · rw [norm_mgradient_comp_flatIccCoord hf_diff, sq_abs]

/-- Full O'Neill Ricci tensor formula on `WithMetric (warpedIntervalSphereMetric ...)` evaluated on
arbitrary tangent vectors `V, W`. -/
theorem ricciTensor_warpedIntervalSphere_eq
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (V W : TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p) :
    (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 m))
        (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))).ricciTensor p V W =
      -(m : ℝ) * (deriv (deriv f) (flatIccCoord a b p.ofWithMetric.1) /
          f (flatIccCoord a b p.ofWithMetric.1)) *
          inner ℝ (warpedTangentEquiv p V).1 (warpedTangentEquiv p W).1 +
        (((m : ℝ) - 1) * (1 - deriv f (flatIccCoord a b p.ofWithMetric.1) ^ 2) /
            f (flatIccCoord a b p.ofWithMetric.1) ^ 2 -
          deriv (deriv f) (flatIccCoord a b p.ofWithMetric.1) /
            f (flatIccCoord a b p.ofWithMetric.1)) *
          (f (flatIccCoord a b p.ofWithMetric.1) ^ 2 *
            inner ℝ (warpedTangentEquiv p V).2 (warpedTangentEquiv p W).2) := by
  let _ : T2Space (WithMetric (flatIccMetric a b)) :=
    (WithMetric.homeomorph (flatIccMetric a b)).symm.t2Space
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ TangentSpace (𝓡 m) y) :=
    IsContMDiffRiemannianBundle.of_le le_top
  have hf_md : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (f ∘ flatIccCoord a b) :=
    hf_smooth.contMDiff.comp (contMDiff_flatIccCoord (a := a) (b := b) (k := ∞))
  have hmain := ricciTensor_warpedProd_withMetric_eq
    (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) hf_md
    (warpedIntervalSphereMetric_inner a b m f hf_smooth hf_pos) p V W
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) = (m : ℝ) := by
    rw [finrank_euclideanSpace_fin]
  have hpos : f (flatIccCoord a b p.ofWithMetric.1) ≠ 0 := by
    rw [flatIccCoord_def]
    exact (hf_pos _ p.ofWithMetric.1.ofWithMetric.property).ne'
  obtain ⟨hric, hhess, hlap, hgrad⟩ :=
    flatIcc_warped_ricci_terms hf_smooth p.ofWithMetric.1
      (warpedTangentEquiv p V).1 (warpedTangentEquiv p W).1
  have hsph := TauCeti.ricciTensor_sphere (n := m) p.ofWithMetric.2
    (warpedTangentEquiv p V).2 (warpedTangentEquiv p W).2
  refine hmain.trans ?_
  rw [hdim]
  simp only [← warpedTangentEquiv_def, Function.comp_apply]
  exact ricci_warped_combine hpos hric hhess hsph hlap hgrad

/-- Horizontal (radial) Ricci curvature on `[a, b] ×_f S^m`:
`Ric((u, 0), (u, 0)) = -m (f''(t) / f(t)) ‖u‖²`. -/
theorem ricciTensor_warpedIntervalSphere_horizontal
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (u : TangentSpace (𝓡∂ 1) p.ofWithMetric.1) :
    (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 m))
        (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))).ricciTensor p
        ((warpedTangentEquiv p).symm (u, 0)) ((warpedTangentEquiv p).symm (u, 0)) =
      -(m : ℝ) * (deriv (deriv f) (flatIccCoord a b p.ofWithMetric.1) /
          f (flatIccCoord a b p.ofWithMetric.1)) * ‖u‖ ^ 2 := by
  rw [ricciTensor_warpedIntervalSphere_eq]
  simp

/-- Mixed (horizontal-vertical) Ricci curvature vanishes identically on `[a, b] ×_f S^m`. -/
theorem ricciTensor_warpedIntervalSphere_horizontal_vertical
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (u : TangentSpace (𝓡∂ 1) p.ofWithMetric.1)
    (w : TangentSpace (𝓡 m) p.ofWithMetric.2) :
    (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 m))
        (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))).ricciTensor p
        ((warpedTangentEquiv p).symm (u, 0)) ((warpedTangentEquiv p).symm (0, w)) = 0 := by
  rw [ricciTensor_warpedIntervalSphere_eq]
  simp

/-- Vertical (spherical) Ricci curvature on `[a, b] ×_f S^m`:
`Ric((0, w), (0, w)) = ((m - 1)(1 - f'(t)²) / f(t)² - f''(t) / f(t)) ‖(0, w)‖_warped²`. -/
theorem ricciTensor_warpedIntervalSphere_vertical
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (w : TangentSpace (𝓡 m) p.ofWithMetric.2) :
    (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 m))
        (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))).ricciTensor p
        ((warpedTangentEquiv p).symm (0, w)) ((warpedTangentEquiv p).symm (0, w)) =
      (((m : ℝ) - 1) * (1 - deriv f (flatIccCoord a b p.ofWithMetric.1) ^ 2) /
          f (flatIccCoord a b p.ofWithMetric.1) ^ 2 -
        deriv (deriv f) (flatIccCoord a b p.ofWithMetric.1) /
          f (flatIccCoord a b p.ofWithMetric.1)) *
        ‖(warpedTangentEquiv p).symm (0, w)‖ ^ 2 := by
  rw [ricciTensor_warpedIntervalSphere_eq, norm_sq_warpedIntervalSphere_eq]
  simp

/-- Quadratic form of the Ricci tensor on `[a, b] ×_f S^m` for an arbitrary tangent vector `V`. -/
theorem ricciTensor_warpedIntervalSphere_self
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (V : TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p) :
    (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 m))
        (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))).ricciTensor p V V =
      -(m : ℝ) * (deriv (deriv f) (flatIccCoord a b p.ofWithMetric.1) /
          f (flatIccCoord a b p.ofWithMetric.1)) * ‖(warpedTangentEquiv p V).1‖ ^ 2 +
        (((m : ℝ) - 1) * (1 - deriv f (flatIccCoord a b p.ofWithMetric.1) ^ 2) /
            f (flatIccCoord a b p.ofWithMetric.1) ^ 2 -
          deriv (deriv f) (flatIccCoord a b p.ofWithMetric.1) /
            f (flatIccCoord a b p.ofWithMetric.1)) *
          (f (flatIccCoord a b p.ofWithMetric.1) ^ 2 * ‖(warpedTangentEquiv p V).2‖ ^ 2) := by
  rw [ricciTensor_warpedIntervalSphere_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Exact global Ricci curvature lower-bound criterion on `[a, b] ×_f S^m`:
`Ric(V, V) ≥ K ‖V‖²` everywhere if and only if for all `t ∈ [a, b]`,
`-m f''(t) / f(t) ≥ K` and (for `1 ≤ m`) `(m - 1)(1 - f'(t)²) / f(t)² - f''(t) / f(t) ≥ K`. -/
theorem ricciTensor_warpedIntervalSphere_ge (K : ℝ) :
    (∀ (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
        (V : TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p),
      K * ‖V‖ ^ 2 ≤
        (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 m))
          (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))).ricciTensor p V V) ↔
      ∀ t ∈ Icc a b,
        K ≤ -(m : ℝ) * (deriv (deriv f) t / f t) ∧
          (1 ≤ m →
            K ≤ ((m : ℝ) - 1) * (1 - deriv f t ^ 2) / f t ^ 2 - deriv (deriv f) t / f t) := by
  constructor
  · intro hK t ht
    let y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
      ⟨EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), by
        rw [mem_sphere_zero_iff_norm]; simp⟩
    let p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) :=
      WithMetric.toWithMetric _ (flatIccClamp (a := a) (b := b) t, y₀)
    have hcoord : flatIccCoord a b p.ofWithMetric.1 = t :=
      flatIccCoord_flatIccClamp ht
    refine ⟨?_, fun hm ↦ ?_⟩
    · let u : TangentSpace (𝓡∂ 1) p.ofWithMetric.1 :=
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      have hu : ‖u‖ = 1 := by rw [norm_flatIcc_eq]; simp [u]
      have hV := hK p ((warpedTangentEquiv p).symm (u, 0))
      rw [ricciTensor_warpedIntervalSphere_horizontal, norm_sq_warpedIntervalSphere_eq, hcoord]
        at hV
      simpa [hu] using hV
    · let w : TangentSpace (𝓡 m) p.ofWithMetric.2 :=
        EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
      have hw_ne : w ≠ 0 := by
        intro h0
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z ⟨0, hm⟩) h0
        change (1 : ℝ) = 0 at h1
        norm_num at h1
      have hV_norm_pos : 0 < ‖(warpedTangentEquiv p).symm (0, w)‖ ^ 2 := by
        rw [norm_sq_warpedIntervalSphere_eq]
        simp only [ContinuousLinearEquiv.apply_symm_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add, hcoord]
        exact mul_pos (sq_pos_of_pos (hf_pos t ht)) (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))
      have hV := hK p ((warpedTangentEquiv p).symm (0, w))
      rw [ricciTensor_warpedIntervalSphere_vertical, hcoord] at hV
      exact le_of_mul_le_mul_right hV hV_norm_pos
  · intro hbound p V
    have ht : flatIccCoord a b p.ofWithMetric.1 ∈ Icc a b := by
      rw [flatIccCoord_def]; exact p.ofWithMetric.1.ofWithMetric.property
    obtain ⟨hrad, hsph⟩ := hbound _ ht
    rw [ricciTensor_warpedIntervalSphere_self, norm_sq_warpedIntervalSphere_eq, mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right hrad (sq_nonneg _)) ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : (warpedTangentEquiv p V).2 = 0 := PiLp.ext fun i ↦ Fin.elim0 i
      rw [h0, norm_zero]
      simp
    · exact mul_le_mul_of_nonneg_right (hsph hm) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end RicciCurvature

/-! ### Section 3: Radial Calculus, Warped Volume Formula, and Variational Eigenvalue Bound -/

section RadialCalculusAndVolume

private lemma mgradient_comp_fst_warpedProd_withMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (g : ContMDiffRiemannianMetric (I.prod J) ∞ (E × F)
      (fun p : M × N ↦ TangentSpace (I.prod J) p))
    {φ : M → ℝ}
    (hg : ∀ p v w, g.inner p v w =
      inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        φ p.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2)
    {u : M → ℝ} (p : WithMetric g) (hu : MDifferentiableAt I 𝓘(ℝ) u p.ofWithMetric.1) :
    tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric
        (mgradient (I.prod J) (fun q : WithMetric g ↦ u q.ofWithMetric.1) p) =
      (mgradient I u p.ofWithMetric.1, 0) := by
  let _ : RiemannianBundle (fun q : M × N ↦ TangentSpace (I.prod J) q) := ⟨g.toRiemannianMetric⟩
  have hiso := isLocalRiemannianIsometry_ofWithMetric g
  have hwarp : IsWarpedProduct I J N φ := ⟨hg⟩
  have hcomp : MDifferentiableAt (I.prod J) 𝓘(ℝ) (u ∘ Prod.fst) p.ofWithMetric :=
    hu.comp p.ofWithMetric mdifferentiableAt_fst
  have hgrad_iso := hiso.mfderiv_mgradient_comp hcomp
  rw [WithMetric.mfderiv_ofWithMetric_apply] at hgrad_iso
  change mgradient (I.prod J) (fun q : WithMetric g ↦ u q.ofWithMetric.1) p =
      mgradient (I.prod J) (u ∘ Prod.fst) p.ofWithMetric at hgrad_iso
  rw [hgrad_iso]
  apply (tangentSpaceProdEquiv p.ofWithMetric).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  apply ext_inner_right ℝ
  intro w
  rw [inner_mgradient, hwarp.inner_eq, ContinuousLinearEquiv.apply_symm_apply,
    inner_zero_left, mul_zero, add_zero, inner_mgradient, TauCeti.mvfderiv_comp_fst_apply,
    tangentSpaceProdEquiv_apply]

private lemma hessian_comp_fst_warpedProd_withMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (g : ContMDiffRiemannianMetric (I.prod J) ∞ (E × F)
      (fun p : M × N ↦ TangentSpace (I.prod J) p))
    (p : WithMetric g) {φ : M → ℝ} (hφ : MDifferentiableAt I 𝓘(ℝ) φ p.ofWithMetric.1)
    (hg : ∀ q v w, g.inner q v w =
      inner ℝ (tangentSpaceProdEquiv q v).1 (tangentSpaceProdEquiv q w).1 +
        φ q.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv q v).2 (tangentSpaceProdEquiv q w).2)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (v w : TangentSpace (I.prod J) p) :
    hessian (I.prod J) (fun q : WithMetric g ↦ u q.ofWithMetric.1) p v w =
      hessian I u p.ofWithMetric.1
          (tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric v).1
          (tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric w).1 +
        (φ p.ofWithMetric.1 *
            inner ℝ (mgradient I φ p.ofWithMetric.1) (mgradient I u p.ofWithMetric.1)) *
          inner ℝ
            (tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric v).2
            (tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric w).2 := by
  let _ : RiemannianBundle (fun q : M × N ↦ TangentSpace (I.prod J) q) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
      (fun q : M × N ↦ TangentSpace (I.prod J) q) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContMDiffRiemannianBundle (I.prod J) 1 (E × F)
      (fun q : M × N ↦ TangentSpace (I.prod J) q) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let _ : IsContMDiffRiemannianBundle (I.prod J) 1 (E × F)
      (fun q : WithMetric g ↦ TangentSpace (I.prod J) q) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have _ : IsManifold I (1 + 1) M := IsManifold.of_le (show (1 + 1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hiso := isLocalRiemannianIsometry_ofWithMetric g
  have hwarp : IsWarpedProduct I J N φ := ⟨hg⟩
  have hcomp2 : ContMDiffAt (I.prod J) 𝓘(ℝ) 2 (u ∘ Prod.fst) p.ofWithMetric :=
    (hu.contMDiffAt).comp p.ofWithMetric contMDiffAt_fst
  let v' : TangentSpace (I.prod J) p.ofWithMetric :=
    mfderiv (I.prod J) (I.prod J) WithMetric.ofWithMetric p v
  let w' : TangentSpace (I.prod J) p.ofWithMetric :=
    mfderiv (I.prod J) (I.prod J) WithMetric.ofWithMetric p w
  have hv' : v' = v := WithMetric.mfderiv_ofWithMetric_apply p v
  have hw' : w' = w := WithMetric.mfderiv_ofWithMetric_apply p w
  have hhess : hessian (I.prod J) (fun q : WithMetric g ↦ u q.ofWithMetric.1) p v w =
      hessian (I.prod J) (u ∘ Prod.fst) p.ofWithMetric v' w' :=
    hiso.hessian_comp hcomp2 v w
  have hgrad_eq : mgradient (I.prod J) (u ∘ Prod.fst) =
      prodVectorField (mgradient I u) (0 : Π y : N, TangentSpace J y) := by
    funext q
    apply ext_inner_right ℝ
    intro z
    rw [inner_mgradient, hwarp.inner_eq, tangentSpaceProdEquiv_prodVectorField,
      Pi.zero_apply, inner_zero_left, mul_zero, add_zero, inner_mgradient,
      TauCeti.mvfderiv_comp_fst_apply, tangentSpaceProdEquiv_apply]
  have hgrad_md : MDiffAt (T% (mgradient I u)) p.ofWithMetric.1 :=
    (contMDiffAt_mgradient (I := I) (n := 1)
      (by simpa only [one_add_one_eq_two] using hu.contMDiffAt)).mdifferentiableAt one_ne_zero
  have hcalc : hessian (I.prod J) (u ∘ Prod.fst) p.ofWithMetric v' w' =
      hessian I u p.ofWithMetric.1 (tangentSpaceProdEquiv p.ofWithMetric v').1
          (tangentSpaceProdEquiv p.ofWithMetric w').1 +
        (φ p.ofWithMetric.1 *
            inner ℝ (mgradient I φ p.ofWithMetric.1) (mgradient I u p.ofWithMetric.1)) *
          inner ℝ (tangentSpaceProdEquiv p.ofWithMetric v').2
            (tangentSpaceProdEquiv p.ofWithMetric w').2 := by
    rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient, hgrad_eq,
      hwarp.inner_eq,
      hwarp.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero hφ hgrad_md v']
    simp only [inner_smul_left, RCLike.conj_to_real,
      ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient, ← inner_mgradient]
    have hdiv : φ p.ofWithMetric.1 ^ 2 *
        (inner ℝ (mgradient I φ p.ofWithMetric.1) (mgradient I u p.ofWithMetric.1) /
          φ p.ofWithMetric.1 *
          inner ℝ (tangentSpaceProdEquiv p.ofWithMetric v').2
            (tangentSpaceProdEquiv p.ofWithMetric w').2) =
        φ p.ofWithMetric.1 *
          inner ℝ (mgradient I φ p.ofWithMetric.1) (mgradient I u p.ofWithMetric.1) *
          inner ℝ (tangentSpaceProdEquiv p.ofWithMetric v').2
            (tangentSpaceProdEquiv p.ofWithMetric w').2 := by
      rcases eq_or_ne (φ p.ofWithMetric.1) 0 with h0 | h0
      · rw [h0]; ring
      · field_simp [h0]
    rw [hdiv]
  rw [hhess, hcalc, hv', hw']

private lemma laplaceBeltrami_comp_fst_warpedProd_withMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (g : ContMDiffRiemannianMetric (I.prod J) ∞ (E × F)
      (fun p : M × N ↦ TangentSpace (I.prod J) p))
    (p : WithMetric g) {φ : M → ℝ} (hφ : MDifferentiableAt I 𝓘(ℝ) φ p.ofWithMetric.1)
    (hφ_ne : φ p.ofWithMetric.1 ≠ 0)
    (hg : ∀ q v w, g.inner q v w =
      inner ℝ (tangentSpaceProdEquiv q v).1 (tangentSpaceProdEquiv q w).1 +
        φ q.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv q v).2 (tangentSpaceProdEquiv q w).2)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    laplaceBeltrami (I.prod J) (fun q : WithMetric g ↦ u q.ofWithMetric.1) p =
      laplaceBeltrami I u p.ofWithMetric.1 +
        (Module.finrank ℝ F : ℝ) *
          (inner ℝ (mgradient I φ p.ofWithMetric.1) (mgradient I u p.ofWithMetric.1) /
            φ p.ofWithMetric.1) := by
  let _ : RiemannianBundle (fun q : M × N ↦ TangentSpace (I.prod J) q) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (I.prod J) 1 (E × F)
      (fun q : WithMetric g ↦ TangentSpace (I.prod J) q) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hwarp : IsWarpedProduct I J N φ := ⟨hg⟩
  have hiso := isLocalRiemannianIsometry_ofWithMetric g
  obtain ⟨eOf, heOf⟩ := hiso.exists_linearIsometryEquiv_eq_mfderiv p
  have heOf_symm : ∀ w : TangentSpace (I.prod J) p.ofWithMetric,
      eOf.symm w = w := fun w ↦ by
    have h := heOf (eOf.symm w)
    rw [LinearIsometryEquiv.apply_symm_apply, WithMetric.mfderiv_ofWithMetric_apply] at h
    exact h.symm
  let eW : TangentSpace (I.prod J) p ≃ₗᵢ[ℝ]
      WithLp 2 (TangentSpace I p.ofWithMetric.1 × TangentSpace J p.ofWithMetric.2) :=
    eOf.trans (hwarp.tangentSpaceProdLinearIsometryEquiv p.ofWithMetric hφ_ne)
  let bM := stdOrthonormalBasis ℝ (TangentSpace I p.ofWithMetric.1)
  let bN := stdOrthonormalBasis ℝ (TangentSpace J p.ofWithMetric.2)
  let bMN : OrthonormalBasis
      (Fin (Module.finrank ℝ (TangentSpace I p.ofWithMetric.1)) ⊕
        Fin (Module.finrank ℝ (TangentSpace J p.ofWithMetric.2))) ℝ
      (TangentSpace (I.prod J) p) :=
    (bM.prod bN).map eW.symm
  rw [laplaceBeltrami_eq_sum_hessian (I.prod J) _ p bMN,
    laplaceBeltrami_eq_sum_hessian I u p.ofWithMetric.1 bM, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hessian_comp_fst_warpedProd_withMetric g p hφ hg hu]
    have hbi : tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric (bMN (Sum.inl i)) =
        (bM i, 0) := by
      have hsymm : bMN (Sum.inl i) =
          eOf.symm ((tangentSpaceProdEquiv p.ofWithMetric).symm (bM i, 0)) := by
        simp [bMN, eW, hwarp.tangentSpaceProdLinearIsometryEquiv_symm_apply]
      rw [hsymm, heOf_symm]
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    rw [hbi]
    simp
  · have hterm : ∀ j,
        hessian (I.prod J) (fun q : WithMetric g ↦ u q.ofWithMetric.1) p
          (bMN (Sum.inr j)) (bMN (Sum.inr j)) =
        inner ℝ (mgradient I φ p.ofWithMetric.1) (mgradient I u p.ofWithMetric.1) /
          φ p.ofWithMetric.1 := fun j ↦ by
      rw [hessian_comp_fst_warpedProd_withMetric g p hφ hg hu]
      have hbj : tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric (bMN (Sum.inr j)) =
          (0, (φ p.ofWithMetric.1)⁻¹ • bN j) := by
        have hsymm : bMN (Sum.inr j) =
            eOf.symm ((tangentSpaceProdEquiv p.ofWithMetric).symm
              (0, (φ p.ofWithMetric.1)⁻¹ • bN j)) := by
          simp [bMN, eW, hwarp.tangentSpaceProdLinearIsometryEquiv_symm_apply]
        rw [hsymm, heOf_symm]
        exact ContinuousLinearEquiv.apply_symm_apply _ _
      rw [hbj]
      simp only [hessian_zero_left, zero_add, real_inner_smul_left, real_inner_smul_right,
        bN.inner_eq_one, mul_one]
      field_simp [hφ_ne]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      TauCeti.finrank_tangentSpace, nsmul_eq_mul]

section RadialCalculus

variable {a b : ℝ} [hab : Fact (a < b)] {m : ℕ} {f : ℝ → ℝ}
  {hf_smooth : ContDiff ℝ ∞ f} {hf_pos : ∀ t ∈ Icc a b, 0 < f t}

/-- The Riemannian gradient of a radial function `u(x, y) = g (flatIccCoord a b x)` on
`[a, b] ×_f S^m` is purely horizontal and equals `(∇_I (g ∘ flatIccCoord), 0)`. -/
theorem mgradient_radial_warpedIntervalSphere {g : ℝ → ℝ}
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (hg : DifferentiableAt ℝ g (flatIccCoord a b p.ofWithMetric.1)) :
    warpedTangentEquiv p
        (mgradient ((𝓡∂ 1).prod (𝓡 m))
          (fun q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) ↦
            g (flatIccCoord a b q.ofWithMetric.1)) p) =
      (mgradient (𝓡∂ 1) (g ∘ flatIccCoord a b) p.ofWithMetric.1, 0) := by
  have hu : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (g ∘ flatIccCoord a b) p.ofWithMetric.1 :=
    hg.mdifferentiableAt.comp p.ofWithMetric.1
      ((contMDiff_flatIccCoord (a := a) (b := b) (k := 1)).mdifferentiableAt one_ne_zero)
  have hmain := mgradient_comp_fst_warpedProd_withMetric (φ := f ∘ flatIccCoord a b)
    (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)
    (warpedIntervalSphereMetric_inner a b m f hf_smooth hf_pos) p hu
  rw [warpedTangentEquiv_def]
  exact hmain

/-- Norm of the Riemannian gradient of a radial function `u(x, y) = g (flatIccCoord a b x)` on
`[a, b] ×_f S^m`: `‖∇u(x, y)‖ = |g'(t)|` where `t = flatIccCoord a b x`. -/
theorem norm_mgradient_radial {g : ℝ → ℝ}
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (hg : DifferentiableAt ℝ g (flatIccCoord a b p.ofWithMetric.1)) :
    ‖mgradient ((𝓡∂ 1).prod (𝓡 m))
        (fun q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) ↦
          g (flatIccCoord a b q.ofWithMetric.1)) p‖ =
      |deriv g (flatIccCoord a b p.ofWithMetric.1)| := by
  have hsq : ‖mgradient ((𝓡∂ 1).prod (𝓡 m))
      (fun q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) ↦
        g (flatIccCoord a b q.ofWithMetric.1)) p‖ ^ 2 =
      |deriv g (flatIccCoord a b p.ofWithMetric.1)| ^ 2 := by
    rw [norm_sq_warpedIntervalSphere_eq, mgradient_radial_warpedIntervalSphere p hg]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, norm_mgradient_comp_flatIccCoord hg]
  nlinarith [norm_nonneg (mgradient ((𝓡∂ 1).prod (𝓡 m))
      (fun q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) ↦
        g (flatIccCoord a b q.ofWithMetric.1)) p),
    abs_nonneg (deriv g (flatIccCoord a b p.ofWithMetric.1))]

private lemma inner_mgradient_flatIccCoord_mul {h₁ h₂ : ℝ → ℝ}
    (x : WithMetric (flatIccMetric a b))
    (hh₁ : DifferentiableAt ℝ h₁ (flatIccCoord a b x))
    (hh₂ : DifferentiableAt ℝ h₂ (flatIccCoord a b x)) :
    inner ℝ (mgradient (𝓡∂ 1) (h₁ ∘ flatIccCoord a b) x)
        (mgradient (𝓡∂ 1) (h₂ ∘ flatIccCoord a b) x) =
      deriv h₁ (flatIccCoord a b x) * deriv h₂ (flatIccCoord a b x) := by
  have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) x
      (mgradient (𝓡∂ 1) (h₁ ∘ flatIccCoord a b) x) =
      mgradient 𝓘(ℝ) h₁ (flatIccCoord a b x) :=
    (isLocalRiemannianIsometry_flatIccCoord (a := a) (b := b)).mfderiv_mgradient_comp
      hh₁.mdifferentiableAt
  have h2 : mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) x
      (mgradient (𝓡∂ 1) (h₂ ∘ flatIccCoord a b) x) =
      mgradient 𝓘(ℝ) h₂ (flatIccCoord a b x) :=
    (isLocalRiemannianIsometry_flatIccCoord (a := a) (b := b)).mfderiv_mgradient_comp
      hh₂.mdifferentiableAt
  rw [← (isLocalRiemannianIsometry_flatIccCoord (a := a) (b := b)).inner_mfderiv, h1, h2,
    inner_tangentSpace_vectorSpace]
  have hgrad (h : ℝ → ℝ) :
      NormedSpace.fromTangentSpace (flatIccCoord a b x) (mgradient 𝓘(ℝ) h (flatIccCoord a b x)) =
        deriv h (flatIccCoord a b x) := by
    have hi := inner_mgradient (I := 𝓘(ℝ)) (f := h) (x := flatIccCoord a b x)
      ((NormedSpace.fromTangentSpace (flatIccCoord a b x)).symm (1 : ℝ))
    rw [inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
      RCLike.inner_apply, conj_trivial, one_mul, mvfderiv_eq_fderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply, fderiv_apply_one_eq_deriv] at hi
    exact hi
  rw [RCLike.inner_apply, conj_trivial, hgrad h₁, hgrad h₂, mul_comm]

/-- Scalar Hessian of a radial function `u(x, y) = g (flatIccCoord a b x)` on `[a, b] ×_f S^m`. -/
theorem hessian_radial_warpedIntervalSphere {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (V W : TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p) :
    hessian ((𝓡∂ 1).prod (𝓡 m))
        (fun q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) ↦
          g (flatIccCoord a b q.ofWithMetric.1)) p V W =
      deriv (deriv g) (flatIccCoord a b p.ofWithMetric.1) *
          inner ℝ (warpedTangentEquiv p V).1 (warpedTangentEquiv p W).1 +
        f (flatIccCoord a b p.ofWithMetric.1) *
          deriv f (flatIccCoord a b p.ofWithMetric.1) *
          deriv g (flatIccCoord a b p.ofWithMetric.1) *
          inner ℝ (warpedTangentEquiv p V).2 (warpedTangentEquiv p W).2 := by
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ TangentSpace (𝓡 m) y) :=
    IsContMDiffRiemannianBundle.of_le le_top
  have hφ_md : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (f ∘ flatIccCoord a b) p.ofWithMetric.1 :=
    (hf_smooth.contMDiff.comp (contMDiff_flatIccCoord (a := a) (b := b) (k := ∞))).mdifferentiableAt
      (by simp)
  have hu2 : ContMDiff (𝓡∂ 1) 𝓘(ℝ) 2 (g ∘ flatIccCoord a b) :=
    hg.contMDiff.comp (contMDiff_flatIccCoord (a := a) (b := b) (k := 2))
  have hmain := hessian_comp_fst_warpedProd_withMetric (φ := f ∘ flatIccCoord a b)
    (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) p hφ_md
    (warpedIntervalSphereMetric_inner a b m f hf_smooth hf_pos) hu2 V W
  have h1 := hessian_comp_flatIccCoord hg p.ofWithMetric.1
    (warpedTangentEquiv p V).1 (warpedTangentEquiv p W).1
  have h2 := inner_mgradient_flatIccCoord_mul p.ofWithMetric.1
    ((hf_smooth.differentiable (by simp)) _) ((hg.differentiable two_ne_zero) _)
  dsimp only [Function.comp_apply] at hmain
  rw [hmain]
  change hessian (𝓡∂ 1) (g ∘ flatIccCoord a b) p.ofWithMetric.1
        (warpedTangentEquiv p V).1 (warpedTangentEquiv p W).1 +
      (f (flatIccCoord a b p.ofWithMetric.1) *
          inner ℝ (mgradient (𝓡∂ 1) (f ∘ flatIccCoord a b) p.ofWithMetric.1)
            (mgradient (𝓡∂ 1) (g ∘ flatIccCoord a b) p.ofWithMetric.1)) *
        inner ℝ (warpedTangentEquiv p V).2 (warpedTangentEquiv p W).2 = _
  rw [h1, h2]
  ring

/-- Laplace--Beltrami operator of a radial function `u(x, y) = g (flatIccCoord a b x)` on
`[a, b] ×_f S^m`: `Δ u(x, y) = g''(t) + m (f'(t) / f(t)) g'(t)`. -/
theorem laplaceBeltrami_radial {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :
    laplaceBeltrami ((𝓡∂ 1).prod (𝓡 m))
        (fun q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) ↦
          g (flatIccCoord a b q.ofWithMetric.1)) p =
      deriv (deriv g) (flatIccCoord a b p.ofWithMetric.1) +
        (m : ℝ) * (deriv f (flatIccCoord a b p.ofWithMetric.1) /
          f (flatIccCoord a b p.ofWithMetric.1)) *
          deriv g (flatIccCoord a b p.ofWithMetric.1) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ TangentSpace (𝓡 m) y) :=
    IsContMDiffRiemannianBundle.of_le le_top
  have hφ_md : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (f ∘ flatIccCoord a b) p.ofWithMetric.1 :=
    (hf_smooth.contMDiff.comp (contMDiff_flatIccCoord (a := a) (b := b) (k := ∞))).mdifferentiableAt
      (by simp)
  have hφ_ne : (f ∘ flatIccCoord a b) p.ofWithMetric.1 ≠ 0 := by
    rw [Function.comp_apply, flatIccCoord_def]
    exact (hf_pos _ p.ofWithMetric.1.ofWithMetric.property).ne'
  have hu2 : ContMDiff (𝓡∂ 1) 𝓘(ℝ) 2 (g ∘ flatIccCoord a b) :=
    hg.contMDiff.comp (contMDiff_flatIccCoord (a := a) (b := b) (k := 2))
  have hmain := laplaceBeltrami_comp_fst_warpedProd_withMetric (φ := f ∘ flatIccCoord a b)
    (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) p hφ_md hφ_ne
    (warpedIntervalSphereMetric_inner a b m f hf_smooth hf_pos) hu2
  dsimp only [Function.comp_apply] at hmain
  rw [hmain, laplaceBeltrami_comp_flatIccCoord hg,
    inner_mgradient_flatIccCoord_mul p.ofWithMetric.1
      ((hf_smooth.differentiable (by simp)) _) ((hg.differentiable two_ne_zero) _),
    finrank_euclideanSpace_fin]
  ring

/-- Pointwise `p`-Laplace--Beltrami operator of a radial `C²` function
`u(x, y) = g (flatIccCoord a b x)` on `[a, b] ×_f S^m` at any point where `g'(t) ≠ 0`:
`Δ_p u = (p - 1) |g'(t)|^(p - 2) g''(t) + m (f'(t) / f(t)) signedPower p (g'(t))`. -/
theorem pLaplaceBeltrami_radial {p : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (p₀ : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (hg' : deriv g (flatIccCoord a b p₀.ofWithMetric.1) ≠ 0) :
    pLaplaceBeltrami ((𝓡∂ 1).prod (𝓡 m)) p
        (fun q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) ↦
          g (flatIccCoord a b q.ofWithMetric.1)) p₀ =
      (p - 1) * |deriv g (flatIccCoord a b p₀.ofWithMetric.1)| ^ (p - 2) *
          deriv (deriv g) (flatIccCoord a b p₀.ofWithMetric.1) +
        (m : ℝ) * (deriv f (flatIccCoord a b p₀.ofWithMetric.1) /
          f (flatIccCoord a b p₀.ofWithMetric.1)) *
          signedPower p (deriv g (flatIccCoord a b p₀.ofWithMetric.1)) := by
  have hg_diff : DifferentiableAt ℝ g (flatIccCoord a b p₀.ofWithMetric.1) :=
    (hg.differentiable two_ne_zero) _
  have hgrad_norm : ‖mgradient ((𝓡∂ 1).prod (𝓡 m))
      (fun q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) ↦
        g (flatIccCoord a b q.ofWithMetric.1)) p₀‖ =
      |deriv g (flatIccCoord a b p₀.ofWithMetric.1)| :=
    norm_mgradient_radial p₀ hg_diff
  have hhess_grad : hessian ((𝓡∂ 1).prod (𝓡 m))
      (fun q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) ↦
        g (flatIccCoord a b q.ofWithMetric.1)) p₀
      (mgradient ((𝓡∂ 1).prod (𝓡 m))
        (fun q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) ↦
          g (flatIccCoord a b q.ofWithMetric.1)) p₀)
      (mgradient ((𝓡∂ 1).prod (𝓡 m))
        (fun q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) ↦
          g (flatIccCoord a b q.ofWithMetric.1)) p₀) =
      deriv (deriv g) (flatIccCoord a b p₀.ofWithMetric.1) *
        |deriv g (flatIccCoord a b p₀.ofWithMetric.1)| ^ 2 := by
    rw [hessian_radial_warpedIntervalSphere hg, mgradient_radial_warpedIntervalSphere p₀ hg_diff]
    simp only [inner_zero_left, mul_zero, add_zero, real_inner_self_eq_norm_sq,
      norm_mgradient_comp_flatIccCoord hg_diff]
  have habs_ne : |deriv g (flatIccCoord a b p₀.ofWithMetric.1)| ^ 2 ≠ 0 :=
    pow_ne_zero 2 (abs_ne_zero.mpr hg')
  rw [pLaplaceBeltrami_def, hgrad_norm, laplaceBeltrami_radial hg, hhess_grad,
    mul_div_cancel_right₀ _ habs_ne, signedPower_def]
  ring

end RadialCalculus

section WarpedVolume

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

private lemma chartVolumeDensity_warpedProd_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    {φ : M → ℝ} (h : IsWarpedProduct I J N φ) (hφ_pos : ∀ x, 0 < φ x)
    (σ : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ F) ≃
      Fin (Module.finrank ℝ (E × F)))
    (α p : M × N) (hp : p ∈ (chartAt (ModelProd H G) α).source) :
    TauCeti.chartVolumeDensity (I := I.prod J) α p =
      |((((Module.finBasis ℝ E).prod (Module.finBasis ℝ F)).reindex σ).toMatrix
          (Module.finBasis ℝ (E × F))).det| *
        (TauCeti.chartVolumeDensity (I := I) α.1 p.1 *
          φ p.1 ^ Module.finrank ℝ F *
          TauCeti.chartVolumeDensity (I := J) α.2 p.2) := by
  have hp1 : p.1 ∈ (chartAt H α.1).source := hp.1
  have hp2 : p.2 ∈ (chartAt G α.2).source := hp.2
  have hbase : p ∈ (trivializationAt (E × F) (TangentSpace (I.prod J)) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hp
  have hbase1 : p.1 ∈ (trivializationAt E (TangentSpace I) α.1).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hp1
  have hbase2 : p.2 ∈ (trivializationAt F (TangentSpace J) α.2).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hp2
  let e := trivializationAt (E × F) (TangentSpace (I.prod J)) α
  let b_fin := Module.finBasis ℝ (E × F)
  let b_prod := (Module.finBasis ℝ E).prod (Module.finBasis ℝ F)
  let b_prod' := b_prod.reindex σ
  let B_fin := e.basisAt b_fin hbase
  let B_prod := e.basisAt b_prod hbase
  let B_prod' := e.basisAt b_prod' hbase
  have hB_reindex : B_prod' = B_prod.reindex σ := by
    ext i
    simp [B_prod', B_prod, b_prod', basisAt_apply (e := e) b_prod' hbase,
      basisAt_apply (e := e) b_prod hbase]
  have htoMat : B_prod'.toMatrix B_fin = b_prod'.toMatrix b_fin := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply]
    have hrepr : ∀ v : E × F,
        B_prod'.repr (e.symmL ℝ p v) i = b_prod'.repr v i := fun v ↦ by
      have hlin : (e.continuousLinearEquivAt ℝ p hbase).symm.toLinearEquiv v = e.symmL ℝ p v := by
        simp [Trivialization.symmL_apply e hbase]
      rw [← hlin]
      change (b_prod'.map (e.continuousLinearEquivAt ℝ p hbase).symm.toLinearEquiv).repr
        ((e.continuousLinearEquivAt ℝ p hbase).symm.toLinearEquiv v) i = b_prod'.repr v i
      rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [show B_fin j = e.symmL ℝ p (b_fin j) from basisAt_apply (e := e) b_fin hbase j]
    exact hrepr (b_fin j)
  have hgram_block : LinearMap.BilinForm.toMatrix B_prod (innerₗ (TangentSpace (I.prod J) p)) =
      Matrix.fromBlocks (Riemannian.Tensor.chartGramMatrix (I := I) α.1 p.1) 0 0
        (φ p.1 ^ 2 • Riemannian.Tensor.chartGramMatrix (I := J) α.2 p.2) := by
    have hB_inl (i : Fin (Module.finrank ℝ E)) :
        tangentSpaceProdEquiv p (B_prod (Sum.inl i)) =
          (Riemannian.Tensor.chartLocalFrame (I := I) α.1 i p.1, 0) := by
      rw [show B_prod (Sum.inl i) = e.symmL ℝ p (Module.finBasis ℝ E i, 0) by
        simp [B_prod, b_prod, basisAt_apply (e := e) b_prod hbase]]
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hp,
        Riemannian.Tensor.chartLocalFrame_eq_symmL, map_zero]
    have hB_inr (j : Fin (Module.finrank ℝ F)) :
        tangentSpaceProdEquiv p (B_prod (Sum.inr j)) =
          (0, Riemannian.Tensor.chartLocalFrame (I := J) α.2 j p.2) := by
      rw [show B_prod (Sum.inr j) = e.symmL ℝ p (0, Module.finBasis ℝ F j) by
        simp [B_prod, b_prod, basisAt_apply (e := e) b_prod hbase]]
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hp,
        Riemannian.Tensor.chartLocalFrame_eq_symmL, map_zero]
    ext a b
    rcases a with i | j <;> rcases b with i' | j'
    · simp only [LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply, h.inner_eq,
        hB_inl, inner_zero_left, mul_zero, add_zero, Matrix.fromBlocks_apply₁₁,
        Riemannian.Tensor.chartGramMatrix_eq_toMatrix α.1 hbase1,
        Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α.1 hp1]
    · simp only [LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply, h.inner_eq,
        hB_inl, hB_inr, inner_zero_left, inner_zero_right, mul_zero, add_zero,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · simp only [LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply, h.inner_eq,
        hB_inl, hB_inr, inner_zero_left, inner_zero_right, mul_zero, add_zero,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · simp only [LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply, h.inner_eq,
        hB_inr, inner_zero_left, zero_add, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
        smul_eq_mul, Riemannian.Tensor.chartGramMatrix_eq_toMatrix α.2 hbase2,
        Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α.2 hp2]
  have hdet_prod : (LinearMap.BilinForm.toMatrix B_prod' (innerₗ (TangentSpace (I.prod J) p))).det =
      (Riemannian.Tensor.chartGramMatrix (I := I) α.1 p.1).det *
        ((φ p.1 ^ 2) ^ Module.finrank ℝ F *
          (Riemannian.Tensor.chartGramMatrix (I := J) α.2 p.2).det) := by
    have hreidx : LinearMap.BilinForm.toMatrix B_prod' (innerₗ (TangentSpace (I.prod J) p)) =
        Matrix.reindex σ σ
          (LinearMap.BilinForm.toMatrix B_prod (innerₗ (TangentSpace (I.prod J) p))) := by
      ext i j
      simp [hB_reindex, LinearMap.BilinForm.toMatrix_apply, Matrix.reindex_apply]
    rw [hreidx, Matrix.det_reindex_self, hgram_block, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_smul, Fintype.card_fin]
  have hdet_fin : (Riemannian.Tensor.chartGramMatrix (I := I.prod J) α p).det =
      (b_prod'.toMatrix b_fin).det ^ 2 *
        ((Riemannian.Tensor.chartGramMatrix (I := I) α.1 p.1).det *
          ((φ p.1 ^ 2) ^ Module.finrank ℝ F *
            (Riemannian.Tensor.chartGramMatrix (I := J) α.2 p.2).det)) := by
    rw [Riemannian.Tensor.chartGramMatrix_eq_toMatrix α hbase,
      ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix B_prod' B_fin
        (innerₗ (TangentSpace (I.prod J) p)),
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, htoMat, hdet_prod]
    ring
  rw [TauCeti.chartVolumeDensity_def, hdet_fin, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    Real.sqrt_mul (Riemannian.Tensor.chartGramMatrix_det_nonneg α.1 p.1),
    Real.sqrt_mul (by positivity),
    show (φ p.1 ^ 2) ^ Module.finrank ℝ F = (φ p.1 ^ Module.finrank ℝ F) ^ 2 by
      rw [← pow_mul, ← pow_mul, mul_comm],
    Real.sqrt_sq (pow_nonneg (hφ_pos p.1).le _),
    ← TauCeti.chartVolumeDensity_def, ← TauCeti.chartVolumeDensity_def]
  ring

private lemma basis_addHaar_prod_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (σ : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ F) ≃
      Fin (Module.finrank ℝ (E × F))) :
    let b_fin := Module.finBasis ℝ (E × F)
    let b_prod' := ((Module.finBasis ℝ E).prod (Module.finBasis ℝ F)).reindex σ
    b_fin.addHaar =
      (Real.toNNReal |(b_prod'.toMatrix b_fin).det|⁻¹) •
        ((Module.finBasis ℝ E).addHaar.prod (Module.finBasis ℝ F).addHaar) := by
  intro b_fin b_prod'
  have hc_pos : 0 < |(b_prod'.toMatrix b_fin).det| := by
    refine abs_pos.mpr fun h0 ↦ ?_
    have h1 := congrArg Matrix.det (b_prod'.toMatrix_mul_toMatrix_flip b_fin)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  rw [b_fin.addHaar_eq_iff, smul_apply, ENNReal.smul_def, smul_eq_mul,
    ← Module.Basis.prod_addHaar, ← Module.Basis.addHaar_reindex _ σ,
    Module.Basis.coe_parallelepiped, Measure.addHaar_parallelepiped, Module.Basis.det_apply]
  change ENNReal.ofReal |(b_prod'.toMatrix b_fin).det|⁻¹ *
      ENNReal.ofReal |(b_prod'.toMatrix b_fin).det| = 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
    ENNReal.ofReal_one]

private lemma riemannianVolume_warpedProd_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] [CompactSpace N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    [IsContinuousRiemannianBundle (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    {φ : M → ℝ} (h : IsWarpedProduct I J N φ) (hφ_cont : Continuous φ) (hφ_pos : ∀ x, 0 < φ x) :
    TauCeti.riemannianVolume (I.prod J) (M × N) =
      ((TauCeti.riemannianVolume I M).withDensity
          (fun x ↦ ENNReal.ofReal (φ x ^ Module.finrank ℝ F))).prod
        (TauCeti.riemannianVolume J N) := by
  classical
  have hρ_meas : Measurable (fun x : M ↦ ENNReal.ofReal (φ x ^ Module.finrank ℝ F)) :=
    ENNReal.continuous_ofReal.measurable.comp ((hφ_cont.pow _).measurable)
  have hfin_ρ : IsFiniteMeasure ((TauCeti.riemannianVolume I M).withDensity
      (fun x ↦ ENNReal.ofReal (φ x ^ Module.finrank ℝ F))) := by
    have hbd : ∃ C : ℝ, ∀ x : M, φ x ^ Module.finrank ℝ F ≤ C := by
      rcases isEmpty_or_nonempty M with hE | hne
      · exact ⟨0, fun x ↦ (hE.false x).elim⟩
      · obtain ⟨x₀⟩ := hne
        obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMaxOn ⟨x₀, mem_univ _⟩
          (hφ_cont.pow (Module.finrank ℝ F)).continuousOn
        exact ⟨φ xm ^ Module.finrank ℝ F, fun x ↦ hxm (mem_univ x)⟩
    obtain ⟨C, hC⟩ := hbd
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    refine (setLIntegral_mono_ae' MeasurableSet.univ (Eventually.of_forall fun x _ ↦
      ENNReal.ofReal_le_ofReal (hC x))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  symm
  rw [TauCeti.eq_riemannianVolume_iff]
  intro α
  have hsrc : (chartAt (ModelProd H G) α).source =
      (chartAt H α.1).source ×ˢ (chartAt G α.2).source := rfl
  rw [hsrc, ← Measure.prod_restrict,
    restrict_withDensity (chartAt H α.1).open_source.measurableSet,
    TauCeti.riemannianVolume_restrict_source α.1,
    TauCeti.riemannianVolume_restrict_source α.2]
  have hfin1 : IsFiniteMeasure (TauCeti.chartRiemannianVolume (I := I) α.1) := by
    rw [← TauCeti.riemannianVolume_restrict_source α.1]; infer_instance
  have hfin2 : IsFiniteMeasure (TauCeti.chartRiemannianVolume (I := J) α.2) := by
    rw [← TauCeti.riemannianVolume_restrict_source α.2]; infer_instance
  have hfin1' : IsFiniteMeasure ((TauCeti.chartRiemannianVolume (I := I) α.1).withDensity
      (fun x ↦ ENNReal.ofReal (φ x ^ Module.finrank ℝ F))) := by
    rw [← TauCeti.riemannianVolume_restrict_source α.1,
      ← restrict_withDensity (chartAt H α.1).open_source.measurableSet]
    infer_instance
  let σ : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ F) ≃
      Fin (Module.finrank ℝ (E × F)) :=
    Fintype.equivOfCardEq (by simp [Module.finrank_prod])
  let b_fin := Module.finBasis ℝ (E × F)
  let b_prod' := ((Module.finBasis ℝ E).prod (Module.finBasis ℝ F)).reindex σ
  let c : ℝ := |(b_prod'.toMatrix b_fin).det|
  have hc_pos : 0 < c := by
    refine abs_pos.mpr fun h0 ↦ ?_
    have h1 := congrArg Matrix.det (b_prod'.toMatrix_mul_toMatrix_flip b_fin)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  let e1 := extChartAt I α.1
  let e2 := extChartAt J α.2
  let e12 := extChartAt (I.prod J) α
  have he12_tgt : e12.target = e1.target ×ˢ e2.target := by
    simp only [e12, e1, e2, extChartAt_prod]; rfl
  have he1_tgt_meas : MeasurableSet e1.target := by
    simpa only [e1, Set.range_domRestrict, PartialEquiv.image_source_eq_target] using
      (TauCeti.measurableEmbedding_extChartAt_restrict (I := I) α.1).measurableSet_range
  have he2_tgt_meas : MeasurableSet e2.target := by
    simpa only [e2, Set.range_domRestrict, PartialEquiv.image_source_eq_target] using
      (TauCeti.measurableEmbedding_extChartAt_restrict (I := J) α.2).measurableSet_range
  ext s hs
  rw [Measure.prod_apply hs,
    lintegral_withDensity_eq_lintegral_mul _ hρ_meas
      (measurable_measure_prodMk_left hs),
    ← setLIntegral_univ,
    TauCeti.setLIntegral_chartRiemannianVolume (I := I) α.1 MeasurableSet.univ,
    TauCeti.chartRiemannianVolume_apply (I := I.prod J) α hs]
  have himg1 : e1 '' (univ ∩ e1.source) = e1.target := by
    rw [univ_inter, e1.image_source_eq_target]
  rw [himg1]
  have hmsEF : (Prod.instMeasurableSpace : MeasurableSpace (E × F)) =
      TauCeti.extChartAtMeasurableSpaceE :=
    let _ : MeasurableSpace (E × F) := Prod.instMeasurableSpace
    BorelSpace.measurable_eq
  have himg12_meas_borel :
      @MeasurableSet (E × F) TauCeti.extChartAtMeasurableSpaceE (e12 '' (s ∩ e12.source)) := by
    let _ : MeasurableSpace (E × F) := TauCeti.extChartAtMeasurableSpaceE
    have hR := TauCeti.measurableEmbedding_extChartAt_restrict (I := I.prod J) α
    rw [← Set.image_domRestrict]
    exact hR.measurableSet_image.mpr (hs.preimage measurable_subtypeVal)
  have hRHS_ind :
      @MeasureTheory.lintegral (E × F) TauCeti.extChartAtMeasurableSpaceE
        ((@Module.Basis.addHaar _ _ _ _ _ TauCeti.extChartAtMeasurableSpaceE
            TauCeti.extChartAtBorelSpaceE b_fin).restrict (e12 '' (s ∩ e12.source)))
        (fun y ↦ ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I.prod J) α (e12.symm y))) =
        @MeasureTheory.lintegral (E × F) Prod.instMeasurableSpace
          (((Module.finBasis ℝ E).addHaar.prod (Module.finBasis ℝ F).addHaar).restrict
            (e1.target ×ˢ e2.target))
          (fun y ↦ s.indicator (fun p ↦ ENNReal.ofReal
            (TauCeti.chartVolumeDensity (I := I) α.1 p.1 * φ p.1 ^ Module.finrank ℝ F) *
            ENNReal.ofReal (TauCeti.chartVolumeDensity (I := J) α.2 p.2)) (e12.symm y)) := by
    have himg12_sub : e12 '' (s ∩ e12.source) ⊆ e12.target :=
      (Set.image_mono inter_subset_right).trans e12.image_source_eq_target.subset
    have hcast : ∀ (m : MeasurableSpace (E × F)) (hm : m = Prod.instMeasurableSpace)
        [BorelSpace (α := E × F)],
        @MeasureTheory.lintegral (E × F) m
          ((@Module.Basis.addHaar _ _ _ _ _ m _ b_fin).restrict (e12 '' (s ∩ e12.source)))
          (fun y ↦ ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I.prod J) α (e12.symm y))) =
        @MeasureTheory.lintegral (E × F) Prod.instMeasurableSpace
          (((Module.finBasis ℝ E).addHaar.prod (Module.finBasis ℝ F).addHaar).restrict
            (e1.target ×ˢ e2.target))
          (fun y ↦ s.indicator (fun p ↦ ENNReal.ofReal
            (TauCeti.chartVolumeDensity (I := I) α.1 p.1 * φ p.1 ^ Module.finrank ℝ F) *
            ENNReal.ofReal (TauCeti.chartVolumeDensity (I := J) α.2 p.2)) (e12.symm y)) := by
      rintro m rfl _
      have himg12_meas : @MeasurableSet (E × F) Prod.instMeasurableSpace
          (e12 '' (s ∩ e12.source)) := hmsEF.symm ▸ himg12_meas_borel
      have he12_tgt_meas : @MeasurableSet (E × F) Prod.instMeasurableSpace
          (e1.target ×ˢ e2.target) := he1_tgt_meas.prod he2_tgt_meas
      have hhaar := basis_addHaar_prod_eq (E := E) (F := F) σ
      let _ : MeasurableSpace (E × F) := Prod.instMeasurableSpace
      rw [hhaar, Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
      change ENNReal.ofReal c⁻¹ * _ = _
      rw [← lintegral_const_mul' _ _ (by simp),
        ← lintegral_indicator himg12_meas, ← lintegral_indicator he12_tgt_meas]
      refine lintegral_congr fun y ↦ ?_
      by_cases hyt : y ∈ e1.target ×ˢ e2.target
      · have hyt12 : y ∈ e12.target := he12_tgt.symm ▸ hyt
        have hp_src : e12.symm y ∈ (chartAt (ModelProd H G) α).source := by
          simpa only [e12, extChartAt_source] using e12.map_target hyt12
        have hmem : y ∈ e12 '' (s ∩ e12.source) ↔ e12.symm y ∈ s := by
          constructor
          · rintro ⟨q, ⟨hqs, hqsrc⟩, rfl⟩; rwa [e12.left_inv hqsrc]
          · intro hys; exact ⟨e12.symm y, ⟨hys, e12.map_target hyt12⟩, e12.right_inv hyt12⟩
        by_cases hys : e12.symm y ∈ s
        · rw [Set.indicator_of_mem (hmem.mpr hys), Set.indicator_of_mem hyt,
            Set.indicator_of_mem hys,
            chartVolumeDensity_warpedProd_eq h hφ_pos σ α (e12.symm y) hp_src,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
            ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul,
            ENNReal.ofReal_mul (mul_nonneg (TauCeti.chartVolumeDensity_nonneg _ _)
              (pow_nonneg (hφ_pos _).le _))]
        · rw [Set.indicator_of_notMem (mt hmem.mp hys), Set.indicator_of_mem hyt,
            Set.indicator_of_notMem hys]
      · rw [Set.indicator_of_notMem (fun hy ↦ hyt (he12_tgt ▸ himg12_sub hy)),
          Set.indicator_of_notMem hyt]
    exact hcast TauCeti.extChartAtMeasurableSpaceE hmsEF.symm
  let _ : MeasurableSpace (E × F) := Prod.instMeasurableSpace
  change _ = @MeasureTheory.lintegral (E × F) TauCeti.extChartAtMeasurableSpaceE
    ((@Module.Basis.addHaar _ _ _ _ _ TauCeti.extChartAtMeasurableSpaceE
        TauCeti.extChartAtBorelSpaceE b_fin).restrict (e12 '' (s ∩ e12.source)))
    (fun y ↦ ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I.prod J) α (e12.symm y)))
  rw [hRHS_ind, ← Measure.prod_restrict, lintegral_prod]
  · refine setLIntegral_congr_fun he1_tgt_meas fun y1 hy1 ↦ ?_
    rw [Pi.mul_apply, TauCeti.chartRiemannianVolume_apply (I := J) α.2
      (hs.preimage measurable_prodMk_left)]
    have himg2_sub : e2 '' ((Prod.mk (e1.symm y1) ⁻¹' s) ∩ e2.source) ⊆ e2.target :=
      (Set.image_mono inter_subset_right).trans e2.image_source_eq_target.subset
    have himg2_meas : MeasurableSet (e2 '' ((Prod.mk (e1.symm y1) ⁻¹' s) ∩ e2.source)) := by
      have hR := TauCeti.measurableEmbedding_extChartAt_restrict (I := J) α.2
      rw [← Set.image_domRestrict]
      exact hR.measurableSet_image.mpr
        ((hs.preimage measurable_prodMk_left).preimage measurable_subtypeVal)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (TauCeti.chartVolumeDensity_nonneg _ _),
      ← lintegral_const_mul' _ _ (by simp),
      ← lintegral_indicator himg2_meas, ← lintegral_indicator he2_tgt_meas]
    refine lintegral_congr fun y2 ↦ ?_
    by_cases hy2 : y2 ∈ e2.target
    · have hmem2 : y2 ∈ e2 '' ((Prod.mk (e1.symm y1) ⁻¹' s) ∩ e2.source) ↔
          (e1.symm y1, e2.symm y2) ∈ s :=
        ⟨fun ⟨_, ⟨hqs, hqsrc⟩, hq⟩ ↦ by simpa [← hq, e2.left_inv hqsrc] using hqs,
          fun hqs ↦ ⟨e2.symm y2, ⟨hqs, e2.map_target hy2⟩, e2.right_inv hy2⟩⟩
      have he12_eq : e12.symm (y1, y2) = (e1.symm y1, e2.symm y2) := rfl
      by_cases hqs : (e1.symm y1, e2.symm y2) ∈ s
      · rw [Set.indicator_of_mem (hmem2.mpr hqs), Set.indicator_of_mem hy2, he12_eq,
          Set.indicator_of_mem hqs]
      · rw [Set.indicator_of_notMem (mt hmem2.mp hqs), Set.indicator_of_mem hy2, he12_eq,
          Set.indicator_of_notMem hqs]
    · rw [Set.indicator_of_notMem (fun hy ↦ hy2 (himg2_sub hy)), Set.indicator_of_notMem hy2]
  · rw [Measure.prod_restrict]
    have himg12_meas : @MeasurableSet (E × F) Prod.instMeasurableSpace
        (e12 '' (s ∩ e12.source)) := hmsEF.symm ▸ himg12_meas_borel
    have he12_tgt_meas : MeasurableSet (e1.target ×ˢ e2.target) := he1_tgt_meas.prod he2_tgt_meas
    have hcont_symm : ContinuousOn e12.symm (e1.target ×ˢ e2.target) :=
      he12_tgt ▸ continuousOn_extChartAt_symm (I := I.prod J) α
    have hcont1 : ContinuousOn (fun p : M × N ↦
        TauCeti.chartVolumeDensity (I := I) α.1 p.1 * φ p.1 ^ Module.finrank ℝ F) e12.source := by
      have _ : IsManifold I (0 + 1) M := by simpa only [zero_add] using ‹IsManifold I 1 M›
      have _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
        IsContinuousRiemannianBundle.toIsContMDiffZero
      have hc1 : ContinuousOn (TauCeti.chartVolumeDensity (I := I) α.1) e1.source := by
        simpa only [e1, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
          (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 0) α.1).continuousOn
      refine (hc1.comp continuous_fst.continuousOn fun p hp ↦ ?_).mul
        ((hφ_cont.pow _).comp continuous_fst).continuousOn
      rw [extChartAt_source] at hp ⊢; exact hp.1
    have hcont2 : ContinuousOn (fun p : M × N ↦
        TauCeti.chartVolumeDensity (I := J) α.2 p.2) e12.source := by
      have _ : IsManifold J (0 + 1) N := by simpa only [zero_add] using ‹IsManifold J 1 N›
      have _ : IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y) :=
        IsContinuousRiemannianBundle.toIsContMDiffZero
      have hc2 : ContinuousOn (TauCeti.chartVolumeDensity (I := J) α.2) e2.source := by
        simpa only [e2, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
          (TauCeti.contMDiffOn_chartVolumeDensity (I := J) (n := 0) α.2).continuousOn
      refine hc2.comp continuous_snd.continuousOn fun p hp ↦ ?_
      rw [extChartAt_source] at hp ⊢; exact hp.2
    have hmeas_prod : AEMeasurable
        (fun y : E × F ↦ ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α.1 (e12.symm y).1 *
            φ (e12.symm y).1 ^ Module.finrank ℝ F) *
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := J) α.2 (e12.symm y).2))
        (((Module.finBasis ℝ E).addHaar.prod (Module.finBasis ℝ F).addHaar).restrict
          (e1.target ×ˢ e2.target)) :=
      ((ENNReal.continuous_ofReal.comp_continuousOn
          (hcont1.comp hcont_symm fun y hy ↦ e12.map_target (he12_tgt.symm ▸ hy))).aemeasurable
          he12_tgt_meas).mul
        ((ENNReal.continuous_ofReal.comp_continuousOn
          (hcont2.comp hcont_symm fun y hy ↦ e12.map_target (he12_tgt.symm ▸ hy))).aemeasurable
          he12_tgt_meas)
    refine (hmeas_prod.indicator himg12_meas).congr ?_
    filter_upwards [ae_restrict_mem he12_tgt_meas] with y hy
    have hy12 : y ∈ e12.target := he12_tgt.symm ▸ hy
    have hmem : y ∈ e12 '' (s ∩ e12.source) ↔ e12.symm y ∈ s :=
      ⟨fun ⟨_, ⟨hqs, hqsrc⟩, hq⟩ ↦ by rwa [← hq, e12.left_inv hqsrc],
        fun hys ↦ ⟨e12.symm y, ⟨hys, e12.map_target hy12⟩, e12.right_inv hy12⟩⟩
    by_cases hys : e12.symm y ∈ s
    · rw [Set.indicator_of_mem (hmem.mpr hys), Set.indicator_of_mem hys]
    · rw [Set.indicator_of_notMem (mt hmem.mp hys), Set.indicator_of_notMem hys]

variable {a b : ℝ} [hab : Fact (a < b)] {m : ℕ} {f : ℝ → ℝ}
  {hf_smooth : ContDiff ℝ ∞ f} {hf_pos : ∀ t ∈ Icc a b, 0 < f t}

/-- The Riemannian volume of the round unit sphere `S^m` is strictly positive for every `m : ℕ`. -/
theorem sphere_volume_pos (m : ℕ) :
    0 < (TauCeti.riemannianVolume (𝓡 m)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) univ).toReal := by
  have hne : (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).Nonempty :=
    ⟨⟨EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm]; simp⟩, mem_univ _⟩
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos _ hne).ne' (measure_lt_top _ _).ne

/-- Pushforward of the Riemannian volume of `[a, b] ×_f S^m` under `WithMetric.ofWithMetric`:
it equals `(Vol_{[a, b]} with density f^m) × Vol_{S^m}`. -/
theorem map_ofWithMetric_riemannianVolume_warpedIntervalSphere :
    Measure.map WithMetric.ofWithMetric
        (TauCeti.riemannianVolume ((𝓡∂ 1).prod (𝓡 m))
          (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))) =
      ((TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric a b))).withDensity
          (fun x ↦ ENNReal.ofReal (f (flatIccCoord a b x) ^ m))).prod
        (TauCeti.riemannianVolume (𝓡 m)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) := by
  let _ : SecondCountableTopology (WithMetric (flatIccMetric a b)) :=
    (WithMetric.homeomorph (flatIccMetric a b)).isInducing.secondCountableTopology
  let _ : RiemannianBundle (fun q : WithMetric (flatIccMetric a b) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      TangentSpace ((𝓡∂ 1).prod (𝓡 m)) q) :=
    ⟨(warpedIntervalSphereMetric a b m f hf_smooth hf_pos).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))
      (fun q : WithMetric (flatIccMetric a b) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        TangentSpace ((𝓡∂ 1).prod (𝓡 m)) q) :=
    Bundle.instIsContinuousRiemannianBundle
      (warpedIntervalSphereMetric a b m f hf_smooth hf_pos).toContinuousRiemannianMetric
  have hφ_cont : Continuous (f ∘ flatIccCoord a b) :=
    hf_smooth.continuous.comp (contMDiff_flatIccCoord (a := a) (b := b) (k := ∞)).continuous
  have hφ_pos : ∀ x : WithMetric (flatIccMetric a b), 0 < (f ∘ flatIccCoord a b) x := fun x ↦ by
    rw [Function.comp_apply, flatIccCoord_def]; exact hf_pos _ x.ofWithMetric.property
  rw [(TauCeti.WithMetric.measurePreserving_ofWithMetric
    (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)).map_eq,
    riemannianVolume_warpedProd_eq
      (isWarpedProduct_warpedIntervalSphere a b m f hf_smooth hf_pos) hφ_cont hφ_pos,
    finrank_euclideanSpace_fin]
  rfl

/-- Integration of a radial continuous function `u(x, y) = g (flatIccCoord a b x)` against the
Riemannian volume of `[a, b] ×_f S^m`:
`∫ u dV = Vol(S^m) * ∫_a^b g(t) f(t)^m dt`. -/
theorem integral_radial_warpedIntervalSphere {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos),
        g (flatIccCoord a b p.ofWithMetric.1)
        ∂(TauCeti.riemannianVolume ((𝓡∂ 1).prod (𝓡 m))
          (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)))) =
      (TauCeti.riemannianVolume (𝓡 m)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) univ).toReal *
        ∫ t in a..b, g t * f t ^ m := by
  have hemb : MeasurableEmbedding (WithMetric.ofWithMetric :
      WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) →
        WithMetric (flatIccMetric a b) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
    simpa only [WithMetric.coe_homeomorph] using
      (WithMetric.homeomorph
        (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)).measurableEmbedding
  have hg_cont : Continuous (fun q : WithMetric (flatIccMetric a b) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ g (flatIccCoord a b q.1)) :=
    hg.comp ((contMDiff_flatIccCoord (a := a) (b := b) (k := ∞)).continuous.comp continuous_fst)
  rw [show (∫ p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos),
        g (flatIccCoord a b p.ofWithMetric.1)
        ∂(TauCeti.riemannianVolume ((𝓡∂ 1).prod (𝓡 m))
          (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)))) =
      ∫ q, g (flatIccCoord a b q.1)
        ∂(Measure.map WithMetric.ofWithMetric (TauCeti.riemannianVolume ((𝓡∂ 1).prod (𝓡 m))
          (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)))) from
      (integral_map hemb.measurable.aemeasurable hg_cont.aestronglyMeasurable).symm,
    map_ofWithMetric_riemannianVolume_warpedIntervalSphere]
  have hφ_cont : Continuous (f ∘ flatIccCoord a b) :=
    hf_smooth.continuous.comp (contMDiff_flatIccCoord (a := a) (b := b) (k := ∞)).continuous
  have hφ_pos : ∀ x : WithMetric (flatIccMetric a b), 0 < f (flatIccCoord a b x) := fun x ↦ by
    rw [flatIccCoord_def]; exact hf_pos _ x.ofWithMetric.property
  have hfin_w : IsFiniteMeasure ((TauCeti.riemannianVolume (𝓡∂ 1)
      (WithMetric (flatIccMetric a b))).withDensity
      (fun x ↦ ENNReal.ofReal (f (flatIccCoord a b x) ^ m))) := by
    obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMaxOn
      ⟨WithMetric.toWithMetric (flatIccMetric a b) ⊥, mem_univ _⟩
      (hφ_cont.pow m).continuousOn
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    refine (setLIntegral_mono_ae' MeasurableSet.univ (Eventually.of_forall fun x _ ↦
      ENNReal.ofReal_le_ofReal (hxm (mem_univ x)))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  rw [integral_prod _
    (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [integral_const, smul_eq_mul, Measure.real_def]
  rw [integral_const_mul]; congr 1
  have hmeas_w : Measurable (fun x : WithMetric (flatIccMetric a b) ↦
      ENNReal.ofReal (f (flatIccCoord a b x) ^ m)) :=
    ENNReal.continuous_ofReal.measurable.comp (hφ_cont.pow m).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_w
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hfun : (fun x : WithMetric (flatIccMetric a b) ↦
        (ENNReal.ofReal (f (flatIccCoord a b x) ^ m)).toReal • g (flatIccCoord a b x)) =
      fun x ↦ g (flatIccCoord a b x) * f (flatIccCoord a b x) ^ m := funext fun x ↦ by
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg (hφ_pos x).le m), mul_comm]
  rw [hfun]
  exact integral_comp_flatIccCoord (fun t ↦ g t * f t ^ m)
    (hg.mul (hf_smooth.continuous.pow m)).continuousOn

/-- Total Riemannian volume of `[a, b] ×_f S^m`:
`Vol([a, b] ×_f S^m) = Vol(S^m) * ∫_a^b f(t)^m dt`. -/
theorem volume_warpedIntervalSphere :
    (TauCeti.riemannianVolume ((𝓡∂ 1).prod (𝓡 m))
        (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) univ).toReal =
      (TauCeti.riemannianVolume (𝓡 m)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) univ).toReal *
        ∫ t in a..b, f t ^ m := by
  have h := integral_radial_warpedIntervalSphere (a := a) (b := b) (m := m) (f := f)
    (hf_smooth := hf_smooth) (hf_pos := hf_pos) (g := fun _ ↦ (1 : ℝ)) continuous_const
  simpa only [integral_const, smul_eq_mul, mul_one, Measure.real_def, one_mul] using h

/-- Variational upper bound for `firstNeumannPLaplaceEigenvalue` on `[a, b] ×_f S^m` via radial
`C¹` test functions `u(x, y) = g (flatIccCoord a b x)`: `u` lies in `neumannZeroMeanCone` and
`λ_{1,p}([a, b] ×_f S^m) ≤ (∫_a^b |g'(t)|^p f(t)^m dt) / (∫_a^b |g(t)|^p f(t)^m dt)`. -/
theorem firstNeumannPLaplaceEigenvalue_warpedIntervalSphere_le {p : ℝ} (hp : 1 < p)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hmean : ∫ t in a..b, signedPower p (g t) * f t ^ m = 0)
    (hpos : 0 < ∫ t in a..b, |g t| ^ p * f t ^ m) :
    let M := WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)
    let u : M → ℝ := fun q ↦ g (flatIccCoord a b q.ofWithMetric.1)
    u ∈ neumannZeroMeanCone (M := M) ((𝓡∂ 1).prod (𝓡 m)) p ∧
      firstNeumannPLaplaceEigenvalue (M := M) ((𝓡∂ 1).prod (𝓡 m)) p ≤
        (∫ t in a..b, |deriv g t| ^ p * f t ^ m) / (∫ t in a..b, |g t| ^ p * f t ^ m) := by
  intro M u
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hu_c1 : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ) 1 u :=
    hg.contMDiff.comp ((contMDiff_flatIccCoord (a := a) (b := b) (k := 1)).comp
      (contMDiff_fst.comp WithMetric.contMDiff_ofWithMetric))
  have hS_pos : 0 < (TauCeti.riemannianVolume (𝓡 m)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) univ).toReal :=
    sphere_volume_pos m
  have hint_abs : (∫ q : M, |u q| ^ p ∂(TauCeti.riemannianVolume ((𝓡∂ 1).prod (𝓡 m)) M)) =
      (TauCeti.riemannianVolume (𝓡 m)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) univ).toReal *
        ∫ t in a..b, |g t| ^ p * f t ^ m :=
    integral_radial_warpedIntervalSphere (hg.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le)
  have hint_signed : (∫ q : M, signedPower p (u q)
        ∂(TauCeti.riemannianVolume ((𝓡∂ 1).prod (𝓡 m)) M)) = 0 := by
    rw [show (fun q : M ↦ signedPower p (u q)) =
          fun q : M ↦ (signedPower p ∘ g) (flatIccCoord a b q.ofWithMetric.1) from rfl,
      integral_radial_warpedIntervalSphere ((continuous_signedPower hp).comp hg.continuous)]
    simp only [Function.comp_apply, hmean, mul_zero]
  have hint_grad : (∫ q : M, ‖mgradient ((𝓡∂ 1).prod (𝓡 m)) u q‖ ^ p
        ∂(TauCeti.riemannianVolume ((𝓡∂ 1).prod (𝓡 m)) M)) =
      (TauCeti.riemannianVolume (𝓡 m)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) univ).toReal *
        ∫ t in a..b, |deriv g t| ^ p * f t ^ m := by
    have heq : (fun q : M ↦ ‖mgradient ((𝓡∂ 1).prod (𝓡 m)) u q‖ ^ p) =
        fun q : M ↦ |deriv g (flatIccCoord a b q.ofWithMetric.1)| ^ p := funext fun q ↦ by
      rw [norm_mgradient_radial q (hg.differentiable one_ne_zero _)]
    rw [heq]
    exact integral_radial_warpedIntervalSphere
      ((hg.continuous_deriv le_rfl).abs.rpow_const fun _ ↦ Or.inr hp0.le)
  have hcone : u ∈ neumannZeroMeanCone (M := M) ((𝓡∂ 1).prod (𝓡 m)) p := by
    rw [mem_neumannZeroMeanCone_iff]
    refine ⟨⟨mgradient ((𝓡∂ 1).prod (𝓡 m)) u, hasWeakMGradientLp_of_contMDiff hp0 hu_c1⟩,
      ?_, ?_, hint_signed⟩
    · rw [hint_abs]
      exact mul_pos hS_pos hpos
    · exact ((continuous_signedPower hp).comp hu_c1.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  refine ⟨hcone, ?_⟩
  have hle := firstNeumannPLaplaceEigenvalue_le_pRayleighQuotient hp0 hu_c1 hcone
  rw [pRayleighQuotient_def, hint_grad, hint_abs,
    mul_div_mul_left _ _ hS_pos.ne'] at hle
  exact hle

end WarpedVolume

end RadialCalculusAndVolume

end TauCeti.Manifold

end
