/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SecondFundamentalForm
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Submanifold Pullback Calculus, Product-Ambient Formulas, and Concrete Witnesses

Pullback gradient and Hessian laws along isometric immersions, product-ambient Riemannian gradient,
Hessian, and sectional curvature identities, codimension-one normal collinearity, and flat vs.
spherical concrete witnesses built on `PaperLib.Geometry.Riemannian.SecondFundamentalForm`.

## Main declarations

- `TauCeti.Manifold.mgradient_add_starProjection_eq_of_isIsometricImmersion`,
  `TauCeti.Manifold.norm_sq_mgradient_eq_add_of_isIsometricImmersion`,
  `TauCeti.Manifold.norm_mgradient_comp_le_of_isIsometricImmersion`,
  `TauCeti.Manifold.hessian_comp_isIsometricImmersion`: pullback gradient and Hessian formulas.
- `TauCeti.Manifold.mgradient_comp_fst`, `TauCeti.Manifold.hessian_comp_fst`,
  `TauCeti.Manifold.mgradient_comp_snd`, `TauCeti.Manifold.hessian_comp_snd`,
  `TauCeti.Manifold.sectionalCurvature_prod_fst`,
  `TauCeti.Manifold.inner_curvatureTensor_prod_euclideanSpace`,
  `TauCeti.Manifold.exists_smul_eq_of_finrank_orthogonal_eq_one`,
  `TauCeti.Manifold.inner_secondFundamentalForm_eq_of_codim_one`: product-ambient Riemannian helpers
  and codimension-one normal collinearity.
- `TauCeti.Manifold.manifoldSecondFundamentalForm_euclideanSpaceIncl_eq_zero`,
  `TauCeti.Manifold.norm_manifoldSecondFundamentalForm_sphere_two`,
  `TauCeti.Manifold.sectionalCurvature_sphere_two_eq_one`: flat and spherical concrete witnesses.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Set VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 3. Pullback gradient and Hessian formulas -/

section PullbackGradientHessian

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

/-- **Orthogonal decomposition of the ambient gradient along an isometric immersion**. -/
theorem mgradient_add_starProjection_eq_of_isIsometricImmersion
    [IsManifold I_M 1 M] [IsManifold I_N 1 N]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 1 φ) {f : N → ℝ} {x : M}
    (hf : MDifferentiableAt I_N 𝓘(ℝ) f (φ x)) :
    mfderiv I_M I_N φ x (mgradient I_M (f ∘ φ) x) +
        (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection
          (mgradient I_N f (φ x)) =
      mgradient I_N f (φ x) := by
  let K := LinearMap.range (mfderiv I_M I_N φ x).toLinearMap
  have hdiff_orth :
      mgradient I_N f (φ x) - mfderiv I_M I_N φ x (mgradient I_M (f ∘ φ) x) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩
    change inner ℝ (mfderiv I_M I_N φ x w)
      (mgradient I_N f (φ x) - mfderiv I_M I_N φ x (mgradient I_M (f ∘ φ) x)) = 0
    rw [inner_sub_right, hφ.inner_mfderiv,
      real_inner_comm (mgradient I_N f (φ x)), real_inner_comm (mgradient I_M (f ∘ φ) x),
      inner_mgradient_comp hf (hφ.mdifferentiableAt one_ne_zero x), sub_self]
  have hproj := Submodule.starProjection_eq_self_iff.mpr hdiff_orth
  have h0 : Kᗮ.starProjection (mfderiv I_M I_N φ x (mgradient I_M (f ∘ φ) x)) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero
      (LinearMap.mem_range_self (mfderiv I_M I_N φ x).toLinearMap _)
  rw [map_sub, h0, sub_zero] at hproj
  change mfderiv I_M I_N φ x (mgradient I_M (f ∘ φ) x) +
      Kᗮ.starProjection (mgradient I_N f (φ x)) = mgradient I_N f (φ x)
  rw [hproj]; abel

/-- **Pythagorean gradient decomposition** along a `C¹` isometric immersion `φ : M → N`. -/
theorem norm_sq_mgradient_eq_add_of_isIsometricImmersion
    [IsManifold I_M 1 M] [IsManifold I_N 1 N]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 1 φ) {f : N → ℝ} {x : M}
    (hf : MDifferentiableAt I_N 𝓘(ℝ) f (φ x)) :
    ‖mgradient I_N f (φ x)‖ ^ 2 =
      ‖mgradient I_M (f ∘ φ) x‖ ^ 2 +
        ‖(LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection
          (mgradient I_N f (φ x))‖ ^ 2 := by
  have horth : inner ℝ (mfderiv I_M I_N φ x (mgradient I_M (f ∘ φ) x))
      ((LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection
        (mgradient I_N f (φ x))) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _)
      (Submodule.starProjection_apply_mem _ _)
  conv_lhs => rw [← mgradient_add_starProjection_eq_of_isIsometricImmersion hφ hf]
  rw [norm_add_sq_real, horth, mul_zero, add_zero, hφ.norm_mfderiv]

/-- The intrinsic gradient norm of `f ∘ φ` is bounded by the ambient gradient norm of `f`. -/
theorem norm_mgradient_comp_le_of_isIsometricImmersion
    [IsManifold I_M 1 M] [IsManifold I_N 1 N]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 1 φ) {f : N → ℝ} {x : M}
    (hf : MDifferentiableAt I_N 𝓘(ℝ) f (φ x)) :
    ‖mgradient I_M (f ∘ φ) x‖ ≤ ‖mgradient I_N f (φ x)‖ := by
  have hpyth := norm_sq_mgradient_eq_add_of_isIsometricImmersion hφ hf
  nlinarith [norm_nonneg (mgradient I_M (f ∘ φ) x), norm_nonneg (mgradient I_N f (φ x)),
    sq_nonneg ‖(LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection
      (mgradient I_N f (φ x))‖]

/-- **Pullback Hessian formula**: for a `C²` isometric immersion `φ : M → N` and `C²` `f : N → ℝ`,
`Hess^M(f ∘ φ)_x(u, v) = Hess^N f_{φ x}(dφ u, dφ v) + ⟪∇^N f(φ x), II_φ(x)(u, v)⟫`. -/
theorem hessian_comp_isIsometricImmersion
    [I_M.Boundaryless] [T2Space M] [IsManifold I_M ∞ M]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    [IsManifold I_N 2 N]
    [IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y)]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ) {f : N → ℝ} {x : M}
    (hf : ContMDiffAt I_N 𝓘(ℝ) 2 f (φ x)) (u v : TangentSpace I_M x) :
    hessian I_M (f ∘ φ) x u v =
      hessian I_N f (φ x) (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) +
        inner ℝ (mgradient I_N f (φ x)) (manifoldSecondFundamentalForm I_M I_N φ x u v) := by
  let _ : IsManifold I_N (1 + 1) N := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I_N 2 N)
  have hφ_cmd : ContMDiffAt I_M I_N 2 φ x := hφ.contMDiff.contMDiffAt
  let V : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M v
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I_M E_M v
  have hM := hessian_apply_eq_mvfderiv_sub x (hf.comp x hφ_cmd) (FiberBundle.extend E_M u) V hV
  simp only [V, FiberBundle.extend_apply_self] at hM
  set γ := maximalGeodesic I_M M x u
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x u
  have hs_nhds : geodesicInterval I_M M x u ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hγ0 : γ 0 = x := maximalGeodesic_zero x u
  have hφγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I_N (φ ∘ γ) 0 :=
    (hφ.mdifferentiableAt (by norm_num) (γ 0)).comp 0 hγ_md
  have hG_N : MDiffAt (T% (mgradient I_N f)) (φ (γ 0)) := by
    rw [hγ0]
    exact (show ContMDiffAt I_N I_N.tangent 1 (T% (mgradient I_N f)) (φ x) by
      simpa only [one_add_one_eq_two] using contMDiffAt_mgradient (I := I_N) (n := 1)
        (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt one_ne_zero
  have hG_coord := differentiableAt_sectionCoord (φ ∘ γ)
    (fun r ↦ mgradient I_N f ((φ ∘ γ) r)) (hG_N.comp 0 hφγ_md)
    (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) _)
  have hV_M_coord := differentiableAt_sectionCoord γ (fun r ↦ V (γ r))
    ((by rwa [hγ0] : MDiffAt (T% V) (γ 0)).comp 0 hγ_md)
    (FiberBundle.mem_baseSet_trivializationAt E_M (TangentSpace I_M) _)
  have hV_N_coord := (by rwa [hγ0] : ContMDiffAt I_M I_N 2 φ (γ 0)
    ).differentiableAt_sectionCoord_mfderiv le_rfl hγ_md hV_M_coord
  have hfun_eq : (fun r ↦ mvfderiv I_M (f ∘ φ) (γ r) (V (γ r))) =ᶠ[𝓝 (0 : ℝ)] fun r ↦
      inner ℝ (mgradient I_N f ((φ ∘ γ) r)) (mfderiv I_M I_N φ (γ r) (V (γ r))) := by
    filter_upwards [hφγ_md.continuousAt.tendsto.eventually
      (show ∀ᶠ y in 𝓝 (φ (γ 0)), MDifferentiableAt I_N 𝓘(ℝ) f y by
        rw [hγ0]; exact hf.eventually_mdifferentiableAt (by norm_num))] with r hr
    rw [← inner_mgradient]
    exact inner_mgradient_comp (I := I_M) (I' := I_N) (φ := φ) (g := f) (x := γ r)
      hr (hφ.mdifferentiableAt (by norm_num) (γ r)) (V (γ r))
  have hdiff_mvf : MDiffAt (fun y ↦ mvfderiv I_M (f ∘ φ) y (V y)) (γ 0) := by
    let _ : IsManifold I_M 1 M := IsManifold.of_le (n := ∞) (by simp)
    rw [hγ0]; exact TauCeti.mdifferentiableAt_mvfderiv_apply (hf.comp x hφ_cmd) le_rfl hV
  have huniq := (hasDerivAt_comp_curve hdiff_mvf (hasMFDerivAt_curveVelocity hγ_md)).unique
    (((isMetricCompatible_leviCivitaConnection I_N).hasDerivAt_inner_alongCurve
      hφγ_md hG_coord hV_N_coord).congr_of_eventuallyEq hfun_eq)
  rw [alongCurve_pullback (leviCivitaConnection I_N N) (φ ∘ γ) (mgradient I_N f)
      (hasMFDerivAt_curveVelocity hφγ_md) hG_N,
    alongCurve_mfderiv_comp_eq_ambientCovDerivAlong (by rwa [hγ0]) (by rwa [hγ0]) hγ_md,
    show curveVelocity I_N (φ ∘ γ) 0 = mfderiv I_M I_N φ (γ 0) (curveVelocity I_M γ 0) by
      rw [curveVelocity_apply, curveVelocity_apply]
      exact mfderiv_comp_apply 0 (hφ.mdifferentiableAt (by norm_num) (γ 0)) hγ_md (1 : ℝ)]
    at huniq
  have hcast : ∀ (y : M) (hy : y = x) (u' : TangentSpace I_M y), HEq u' u →
      mvfderiv I_M (fun z ↦ mvfderiv I_M (f ∘ φ) z (V z)) y u' =
        inner ℝ (leviCivitaConnection I_N N (mgradient I_N f) (φ y) (mfderiv I_M I_N φ y u'))
            (mfderiv I_M I_N φ y (V y)) +
          inner ℝ (mgradient I_N f (φ y)) (ambientCovDerivAlong I_M I_N φ V y u') →
      mvfderiv I_M (fun z ↦ mvfderiv I_M (f ∘ φ) z (V z)) x u =
        hessian I_N f (φ x) (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) +
          inner ℝ (mgradient I_N f (φ x)) (ambientCovDerivAlong I_M I_N φ V x u) := by
    rintro y rfl u' hu' h; rcases heq_iff_eq.mp hu' with rfl
    simpa only [V, FiberBundle.extend_apply_self,
      I_N.hessian_eq_inner_leviCivitaConnection_mgradient] using h
  have hgauss := ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm hφ hV u
  simp only [V, FiberBundle.extend_apply_self] at hgauss
  rw [hM, hcast (γ 0) hγ0 (curveVelocity I_M γ 0)
      (by rw [← curveVelocityWithin_of_mem_nhds hs_nhds]; exact hgeo.velocity_heq) huniq,
    hgauss, inner_add_right, ← inner_mgradient,
    inner_mgradient_comp (hf.mdifferentiableAt (by norm_num))
      (hφ.mdifferentiableAt (by norm_num) x)]
  ring

end PullbackGradientHessian

/-! ### 4. Product-ambient Riemannian helpers and codimension-one normal collinearity -/

section ProductAndCodimOne

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Gradient of `f ∘ Prod.fst` on a Riemannian product `M₁ × M₂`. -/
theorem mgradient_comp_fst [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    (f : M₁ → ℝ) (p : M₁ × M₂) :
    tangentSpaceProdEquiv p (mgradient (I₁.prod I₂) (f ∘ Prod.fst) p) =
      (mgradient I₁ f p.1, 0) := by
  apply (tangentSpaceProdEquiv p).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]; apply ext_inner_right ℝ; intro v
  rw [inner_mgradient, TauCeti.mvfderiv_comp_fst_apply, inner_tangentSpace_prod,
    ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, add_zero, tangentSpaceProdEquiv_apply]
  exact (inner_mgradient (I := I₁) (f := f) (x := p.1) v.1).symm

/-- Gradient of `g ∘ Prod.snd` on a Riemannian product `M₁ × M₂`. -/
theorem mgradient_comp_snd [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    (g : M₂ → ℝ) (p : M₁ × M₂) :
    tangentSpaceProdEquiv p (mgradient (I₁.prod I₂) (g ∘ Prod.snd) p) =
      (0, mgradient I₂ g p.2) := by
  apply (tangentSpaceProdEquiv p).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]; apply ext_inner_right ℝ; intro v
  rw [inner_mgradient, TauCeti.mvfderiv_comp_snd_apply, inner_tangentSpace_prod,
    ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add, tangentSpaceProdEquiv_apply]
  exact (inner_mgradient (I := I₂) (f := g) (x := p.2) v.2).symm

/-- Hessian of `f ∘ Prod.fst` on a Riemannian product `M₁ × M₂`. -/
theorem hessian_comp_fst [IsManifold I₁ 2 M₁] [IsManifold I₂ 2 M₂]
    [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    {f : M₁ → ℝ} {p : M₁ × M₂} (hf : ContMDiffAt I₁ 𝓘(ℝ) 2 f p.1)
    (u v : TangentSpace (I₁.prod I₂) p) :
    hessian (I₁.prod I₂) (f ∘ Prod.fst) p u v =
      hessian I₁ f p.1 (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 := by
  let _ : IsManifold I₁ (1 + 1) M₁ := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I₁ 2 M₁)
  have hG1 : MDiffAt (T% (mgradient I₁ f)) p.1 :=
    (show ContMDiffAt I₁ I₁.tangent 1 (T% (mgradient I₁ f)) p.1 by
      simpa only [one_add_one_eq_two] using contMDiffAt_mgradient (I := I₁) (n := 1)
        (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt one_ne_zero
  have hgrad_eq :
      mgradient (I₁.prod I₂) (f ∘ Prod.fst) = prodVectorField (mgradient I₁ f) (fun _ ↦ 0) :=
    funext fun q ↦ (tangentSpaceProdEquiv q).injective <| by
      rw [mgradient_comp_fst (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂),
        tangentSpaceProdEquiv_prodVectorField]
  rw [(I₁.prod I₂).hessian_eq_inner_leviCivitaConnection_mgradient, hgrad_eq,
    inner_tangentSpace_prod,
    tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hG1
      (mdifferentiableAt_zeroSection ..) u]
  have hz : (leviCivitaConnection I₂ M₂) (fun _ ↦ 0) p.2 ((tangentSpaceProdEquiv p) u).2 = 0 := by
    change (leviCivitaConnection I₂ M₂) 0 p.2 _ = 0
    simp [(leviCivitaConnection I₂ M₂).isCovariantDerivativeOnUniv.zero]
  rw [hz]
  simp [I₁.hessian_eq_inner_leviCivitaConnection_mgradient]

/-- Hessian of `g ∘ Prod.snd` on a Riemannian product `M₁ × M₂`. -/
theorem hessian_comp_snd [IsManifold I₁ 2 M₁] [IsManifold I₂ 2 M₂]
    [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    {g : M₂ → ℝ} {p : M₁ × M₂} (hg : ContMDiffAt I₂ 𝓘(ℝ) 2 g p.2)
    (u v : TangentSpace (I₁.prod I₂) p) :
    hessian (I₁.prod I₂) (g ∘ Prod.snd) p u v =
      hessian I₂ g p.2 (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  let _ : IsManifold I₂ (1 + 1) M₂ := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I₂ 2 M₂)
  have hG2 : MDiffAt (T% (mgradient I₂ g)) p.2 :=
    (show ContMDiffAt I₂ I₂.tangent 1 (T% (mgradient I₂ g)) p.2 by
      simpa only [one_add_one_eq_two] using contMDiffAt_mgradient (I := I₂) (n := 1)
        (by simpa only [one_add_one_eq_two] using hg)).mdifferentiableAt one_ne_zero
  have hgrad_eq :
      mgradient (I₁.prod I₂) (g ∘ Prod.snd) = prodVectorField (fun _ ↦ 0) (mgradient I₂ g) :=
    funext fun q ↦ (tangentSpaceProdEquiv q).injective <| by
      rw [mgradient_comp_snd (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂),
        tangentSpaceProdEquiv_prodVectorField]
  rw [(I₁.prod I₂).hessian_eq_inner_leviCivitaConnection_mgradient, hgrad_eq,
    inner_tangentSpace_prod,
    tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      (mdifferentiableAt_zeroSection ..) hG2 u]
  have hz : (leviCivitaConnection I₁ M₁) (fun _ ↦ 0) p.1 ((tangentSpaceProdEquiv p) u).1 = 0 := by
    change (leviCivitaConnection I₁ M₁) 0 p.1 _ = 0
    simp [(leviCivitaConnection I₁ M₁).isCovariantDerivativeOnUniv.zero]
  rw [hz]
  simp [I₂.hessian_eq_inner_leviCivitaConnection_mgradient]

/-- Sectional curvature of `(u, 0), (v, 0)` on `M₁ × M₂` equals that of `(u, v)` on `M₁`. -/
theorem sectionalCurvature_prod_fst [T2Space M₁] [T2Space M₂]
    [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    (p : M₁ × M₂) (u v : TangentSpace I₁ p.1) :
    (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (I₁.prod I₂)) p
        ((tangentSpaceProdEquiv p).symm (u, 0)) ((tangentSpaceProdEquiv p).symm (v, 0)) =
      (leviCivitaConnection I₁ M₁).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I₁) p.1 u v := by
  rw [CovariantDerivative.sectionalCurvature_apply, CovariantDerivative.sectionalCurvature_apply,
    inner_tangentSpace_prod, tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
    Matrix.real_det_gram_fin_two, Matrix.real_det_gram_fin_two]
  simp only [ContinuousLinearEquiv.apply_symm_apply, inner_tangentSpace_prod, inner_zero_right,
    add_zero]

/-- On `M₁ × EuclideanSpace ℝ (Fin ℓ)`, the curvature pairing depends only on `M₁`. -/
theorem inner_curvatureTensor_prod_euclideanSpace [T2Space M₁] [IsManifold I₁ ∞ M₁]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    (ℓ : ℕ) (p : M₁ × EuclideanSpace ℝ (Fin ℓ))
    (u v w z : TangentSpace (I₁.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))) p) :
    inner ℝ ((leviCivitaConnection (I₁.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ)))
          (M₁ × EuclideanSpace ℝ (Fin ℓ))).curvatureTensor p u v w) z =
      inner ℝ ((leviCivitaConnection I₁ M₁).curvatureTensor p.1
          (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1
          (tangentSpaceProdEquiv p w).1)
        (tangentSpaceProdEquiv p z).1 := by
  rw [inner_tangentSpace_prod, tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
    curvatureTensor_leviCivitaConnection_model_space]; simp

/-- A 1-dimensional orthogonal complement `Kᗮ` is spanned by a unit vector `η ∈ Kᗮ` with
`w = ⟪η, w⟫ • η` for all `w ∈ Kᗮ`. -/
theorem exists_smul_eq_of_finrank_orthogonal_eq_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Submodule ℝ V} (hdim : Module.finrank ℝ Kᗮ = 1) :
    ∃ η : V, η ∈ Kᗮ ∧ ‖η‖ = 1 ∧ ∀ w ∈ Kᗮ, w = inner ℝ η w • η := by
  have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : Kᗮ)
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hv0 (Subtype.ext h)
  let η : V := ‖v‖⁻¹ • v
  have hη_mem : η ∈ Kᗮ := Kᗮ.smul_mem _ hv
  have hη_norm : ‖η‖ = 1 := by simp [η, norm_smul, inv_mul_cancel₀ hnv]
  have hη_ne : (⟨η, hη_mem⟩ : Kᗮ) ≠ 0 := fun h ↦ by
    have h0 : η = 0 := congrArg Subtype.val h; rw [h0, norm_zero] at hη_norm; norm_num at hη_norm
  refine ⟨η, hη_mem, hη_norm, fun w hw ↦ ?_⟩
  have htop : (ℝ ∙ (⟨η, hη_mem⟩ : Kᗮ)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hη_ne, hdim])
  obtain ⟨c, hc⟩ :=
    Submodule.mem_span_singleton.mp (show (⟨w, hw⟩ : Kᗮ) ∈ _ by rw [htop]; trivial)
  have hcw : c • η = w := congrArg Subtype.val hc
  rw [← hcw, inner_smul_right, real_inner_self_eq_norm_sq, hη_norm, one_pow, mul_one]

/-- **Codimension-one normal collinearity**: when `(dφ_x(T_x M₁))ᗮ` is 1-dimensional,
`II_φ(x)(u, v) = ⟪η, II_φ(x)(u, v)⟫ • η` for a unit normal `η`. -/
theorem inner_secondFundamentalForm_eq_of_codim_one
    [IsManifold I₁ ∞ M₁]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsManifold I₂ 2 M₂]
    [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    (φ : M₁ → M₂) (x : M₁)
    (hcodim : Module.finrank ℝ (LinearMap.range (mfderiv I₁ I₂ φ x).toLinearMap)ᗮ = 1) :
    ∃ η : TangentSpace I₂ (φ x),
      η ∈ (LinearMap.range (mfderiv I₁ I₂ φ x).toLinearMap)ᗮ ∧ ‖η‖ = 1 ∧
      (∀ u v : TangentSpace I₁ x,
        manifoldSecondFundamentalForm I₁ I₂ φ x u v =
          inner ℝ η (manifoldSecondFundamentalForm I₁ I₂ φ x u v) • η) ∧
      (∀ u v w z : TangentSpace I₁ x,
        inner ℝ (manifoldSecondFundamentalForm I₁ I₂ φ x u v)
            (manifoldSecondFundamentalForm I₁ I₂ φ x w z) =
          inner ℝ η (manifoldSecondFundamentalForm I₁ I₂ φ x u v) *
            inner ℝ η (manifoldSecondFundamentalForm I₁ I₂ φ x w z)) := by
  obtain ⟨η, hη_mem, hη_norm, hspan⟩ := exists_smul_eq_of_finrank_orthogonal_eq_one hcodim
  refine ⟨η, hη_mem, hη_norm,
    fun u v ↦ hspan _ (manifoldSecondFundamentalForm_mem_orthogonal φ x u v),
    fun u v w z ↦ ?_⟩
  conv_lhs =>
    rw [hspan _ (manifoldSecondFundamentalForm_mem_orthogonal φ x u v),
      hspan _ (manifoldSecondFundamentalForm_mem_orthogonal φ x w z)]
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hη_norm, one_pow,
    mul_one]

end ProductAndCodimOne

/-! ### 5. Flat and spherical `[Nontrivial]` concrete witnesses -/

section ConcreteWitnesses

/-- **Flat witness**: the Euclidean inclusion `ℝ¹ ↪ ℝ²` has zero second fundamental form. -/
theorem manifoldSecondFundamentalForm_euclideanSpaceIncl_eq_zero
    (x : EuclideanSpace ℝ (Fin 1)) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x) :
    manifoldSecondFundamentalForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (euclideanSpaceIncl 1 2) x u v = 0 := by
  set φ := PaperLib.Geometry.Riemannian.euclideanSpaceIncl 1 2
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := φ
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp [φ]
        map_smul' := fun (c : ℝ) a ↦ by ext i; fin_cases i <;> simp [φ] }
  have hφ : IsIsometricImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ φ :=
    (isIsometricEmbedding_euclideanSpaceIncl (by decide : 1 ≤ 2)).isIsometricImmersion
  let V : Π y : EuclideanSpace ℝ (Fin 1), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) y :=
    fun _ ↦ v
  have hV : MDiffAt (T% V) x := ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
    (V := V)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
  rw [show v = V x from rfl,
    manifoldSecondFundamentalForm_eq_of_section ((hφ.contMDiff.of_le (by simp)) x) hV u]
  let C : Π y : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y :=
    fun _ ↦ L (NormedSpace.fromTangentSpace x v)
  have hconst (y : EuclideanSpace ℝ (Fin 1)) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ y (V y) =
        C (φ y) := by
    rw [mfderiv_eq_fderiv, show φ = L from rfl, L.hasFDerivAt.fderiv]; rfl
  set γ := maximalGeodesic 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) x u
  have hcurve_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (φ ∘ γ) 0 :=
    (hφ.mdifferentiableAt (by simp) _).comp 0
      ((isGeodesicCurveOnFrom_maximalGeodesic (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) x u
        ).hasMFDerivAt_zero (isOpen_geodesicInterval.mem_nhds
          zero_mem_geodesicInterval)).mdifferentiableAt
  have hsec_md : MDiffAt (T% C) ((φ ∘ γ) 0) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω)) (V := C)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero
  have hamb : ambientCovDerivAlong 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ V x u = 0 := by
    rw [ambientCovDerivAlong_def]
    have hfun : (fun t ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ (γ t) (V (γ t))) = fun t ↦ C ((φ ∘ γ) t) :=
      funext fun _ ↦ hconst _
    have h0 : alongCurve (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _)
        (φ ∘ γ) (fun t ↦ C ((φ ∘ γ) t)) 0 = 0 := by
      rw [alongCurve_pullback (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _)
        (φ ∘ γ) C (hasMFDerivAt_curveVelocity hcurve_md) hsec_md,
        leviCivitaConnection_const_model_space, zero_apply]
    change alongCurve (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _) (φ ∘ γ) _ 0 = 0
    rw [hfun]; exact h0
  rw [hamb, map_zero]

/-- **Spherical curved witness**: for `S² ↪ ℝ³`, the diagonal second fundamental form has
norm `‖II_p(u, u)‖ = ‖u‖ ^ 2`. -/
theorem norm_manifoldSecondFundamentalForm_sphere_two
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (u : TangentSpace (𝓡 2) p) :
    ‖manifoldSecondFundamentalForm (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        p u u‖ = ‖u‖ ^ 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := Subtype.val
  have hι : IsIsometricImmersion (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ω ι :=
    (isIsometricEmbedding_coe_sphere_euclideanSpace 2).isIsometricImmersion
  set r : ℝ := ‖u‖
  let b : EuclideanSpace ℝ (Fin 3) := mvfderiv (𝓡 2) ι p u
  let V : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TangentSpace (𝓡 2) y :=
    fun y ↦ mgradient (𝓡 2) (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      inner ℝ b (z : EuclideanSpace ℝ (Fin 3))) y
  have hheight : ContMDiff (𝓡 2) 𝓘(ℝ) ω
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        inner ℝ b (z : EuclideanSpace ℝ (Fin 3))) :=
    (innerSL ℝ b).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hV_md : MDifferentiableAt (𝓡 2) (𝓡 2).tangent (T% V) p :=
    (contMDiff_mgradient (I := 𝓡 2) (n := ∞) (hheight.of_le le_top) p).mdifferentiableAt (by simp)
  have hVp : V p = u := by
    apply hι.mfderiv_injective p
    change (NormedSpace.fromTangentSpace (ι p)).symm (mvfderiv (𝓡 2) ι p (V p)) =
      (NormedSpace.fromTangentSpace (ι p)).symm (mvfderiv (𝓡 2) ι p u)
    congr 1
    rw [TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere, real_inner_comm,
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, zero_smul, sub_zero]
  have hV_amb : (fun y ↦ mvfderiv (𝓡 2) ι y (V y)) =
      fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        b - inner ℝ b (y : EuclideanSpace ℝ (Fin 3)) • (y : EuclideanSpace ℝ (Fin 3)) :=
    funext fun y ↦ TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere b y
  have hD : mvfderiv (𝓡 2) (fun y ↦ mvfderiv (𝓡 2) ι y (V y)) p u =
      -(r ^ 2) • (p : EuclideanSpace ℝ (Fin 3)) := by
    have hιd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p :=
      (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
    have hhd : MDifferentiableAt (𝓡 2) 𝓘(ℝ)
        (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          inner ℝ b (z : EuclideanSpace ℝ (Fin 3))) p :=
      (hheight p).mdifferentiableAt (by simp)
    rw [hV_amb, mvfderiv_fun_sub mdifferentiableAt_const (hhd.fun_smul hιd), mvfderiv_const,
      mvfderiv_fun_smul hhd hιd]
    simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      TauCeti.mvfderiv_inner_coe_sphere]
    have hbp : inner ℝ b (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [real_inner_comm]
      exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (n := 2) p u
    have hbb : inner ℝ b (mvfderiv (𝓡 2) Subtype.val p u) = r ^ 2 := by
      change inner ℝ b b = r ^ 2
      rw [real_inner_self_eq_norm_sq, show ‖b‖ = r by
        rw [show b = mvfderiv (𝓡 2) ι p u from rfl, ← norm_tangentSpace_sphere]]
    rw [hbp, zero_smul, zero_add, hbb, ← neg_smul]
  let a : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (ι p) :=
    (NormedSpace.fromTangentSpace (ι p)).symm (-(r ^ 2) • (p : EuclideanSpace ℝ (Fin 3)))
  have hamb : ambientCovDerivAlong (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι V p u = a := by
    have hc := continuousLinearMapAt_ambientCovDerivAlong ((hι.contMDiff.of_le (by simp)) p) hV_md u
    have hmem : ι p ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (ι p)).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt _ _ _
    apply ((trivializationAt (EuclideanSpace ℝ (Fin 3))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (ι p)).continuousLinearEquivAt ℝ (ι p) hmem
      ).injective
    rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem, hc,
      christoffelMap_leviCivita_model_space, zero_apply, zero_apply, add_zero]
    exact hD.trans (by simp [a]; rfl)
  have hp_orth : a ∈ (LinearMap.range
      (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
    change inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p v) a = 0
    rw [inner_tangentSpace_vectorSpace, show NormedSpace.fromTangentSpace (ι p) a =
        -(r ^ 2) • (p : EuclideanSpace ℝ (Fin 3)) from rfl, real_inner_smul_right, real_inner_comm]
    change -(r ^ 2) * inner ℝ (p : EuclideanSpace ℝ (Fin 3)) (mvfderiv (𝓡 2) ι p v) = 0
    rw [TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (n := 2) p v, mul_zero]
  rw [show manifoldSecondFundamentalForm (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p u u =
        manifoldSecondFundamentalForm (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p u (V p) by rw [hVp],
    manifoldSecondFundamentalForm_eq_of_section ((hι.contMDiff.of_le (by simp)) p) hV_md u,
    hamb, Submodule.starProjection_eq_self_iff.mpr hp_orth,
    show ‖a‖ = ‖-(r ^ 2) • (p : EuclideanSpace ℝ (Fin 3))‖ by
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_tangentSpace_vectorSpace]; rfl,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg r),
    mem_sphere_zero_iff_norm.mp p.property, mul_one]

/-- On the round unit `2`-sphere `S²`, every tangent `2`-plane has sectional curvature `1`. -/
theorem sectionalCurvature_sphere_two_eq_one
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {u v : TangentSpace (𝓡 2) p} (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 2)) p u v = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ((TauCeti.hasConstantSectionalCurvature_sphere (E := EuclideanSpace ℝ (Fin 3))
    (n := 2)).hasSectionalCurvatureAt p).sectionalCurvature_eq u v huv

end ConcreteWitnesses

end TauCeti.Manifold

end
