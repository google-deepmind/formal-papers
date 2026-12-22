/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.LatticeFlatTorus.Metric

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Lattice Flat Tori: Lifting Differential Operators and Scaling Laws

This module lifts under standard Lean axioms the Riemannian gradient, Levi-Civita connection,
divergence, Hessian, and Laplace–Beltrami operator on the lattice flat torus
`UnitAddTorus.LatticeFlatTorus hB` along both the lattice covering projection
`latticeCoveringMapLift hB` and the standard unit covering map `ofEuclidean d`, and establishes
their scaling laws under lattice dilations `B ↦ c • B`.

## Main declarations

* `UnitAddTorus.contMDiff_iff_contDiff_comp_latticeCoveringMapLift`: `C^k` regularity lifting
  along `latticeCoveringMapLift hB`.
* `UnitAddTorus.mgradient_latticeCoveringMapLift`,
  `UnitAddTorus.mgradient_latticeTorus_ofEuclidean`,
  `UnitAddTorus.norm_mgradient_latticeCoveringMapLift`,
  `UnitAddTorus.norm_mgradient_latticeTorus_ofEuclidean`: Riemannian gradient lifting formulas
  `grad_{g_B} u = B⁻¹ B⁻ᵀ ∇(u ∘ π)` and Euclidean norm formulas.
* `UnitAddTorus.leviCivitaConnection_latticeCoveringMapLift`,
  `UnitAddTorus.leviCivitaConnection_latticeTorus_ofEuclidean`: lifting of the Levi-Civita
  covariant derivative.
* `UnitAddTorus.divergence_latticeCoveringMapLift`,
  `UnitAddTorus.divergence_latticeTorus_ofEuclidean`: lifting of the Riemannian divergence.
* `UnitAddTorus.hessian_latticeCoveringMapLift`,
  `UnitAddTorus.hessian_latticeTorus_ofEuclidean`: lifting of the Riemannian Hessian.
* `UnitAddTorus.laplaceBeltrami_latticeCoveringMapLift`,
  `UnitAddTorus.laplaceBeltrami_latticeTorus_eq_sum`: lifting of the Laplace–Beltrami operator
  `Δ_{g_B} u = ∑ i j, (B⁻¹ B⁻ᵀ)_{ij} ∂_i ∂_j (u ∘ π)`.
* `UnitAddTorus.mgradient_latticeTorus_smul`,
  `UnitAddTorus.leviCivitaConnection_latticeTorus_smul`,
  `UnitAddTorus.divergence_latticeTorus_smul`,
  `UnitAddTorus.hessian_latticeTorus_smul`,
  `UnitAddTorus.laplaceBeltrami_latticeTorus_smul`: scaling of Riemannian operators under
  `B ↦ c • B`.

## References

* Chiu-Yen Kao, Braxton Osting, Jackson C. Turner, *Flat tori with large Laplacian eigenvalues
  in dimensions up to eight*, arXiv:2202.08351 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Matrix TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Gradient InnerProductSpace Laplacian Manifold Real Topology

namespace UnitAddTorus

section Operators

variable {d : ℕ}

private lemma mulVec_inv_mulVec {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (v : Fin d → ℝ) :
    B⁻¹ *ᵥ (B *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), one_mulVec]

private lemma contMDiff_toWithMetric_comp_ofEuclidean {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) k
      (WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d) :=
  WithMetric.contMDiff_toWithMetric.comp (contMDiff_ofEuclidean k)

private lemma mpullback_latticeCoveringMapLift_apply {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0)
    (X : (z : LatticeFlatTorus hB) → TangentSpace (TorusModel d) z)
    (y : EuclideanSpace ℝ (Fin d)) :
    mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) (latticeCoveringMapLift hB) X y =
      (EuclideanSpace.equiv (Fin d) ℝ).symm
        (B *ᵥ (X (latticeCoveringMapLift hB y) : Fin d → ℝ)) := by
  refine ((isLocalRiemannianIsometry_latticeCoveringMapLift hB).mpullback_apply_eq_iff X _).2 ?_
  rw [mfderiv_latticeCoveringMapLift_apply]
  exact (mulVec_inv_mulVec hB _).symm

private lemma contDiffAt_comp_latticeCoveringMapLift {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) {u : LatticeFlatTorus hB → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContMDiffAt (TorusModel d) 𝓘(ℝ) 2 u (latticeCoveringMapLift hB x)) :
    ContDiffAt ℝ 2 (u ∘ latticeCoveringMapLift hB) x :=
  contMDiffAt_iff_contDiffAt.1
    (hu.comp x (contMDiff_latticeCoveringMapLift hB 2).contMDiffAt)

private lemma fderiv_comp_mulVecInv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {g : EuclideanSpace ℝ (Fin d) → F} {y : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g y) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (g ∘ mulVecEuclideanCLM B⁻¹) (mulVecEuclideanCLM B y) v =
      fderiv ℝ g y (mulVecEuclideanCLM B⁻¹ v) := by
  have hxy : mulVecEuclideanCLM B⁻¹ (mulVecEuclideanCLM B y) = y := by
    rw [← coe_mulVecEuclideanCLE hB, ← coe_symm_mulVecEuclideanCLE hB]
    exact (mulVecEuclideanCLE hB).symm_apply_apply y
  have hg' : DifferentiableAt ℝ g (mulVecEuclideanCLM B⁻¹ (mulVecEuclideanCLM B y)) := by
    rwa [hxy]
  rw [(hg'.hasFDerivAt.comp (mulVecEuclideanCLM B y)
    (mulVecEuclideanCLM B⁻¹).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hxy]

/-- Smoothness equivalence for scalar or vector-valued functions on `LatticeFlatTorus hB`. -/
theorem contMDiff_iff_contDiff_comp_latticeCoveringMapLift {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ∞ω} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {u : LatticeFlatTorus hB → F} :
    ContMDiff (TorusModel d) 𝓘(ℝ, F) k u ↔ ContDiff ℝ k (u ∘ latticeCoveringMapLift hB) := by
  rw [← contMDiff_iff_contDiff,
    (isLocalDiffeomorph_latticeCoveringMapLift hB k).contMDiff_comp_iff
      (surjective_latticeCoveringMapLift hB) le_rfl]

/-- Lifting the Riemannian gradient along `latticeCoveringMapLift hB`:
`grad_{g_B} u(π_B(x)) = B⁻¹ ∇(u ∘ π_B)(x)`. -/
theorem mgradient_latticeCoveringMapLift {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {u : LatticeFlatTorus hB → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : MDifferentiableAt (TorusModel d) 𝓘(ℝ) u (latticeCoveringMapLift hB x)) :
    mgradient (TorusModel d) u (latticeCoveringMapLift hB x) =
      B⁻¹ *ᵥ (∇ (u ∘ latticeCoveringMapLift hB) x).ofLp := by
  rw [← (isLocalRiemannianIsometry_latticeCoveringMapLift hB).mfderiv_mgradient_comp hu,
    mgradient_eq_gradient, mfderiv_latticeCoveringMapLift_apply]

private lemma inner_gradient_left' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x v : E) :
    ⟪∇ f x, v⟫_ℝ = fderiv ℝ f x v := by
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]

private lemma gradient_comp_continuousLinearMap {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : F → ℝ} {L : E →L[ℝ] F} {x : E} (hf : DifferentiableAt ℝ f (L x)) :
    ∇ (f ∘ L) x = ContinuousLinearMap.adjoint L (∇ f (L x)) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_gradient_left', inner_gradient_left',
    (hf.hasFDerivAt.comp x L.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

private lemma gradient_latticeCoveringMapLift_eq_ofEuclidean {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) {u : LatticeFlatTorus hB → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hu : MDifferentiableAt (TorusModel d) 𝓘(ℝ) u
      (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y))) :
    ∇ (u ∘ latticeCoveringMapLift hB) (mulVecEuclideanCLM B y) =
      mulVecEuclideanCLM B⁻¹ᵀ
        (∇ (u ∘ WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d) y) := by
  let x : EuclideanSpace ℝ (Fin d) := mulVecEuclideanCLM B y
  have hfun : u ∘ latticeCoveringMapLift hB =
      (u ∘ WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d) ∘
        mulVecEuclideanCLM B⁻¹ := by
    rw [latticeCoveringMapLift_eq_ofEuclidean_comp hB]; rfl
  have hxy : mulVecEuclideanCLM B⁻¹ x = y := by
    dsimp only [x]
    rw [← coe_mulVecEuclideanCLE hB, ← coe_symm_mulVecEuclideanCLE hB]
    exact (mulVecEuclideanCLE hB).symm_apply_apply y
  have hgdiff : DifferentiableAt ℝ (u ∘ WithMetric.toWithMetric (latticeFlatMetric hB) ∘
      ofEuclidean d) (mulVecEuclideanCLM B⁻¹ x) := by
    rw [hxy]
    exact mdifferentiableAt_iff_differentiableAt.1
      (hu.comp y ((contMDiff_toWithMetric_comp_ofEuclidean hB 1).mdifferentiable
        one_ne_zero y))
  have hgrad := gradient_comp_continuousLinearMap (L := mulVecEuclideanCLM B⁻¹) hgdiff
  rw [hfun, ← adjoint_mulVecEuclideanCLM]
  simpa only [x, hxy] using hgrad

/-- Lifting the gradient along `ofEuclidean d`:
`grad_{g_B} u(toWithMetric(ofEuclidean y)) = B⁻¹ B⁻ᵀ ∇(u ∘ toWithMetric ∘ ofEuclidean)(y)`. -/
theorem mgradient_latticeTorus_ofEuclidean {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {u : LatticeFlatTorus hB → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hu : MDifferentiableAt (TorusModel d) 𝓘(ℝ) u
      (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y))) :
    mgradient (TorusModel d) u
        (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y)) =
      (B⁻¹ * B⁻¹ᵀ) *ᵥ
        (∇ (u ∘ WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d) y).ofLp := by
  have hx := latticeCoveringMapLift_mulVec hB y
  rw [← hx, mgradient_latticeCoveringMapLift hB (hx ▸ hu),
    gradient_latticeCoveringMapLift_eq_ofEuclidean hB hu, mulVecEuclideanCLM_ofLp,
    Matrix.mulVec_mulVec]

/-- Lifting the Riemannian gradient norm along `latticeCoveringMapLift hB`. -/
theorem norm_mgradient_latticeCoveringMapLift {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {u : LatticeFlatTorus hB → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : MDifferentiableAt (TorusModel d) 𝓘(ℝ) u (latticeCoveringMapLift hB x)) :
    ‖mgradient (TorusModel d) u (latticeCoveringMapLift hB x)‖ =
      ‖∇ (u ∘ latticeCoveringMapLift hB) x‖ := by
  have hiso := isLocalRiemannianIsometry_latticeCoveringMapLift hB
  have hsq : ‖mgradient (TorusModel d) u (latticeCoveringMapLift hB x)‖ ^ 2 =
      ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (u ∘ latticeCoveringMapLift hB) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← hiso.mfderiv_mgradient_comp hu, hiso.inner_mfderiv]
  have hnorm : ‖mgradient (TorusModel d) u (latticeCoveringMapLift hB x)‖ =
      ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (u ∘ latticeCoveringMapLift hB) x‖ := by
    nlinarith [norm_nonneg (mgradient (TorusModel d) u (latticeCoveringMapLift hB x)),
      norm_nonneg (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (u ∘ latticeCoveringMapLift hB) x)]
  rw [hnorm, norm_mgradient_eq_norm_gradient_of_eq rfl]

/-- Lifting the gradient norm via `ofEuclidean d`:
`‖∇_{g_B} u(toWithMetric(ofEuclidean y))‖ = ‖B⁻ᵀ (∇(u ∘ toWithMetric ∘ ofEuclidean) y)‖`. -/
theorem norm_mgradient_latticeTorus_ofEuclidean {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {u : LatticeFlatTorus hB → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hu : MDifferentiableAt (TorusModel d) 𝓘(ℝ) u
      (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y))) :
    ‖mgradient (TorusModel d) u
        (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y))‖ =
      ‖mulVecEuclideanCLM B⁻¹ᵀ
        (∇ (u ∘ WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d) y)‖ := by
  have hx := latticeCoveringMapLift_mulVec hB y
  rw [← hx, norm_mgradient_latticeCoveringMapLift hB (hx ▸ hu),
    gradient_latticeCoveringMapLift_eq_ofEuclidean hB hu]

private lemma differentiableAt_comp_ofEuclidean_of_section {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) {X : (z : LatticeFlatTorus hB) → TangentSpace (TorusModel d) z}
    {y : EuclideanSpace ℝ (Fin d)}
    (hX : MDifferentiableAt (TorusModel d) (TorusModel d).tangent
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (TorusModel d) (LatticeFlatTorus hB)))
      (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y))) :
    DifferentiableAt ℝ
      (fun z ↦ (X (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d z)) : Fin d → ℝ))
      y := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hx := latticeCoveringMapLift_mulVec hB y
  have hpull_diff : DifferentiableAt ℝ
      (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) (latticeCoveringMapLift hB) X)
      (mulVecEuclideanCLM B y) :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.1
      ((isLocalRiemannianIsometry_latticeCoveringMapLift hB).mdifferentiableAt_mpullback (hx ▸ hX))
  have hfun : (fun z ↦ (X (WithMetric.toWithMetric (latticeFlatMetric hB)
        (ofEuclidean d z)) : Fin d → ℝ)) =
      ((Matrix.toLin' B⁻¹).toContinuousLinearMap.comp e.toContinuousLinearMap) ∘
        (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
          (latticeCoveringMapLift hB) X) ∘
        mulVecEuclideanCLM B := funext fun z ↦ by
    let v : Fin d → ℝ := X (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d z))
    change v = B⁻¹ *ᵥ e (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
      (latticeCoveringMapLift hB) X (mulVecEuclideanCLM B z))
    rw [mpullback_latticeCoveringMapLift_apply hB X (mulVecEuclideanCLM B z),
      latticeCoveringMapLift_mulVec, e.apply_symm_apply]
    exact (mulVec_inv_mulVec hB v).symm
  rw [hfun]
  exact (((Matrix.toLin' B⁻¹).toContinuousLinearMap.comp
    e.toContinuousLinearMap).differentiableAt.comp
    _ (hpull_diff.comp y (mulVecEuclideanCLM B).differentiableAt))

/-- Lifting the Levi-Civita covariant derivative along `latticeCoveringMapLift hB`. -/
theorem leviCivitaConnection_latticeCoveringMapLift {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {X : (z : LatticeFlatTorus hB) → TangentSpace (TorusModel d) z}
    {x : EuclideanSpace ℝ (Fin d)}
    (hX : MDifferentiableAt (TorusModel d) (TorusModel d).tangent
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (TorusModel d) (LatticeFlatTorus hB)))
      (latticeCoveringMapLift hB x))
    (v : Fin d → ℝ) :
    CovariantDerivative.leviCivitaConnection (TorusModel d) (LatticeFlatTorus hB) X
        (latticeCoveringMapLift hB x) v =
      fderiv ℝ (fun y ↦ (X (latticeCoveringMapLift hB y) : Fin d → ℝ)) x
        ((EuclideanSpace.equiv (Fin d) ℝ).symm (B *ᵥ v)) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
    (Matrix.toLin' B⁻¹).toContinuousLinearMap.comp e.toContinuousLinearMap
  let vE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x := e.symm (B *ᵥ v)
  have hv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
      (latticeCoveringMapLift hB) x vE = v := by
    rw [mfderiv_latticeCoveringMapLift_apply]
    exact mulVec_inv_mulVec hB v
  have hiso := isLocalRiemannianIsometry_latticeCoveringMapLift hB
  have hnat := hiso.mfderiv_leviCivitaConnection_mpullback hX vE
  rw [hv] at hnat
  have hpull_diff : DifferentiableAt ℝ
      (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) (latticeCoveringMapLift hB) X) x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.1 (hiso.mdifferentiableAt_mpullback hX)
  have hconn := leviCivitaConnection_eq_fderiv_model_space hpull_diff vE
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (X (latticeCoveringMapLift hB y) : Fin d → ℝ)) =
      L ∘ mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) (latticeCoveringMapLift hB) X :=
    funext fun y ↦ by
      let u : Fin d → ℝ := X (latticeCoveringMapLift hB y)
      change u = B⁻¹ *ᵥ e (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
        (latticeCoveringMapLift hB) X y)
      rw [mpullback_latticeCoveringMapLift_apply, e.apply_symm_apply]
      exact (mulVec_inv_mulVec hB u).symm
  have hcomp := L.hasFDerivAt.comp x hpull_diff.hasFDerivAt
  rw [← hnat]
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) (latticeCoveringMapLift hB) x
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
        (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
          (latticeCoveringMapLift hB) X) x vE) =
      B⁻¹ *ᵥ e (tangentSpaceCastModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) x
        (leviCivitaConnection (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
          (EuclideanSpace ℝ (Fin d))
          (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
            (latticeCoveringMapLift hB) X) x
          ((tangentSpaceCastModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) x).symm
            vE))) := mfderiv_latticeCoveringMapLift_apply hB x _
  rw [hmf, hconn, hfun, hcomp.fderiv]; rfl

/-- Lifting the Levi-Civita covariant derivative via `ofEuclidean d` (independent of `B`). -/
theorem leviCivitaConnection_latticeTorus_ofEuclidean {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) {X : (z : LatticeFlatTorus hB) → TangentSpace (TorusModel d) z}
    {y : EuclideanSpace ℝ (Fin d)}
    (hX : MDifferentiableAt (TorusModel d) (TorusModel d).tangent
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (TorusModel d) (LatticeFlatTorus hB)))
      (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y)))
    (v : Fin d → ℝ) :
    CovariantDerivative.leviCivitaConnection (TorusModel d) (LatticeFlatTorus hB) X
        (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y)) v =
      fderiv ℝ (fun z ↦ (X (WithMetric.toWithMetric (latticeFlatMetric hB)
        (ofEuclidean d z)) : Fin d → ℝ)) y ((EuclideanSpace.equiv (Fin d) ℝ).symm v) := by
  have hx := latticeCoveringMapLift_mulVec hB y
  rw [← hx, leviCivitaConnection_latticeCoveringMapLift hB (hx ▸ hX) v]
  let g : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) :=
    fun z ↦ (X (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d z)) : Fin d → ℝ)
  have hg : DifferentiableAt ℝ g y := differentiableAt_comp_ofEuclidean_of_section hB hX
  have hfun : (fun z ↦ (X (latticeCoveringMapLift hB z) : Fin d → ℝ)) =
      g ∘ mulVecEuclideanCLM B⁻¹ := by
    funext z
    change (X (latticeCoveringMapLift hB z) : Fin d → ℝ) = g (mulVecEuclideanCLM B⁻¹ z)
    rw [congrFun (latticeCoveringMapLift_eq_ofEuclidean_comp hB) z]
    rfl
  rw [hfun, fderiv_comp_mulVecInv_apply hB hg]
  congr 1
  ext i
  simp [mulVec_inv_mulVec hB]

/-- Lifting the Riemannian divergence along `latticeCoveringMapLift hB`. -/
theorem divergence_latticeCoveringMapLift {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {X : (z : LatticeFlatTorus hB) → TangentSpace (TorusModel d) z}
    {x : EuclideanSpace ℝ (Fin d)}
    (hX : MDifferentiableAt (TorusModel d) (TorusModel d).tangent
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (TorusModel d) (LatticeFlatTorus hB)))
      (latticeCoveringMapLift hB x)) :
    divergence (TorusModel d) X (latticeCoveringMapLift hB x) =
      ∑ i, (B *ᵥ (fderiv ℝ (fun y ↦ (X (latticeCoveringMapLift hB y) : Fin d → ℝ)) x
        (EuclideanSpace.single i 1))) i := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hiso := isLocalRiemannianIsometry_latticeCoveringMapLift hB
  let P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) (latticeCoveringMapLift hB) X
  have hpull_diff : DifferentiableAt ℝ P x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.1 (hiso.mdifferentiableAt_mpullback hX)
  rw [← hiso.divergence_mpullback hX, divergence_eq_trace_fderiv_model_space hpull_diff]
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let L₁ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := (Matrix.toLin' B).toContinuousLinearMap
  let L₂ : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hproj : (fun y ↦ (P y).ofLp i) =
      (L₂.comp L₁) ∘ fun y ↦ (X (latticeCoveringMapLift hB y) : Fin d → ℝ) := funext fun y ↦ by
    dsimp only [P]
    rw [mpullback_latticeCoveringMapLift_apply]; rfl
  have hf_diff : DifferentiableAt ℝ (fun y ↦ (X (latticeCoveringMapLift hB y) : Fin d → ℝ)) x := by
    let M : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
      (Matrix.toLin' B⁻¹).toContinuousLinearMap.comp e.toContinuousLinearMap
    have hfun : (fun y ↦ (X (latticeCoveringMapLift hB y) : Fin d → ℝ)) = M ∘ P :=
      funext fun y ↦ by
        let u : Fin d → ℝ := X (latticeCoveringMapLift hB y)
        change u = B⁻¹ *ᵥ e (P y)
        dsimp only [P]
        rw [mpullback_latticeCoveringMapLift_apply, e.apply_symm_apply]
        exact (mulVec_inv_mulVec hB u).symm
    rw [hfun]
    exact M.differentiableAt.comp x hpull_diff
  have hcomp := (L₂.comp L₁).hasFDerivAt.comp x hf_diff.hasFDerivAt
  have hbi : b i = EuclideanSpace.single i 1 := by
    ext j; simp [b, EuclideanSpace.basisFun_apply]
  have hproj' : (L₂.comp L₁) ∘ (fun y ↦ (X (latticeCoveringMapLift hB y) : Fin d → ℝ)) =
      (L₂.comp e.toContinuousLinearMap) ∘ P := by
    rw [← hproj]; rfl
  have hcomp2 := (L₂.comp e.toContinuousLinearMap).hasFDerivAt.comp x hpull_diff.hasFDerivAt
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, hbi]
  have hdot : (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
      star (fderiv ℝ P x (EuclideanSpace.single i 1)).ofLp =
      (fderiv ℝ P x (EuclideanSpace.single i 1)).ofLp i := by
    simp [dotProduct]
  change (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
      star (fderiv ℝ P x (EuclideanSpace.single i 1)).ofLp = _
  rw [hdot, show (fderiv ℝ P x (EuclideanSpace.single i 1)).ofLp i =
      fderiv ℝ ((L₂.comp e.toContinuousLinearMap) ∘ P) x (EuclideanSpace.single i 1) by
      rw [hcomp2.fderiv]; rfl,
    ← hproj', hcomp.fderiv]
  rfl

/-- Lifting the divergence via `ofEuclidean d` (independent of `B`). -/
theorem divergence_latticeTorus_ofEuclidean {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {X : (z : LatticeFlatTorus hB) → TangentSpace (TorusModel d) z}
    {y : EuclideanSpace ℝ (Fin d)}
    (hX : MDifferentiableAt (TorusModel d) (TorusModel d).tangent
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (TorusModel d) (LatticeFlatTorus hB)))
      (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y))) :
    divergence (TorusModel d) X
        (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y)) =
      ∑ i, (fderiv ℝ (fun z ↦ (X (WithMetric.toWithMetric (latticeFlatMetric hB)
        (ofEuclidean d z)) : Fin d → ℝ)) y (EuclideanSpace.single i 1)) i := by
  have hx := latticeCoveringMapLift_mulVec hB y
  rw [← hx, divergence_latticeCoveringMapLift hB (hx ▸ hX)]
  let g : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) :=
    fun z ↦ (X (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d z)) : Fin d → ℝ)
  have hg : DifferentiableAt ℝ g y := differentiableAt_comp_ofEuclidean_of_section hB hX
  have hfun : (fun z ↦ (X (latticeCoveringMapLift hB z) : Fin d → ℝ)) =
      g ∘ mulVecEuclideanCLM B⁻¹ := by
    funext z
    change (X (latticeCoveringMapLift hB z) : Fin d → ℝ) = g (mulVecEuclideanCLM B⁻¹ z)
    rw [congrFun (latticeCoveringMapLift_eq_ofEuclidean_comp hB) z]
    rfl
  let D := fderiv ℝ g y
  have hsingle (k : Fin d) :
      mulVecEuclideanCLM B⁻¹ (EuclideanSpace.single k 1) =
        ∑ j, B⁻¹ j k • EuclideanSpace.single j 1 := by
    ext j
    rw [mulVecEuclideanCLM_ofLp, Matrix.mulVec, dotProduct, WithLp.ofLp_sum]
    simp [WithLp.ofLp_smul, PiLp.ofLp_single, Pi.single_apply]
  have hterm (i : Fin d) :
      (B *ᵥ (fderiv ℝ (g ∘ mulVecEuclideanCLM B⁻¹) (mulVecEuclideanCLM B y)
        (EuclideanSpace.single i 1))) i =
        ∑ j, ∑ k, B i k * B⁻¹ j i * (D (EuclideanSpace.single j 1)) k := by
    rw [fderiv_comp_mulVecInv_apply hB hg, hsingle i, map_sum]
    simp_rw [map_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hkronecker (k : Fin d) : (∑ i, B i k * B⁻¹ j i) = if j = k then 1 else 0 := by
    have hmul : (B⁻¹ * B) j k = (1 : Matrix (Fin d) (Fin d) ℝ) j k := by
      rw [Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)]
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    simpa [mul_comm] using hmul
  calc ∑ k, ∑ i, B i k * B⁻¹ j i * (D (EuclideanSpace.single j 1)) k
      = ∑ k, (∑ i, B i k * B⁻¹ j i) * (D (EuclideanSpace.single j 1)) k :=
          Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ k, (if j = k then (1 : ℝ) else 0) * (D (EuclideanSpace.single j 1)) k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hkronecker k]
    _ = (D (EuclideanSpace.single j 1)) j := by simp

/-- Lifting the Riemannian Hessian along `latticeCoveringMapLift hB`. -/
theorem hessian_latticeCoveringMapLift {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {u : LatticeFlatTorus hB → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContMDiffAt (TorusModel d) 𝓘(ℝ) 2 u (latticeCoveringMapLift hB x))
    (v w : Fin d → ℝ) :
    hessian (TorusModel d) u (latticeCoveringMapLift hB x) v w =
      fderiv ℝ (fderiv ℝ (u ∘ latticeCoveringMapLift hB)) x
        ((EuclideanSpace.equiv (Fin d) ℝ).symm (B *ᵥ v))
        ((EuclideanSpace.equiv (Fin d) ℝ).symm (B *ᵥ w)) := by
  let vE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm (B *ᵥ v)
  let wE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm (B *ᵥ w)
  have hv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
      (latticeCoveringMapLift hB) x vE = v := by
    rw [mfderiv_latticeCoveringMapLift_apply]; exact mulVec_inv_mulVec hB v
  have hw : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
      (latticeCoveringMapLift hB) x wE = w := by
    rw [mfderiv_latticeCoveringMapLift_apply]; exact mulVec_inv_mulVec hB w
  have hcomp := contDiffAt_comp_latticeCoveringMapLift hB hu
  have hgrad : DifferentiableAt ℝ (∇ (u ∘ latticeCoveringMapLift hB)) x :=
    (hcomp.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hhess := (isLocalRiemannianIsometry_latticeCoveringMapLift hB).hessian_comp hu vE wE
  rw [hv, hw] at hhess
  rw [← hhess, hessian_eq_iteratedFDeriv_model_space hgrad vE wE, iteratedFDeriv_two_apply]
  rfl

private lemma fderiv_fderiv_comp_mulVecInv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f y) (a b : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (f ∘ mulVecEuclideanCLM B⁻¹)) (mulVecEuclideanCLM B y) a b =
      fderiv ℝ (fderiv ℝ f) y (mulVecEuclideanCLM B⁻¹ a) (mulVecEuclideanCLM B⁻¹ b) := by
  let L := mulVecEuclideanCLM B⁻¹
  let x := mulVecEuclideanCLM B y
  have hLx : L x = y := by
    dsimp only [L, x]
    rw [← coe_mulVecEuclideanCLE hB, ← coe_symm_mulVecEuclideanCLE hB]
    exact (mulVecEuclideanCLE hB).symm_apply_apply y
  have hf_nhds : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 f z := hf.eventually (by simp)
  have hf_diff_x : ∀ᶠ w in 𝓝 x, DifferentiableAt ℝ f (L w) := by
    have hcont : ContinuousAt L x := L.continuous.continuousAt
    rw [← hLx] at hf_nhds
    exact (hcont.tendsto.eventually hf_nhds).mono fun w hw ↦
      (hw.of_le (by norm_num)).differentiableAt_one
  let C : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) ℝ).flip L
  have hfev : fderiv ℝ (f ∘ L) =ᶠ[𝓝 x] C ∘ fderiv ℝ f ∘ L := by
    filter_upwards [hf_diff_x] with w hw
    exact ((hw.hasFDerivAt.comp w L.hasFDerivAt).fderiv)
  have hfd_f : DifferentiableAt ℝ (fderiv ℝ f) (L x) :=
    hLx ▸ (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hchain :
      HasFDerivAt (C ∘ fderiv ℝ f ∘ L) ((C.comp (fderiv ℝ (fderiv ℝ f) (L x))).comp L) x :=
    C.hasFDerivAt.comp x (hfd_f.hasFDerivAt.comp x L.hasFDerivAt)
  rw [hfev.fderiv_eq, hchain.fderiv]
  simp only [ContinuousLinearMap.comp_apply, C, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, hLx]
  rfl

/-- Lifting the Hessian via `ofEuclidean d` (independent of `B`). -/
theorem hessian_latticeTorus_ofEuclidean {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {u : LatticeFlatTorus hB → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hu : ContMDiffAt (TorusModel d) 𝓘(ℝ) 2 u
      (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y)))
    (v w : Fin d → ℝ) :
    hessian (TorusModel d) u
        (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y)) v w =
      fderiv ℝ (fderiv ℝ (u ∘ WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d)) y
        ((EuclideanSpace.equiv (Fin d) ℝ).symm v) ((EuclideanSpace.equiv (Fin d) ℝ).symm w) := by
  have hx := latticeCoveringMapLift_mulVec hB y
  rw [← hx, hessian_latticeCoveringMapLift hB (hx ▸ hu) v w]
  let g := u ∘ WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d
  have hg : ContDiffAt ℝ 2 g y := contMDiffAt_iff_contDiffAt.1
    (hu.comp y ((contMDiff_toWithMetric_comp_ofEuclidean hB 2).contMDiffAt))
  have hfun : u ∘ latticeCoveringMapLift hB = g ∘ mulVecEuclideanCLM B⁻¹ := by
    rw [latticeCoveringMapLift_eq_ofEuclidean_comp hB]; rfl
  rw [hfun, fderiv_fderiv_comp_mulVecInv hB hg]
  congr 1
  · congr 1
    ext i
    simp [mulVec_inv_mulVec hB]
  · ext i
    simp [mulVec_inv_mulVec hB]

/-- Lifting the Laplace–Beltrami operator along `latticeCoveringMapLift hB`. -/
theorem laplaceBeltrami_latticeCoveringMapLift {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {u : LatticeFlatTorus hB → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContMDiffAt (TorusModel d) 𝓘(ℝ) 2 u (latticeCoveringMapLift hB x)) :
    laplaceBeltrami (TorusModel d) u (latticeCoveringMapLift hB x) =
      Δ (u ∘ latticeCoveringMapLift hB) x := by
  have hcomp := contDiffAt_comp_latticeCoveringMapLift hB hu
  have hgrad : DifferentiableAt ℝ (∇ (u ∘ latticeCoveringMapLift hB)) x :=
    (hcomp.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [← (isLocalRiemannianIsometry_latticeCoveringMapLift hB).laplaceBeltrami_comp hu,
    laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient hgrad]

/-- Lifting the Laplace–Beltrami operator via `ofEuclidean d`:
`Δ_{g_B} u(toWithMetric(ofEuclidean y)) = ∑ i j, (B⁻¹ B⁻ᵀ)_{ij} ∂_i ∂_j (u ∘ toWithMetric ∘ π)(y)`.
-/
theorem laplaceBeltrami_latticeTorus_eq_sum {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {u : LatticeFlatTorus hB → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hu : ContMDiffAt (TorusModel d) 𝓘(ℝ) 2 u
      (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y))) :
    laplaceBeltrami (TorusModel d) u
        (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y)) =
      ∑ i : Fin d, ∑ j : Fin d, (B⁻¹ * B⁻¹ᵀ) i j *
        fderiv ℝ (fderiv ℝ (u ∘ WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hx := latticeCoveringMapLift_mulVec hB y
  rw [← hx, laplaceBeltrami_latticeCoveringMapLift hB (hx ▸ hu),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin d) ℝ)]
  let g := u ∘ WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d
  have hg : ContDiffAt ℝ 2 g y := contMDiffAt_iff_contDiffAt.1
    (hu.comp y ((contMDiff_toWithMetric_comp_ofEuclidean hB 2).contMDiffAt))
  have hfun : u ∘ latticeCoveringMapLift hB = g ∘ mulVecEuclideanCLM B⁻¹ := by
    rw [latticeCoveringMapLift_eq_ofEuclidean_comp hB]; rfl
  let D := fderiv ℝ (fderiv ℝ g) y
  have hsingle (k : Fin d) :
      mulVecEuclideanCLM B⁻¹ (EuclideanSpace.single k 1) =
        ∑ i : Fin d, B⁻¹ i k • EuclideanSpace.single i 1 := by
    ext j
    rw [mulVecEuclideanCLM_ofLp, Matrix.mulVec, dotProduct, WithLp.ofLp_sum]
    simp [WithLp.ofLp_smul, PiLp.ofLp_single, Pi.single_apply]
  have hterm (k : Fin d) :
      iteratedFDeriv ℝ 2 (u ∘ latticeCoveringMapLift hB) (mulVecEuclideanCLM B y)
          ![(EuclideanSpace.basisFun (Fin d) ℝ) k, (EuclideanSpace.basisFun (Fin d) ℝ) k] =
        ∑ i : Fin d, ∑ j : Fin d, (B⁻¹ i k * B⁻¹ j k) *
          D (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have hk : (EuclideanSpace.basisFun (Fin d) ℝ) k = EuclideanSpace.single k 1 := by
      ext j; simp [EuclideanSpace.basisFun_apply]
    rw [hfun, hk, iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ (g ∘ mulVecEuclideanCLM B⁻¹)) (mulVecEuclideanCLM B y)
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) = _
    have h1 : (fderiv ℝ (fderiv ℝ g) y) (mulVecEuclideanCLM B⁻¹ (EuclideanSpace.single k 1)) =
        ∑ i : Fin d, B⁻¹ i k • (fderiv ℝ (fderiv ℝ g) y) (EuclideanSpace.single i 1) := by
      rw [hsingle k, map_sum]
      simp_rw [map_smul]
    rw [fderiv_fderiv_comp_mulVecInv hB hg, h1, hsingle k]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, map_sum, map_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rfl

private lemma inv_smul_matrix {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {c : ℝ}
    (hc : c ≠ 0) :
    (c • B)⁻¹ = c⁻¹ • B⁻¹ :=
  Matrix.inv_eq_left_inv (by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)])

/-- Scaling of the Riemannian gradient under `B ↦ c • B` (`c ≠ 0`):
`grad_{g_{cB}} u = c⁻² grad_{g_B} u`. -/
theorem mgradient_latticeTorus_smul {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {c : ℝ}
    (hc : c ≠ 0)
    (hcB : (c • B).det ≠ 0 := by
      rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero d hc) hB)
    {u : UnitAddTorus (Fin d) → ℝ} {z : UnitAddTorus (Fin d)}
    (hu : MDifferentiableAt (TorusModel d) 𝓘(ℝ) u z) :
    mgradient (TorusModel d) (u ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (latticeFlatMetric hcB) z) =
      (c ^ 2)⁻¹ • mgradient (TorusModel d) (u ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (latticeFlatMetric hB) z) := by
  obtain ⟨y, rfl⟩ := surjective_ofEuclidean d z
  have hu1 : MDifferentiableAt (TorusModel d) 𝓘(ℝ) (u ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y)) :=
    (WithMetric.mdifferentiableAt_comp_ofWithMetric_iff).2 hu
  have hu2 : MDifferentiableAt (TorusModel d) 𝓘(ℝ) (u ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric (latticeFlatMetric hcB) (ofEuclidean d y)) :=
    (WithMetric.mdifferentiableAt_comp_ofWithMetric_iff).2 hu
  have hcomp (g : Bundle.ContMDiffRiemannianMetric (TorusModel d) ∞ (Fin d → ℝ)
      (fun x : UnitAddTorus (Fin d) ↦ TangentSpace (TorusModel d) x)) :
      (u ∘ WithMetric.ofWithMetric) ∘ WithMetric.toWithMetric g ∘ ofEuclidean d =
        u ∘ ofEuclidean d := by
    ext w; simp
  rw [mgradient_latticeTorus_ofEuclidean hcB hu2, mgradient_latticeTorus_ofEuclidean hB hu1,
    hcomp (latticeFlatMetric hcB), hcomp (latticeFlatMetric hB),
    inv_smul_matrix hB hc, Matrix.transpose_smul, smul_mul_smul_comm, Matrix.smul_mulVec]
  change (c⁻¹ * c⁻¹) • ((B⁻¹ * B⁻¹ᵀ) *ᵥ _) = (c ^ 2)⁻¹ • ((B⁻¹ * B⁻¹ᵀ) *ᵥ _)
  rw [show c⁻¹ * c⁻¹ = (c ^ 2)⁻¹ by field_simp [hc]]

private lemma mdifferentiableAt_section_ofWithMetric {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {X : (w : UnitAddTorus (Fin d)) → TangentSpace (TorusModel d) w} {z : UnitAddTorus (Fin d)}
    (hX : MDifferentiableAt (TorusModel d) (TorusModel d).tangent
      (fun w ↦ (⟨w, X w⟩ : TangentBundle (TorusModel d) (UnitAddTorus (Fin d)))) z) :
    MDifferentiableAt (TorusModel d) (TorusModel d).tangent
      (fun w ↦ (⟨w, X w.ofWithMetric⟩ : TangentBundle (TorusModel d) (LatticeFlatTorus hB)))
      (WithMetric.toWithMetric (latticeFlatMetric hB) z) := by
  let X' : (w : LatticeFlatTorus hB) → TangentSpace (TorusModel d) w := fun w ↦ X w.ofWithMetric
  change MDifferentiableAt (TorusModel d) (TorusModel d).tangent
      (fun w ↦ (⟨w, X' w⟩ : TangentBundle (TorusModel d) (LatticeFlatTorus hB)))
      (WithMetric.toWithMetric (latticeFlatMetric hB) z)
  rw [mdifferentiableAt_section_iff]
  have hfun : (fun b : LatticeFlatTorus hB ↦
        (trivializationAt (Fin d → ℝ) (TangentSpace (TorusModel d))
          (WithMetric.toWithMetric (latticeFlatMetric hB) z) ⟨b, X' b⟩).2) =
      (fun u : UnitAddTorus (Fin d) ↦
        (trivializationAt (Fin d → ℝ) (TangentSpace (TorusModel d)) z ⟨u, X u⟩).2) ∘
        WithMetric.ofWithMetric := funext fun b ↦
    WithMetric.trivializationAt_apply_snd (WithMetric.toWithMetric (latticeFlatMetric hB) z) b
      (X' b)
  rw [hfun]
  exact WithMetric.mdifferentiableAt_comp_ofWithMetric_iff.2
    ((mdifferentiableAt_section_iff (TorusModel d) X).1 hX)

/-- Scaling invariance of the Levi-Civita connection under `B ↦ c • B` (`c ≠ 0`). -/
theorem leviCivitaConnection_latticeTorus_smul {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {c : ℝ} (hcB : (c • B).det ≠ 0)
    {X : (z : UnitAddTorus (Fin d)) → TangentSpace (TorusModel d) z} {z : UnitAddTorus (Fin d)}
    (hX : MDifferentiableAt (TorusModel d) (TorusModel d).tangent
      (fun w ↦ (⟨w, X w⟩ : TangentBundle (TorusModel d) (UnitAddTorus (Fin d)))) z)
    (v : Fin d → ℝ) :
    CovariantDerivative.leviCivitaConnection (TorusModel d) (LatticeFlatTorus hcB)
        (fun w ↦ X w.ofWithMetric) (WithMetric.toWithMetric (latticeFlatMetric hcB) z) v =
      CovariantDerivative.leviCivitaConnection (TorusModel d) (LatticeFlatTorus hB)
        (fun w ↦ X w.ofWithMetric) (WithMetric.toWithMetric (latticeFlatMetric hB) z) v := by
  obtain ⟨y, rfl⟩ := surjective_ofEuclidean d z
  rw [leviCivitaConnection_latticeTorus_ofEuclidean hcB
      (mdifferentiableAt_section_ofWithMetric hcB hX) v,
    leviCivitaConnection_latticeTorus_ofEuclidean hB
      (mdifferentiableAt_section_ofWithMetric hB hX) v]

/-- Scaling invariance of the Riemannian divergence under `B ↦ c • B` (`c ≠ 0`). -/
theorem divergence_latticeTorus_smul {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {c : ℝ}
    (hcB : (c • B).det ≠ 0)
    {X : (z : UnitAddTorus (Fin d)) → TangentSpace (TorusModel d) z} {z : UnitAddTorus (Fin d)}
    (hX : MDifferentiableAt (TorusModel d) (TorusModel d).tangent
      (fun w ↦ (⟨w, X w⟩ : TangentBundle (TorusModel d) (UnitAddTorus (Fin d)))) z) :
    divergence (TorusModel d) (fun w : LatticeFlatTorus hcB ↦ X w.ofWithMetric)
        (WithMetric.toWithMetric (latticeFlatMetric hcB) z) =
      divergence (TorusModel d) (fun w : LatticeFlatTorus hB ↦ X w.ofWithMetric)
        (WithMetric.toWithMetric (latticeFlatMetric hB) z) := by
  obtain ⟨y, rfl⟩ := surjective_ofEuclidean d z
  rw [divergence_latticeTorus_ofEuclidean hcB (mdifferentiableAt_section_ofWithMetric hcB hX),
    divergence_latticeTorus_ofEuclidean hB (mdifferentiableAt_section_ofWithMetric hB hX)]

/-- Scaling invariance of the Riemannian Hessian under `B ↦ c • B` (`c ≠ 0`). -/
theorem hessian_latticeTorus_smul {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {c : ℝ}
    (hcB : (c • B).det ≠ 0)
    {u : UnitAddTorus (Fin d) → ℝ} {z : UnitAddTorus (Fin d)}
    (hu : ContMDiffAt (TorusModel d) 𝓘(ℝ) 2 u z) (v w : Fin d → ℝ) :
    hessian (TorusModel d) (u ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (latticeFlatMetric hcB) z) v w =
      hessian (TorusModel d) (u ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (latticeFlatMetric hB) z) v w := by
  obtain ⟨y, rfl⟩ := surjective_ofEuclidean d z
  have hu1 : ContMDiffAt (TorusModel d) 𝓘(ℝ) 2 (u ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y)) :=
    hu.comp (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y))
      WithMetric.contMDiff_ofWithMetric.contMDiffAt
  have hu2 : ContMDiffAt (TorusModel d) 𝓘(ℝ) 2 (u ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric (latticeFlatMetric hcB) (ofEuclidean d y)) :=
    hu.comp (WithMetric.toWithMetric (latticeFlatMetric hcB) (ofEuclidean d y))
      WithMetric.contMDiff_ofWithMetric.contMDiffAt
  rw [hessian_latticeTorus_ofEuclidean hcB hu2 v w, hessian_latticeTorus_ofEuclidean hB hu1 v w]
  rfl

/-- Scaling of the Laplace–Beltrami operator under `B ↦ c • B` (`c ≠ 0`):
`Δ_{g_{cB}} u = c⁻² Δ_{g_B} u`. -/
theorem laplaceBeltrami_latticeTorus_smul {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {c : ℝ}
    (hc : c ≠ 0)
    (hcB : (c • B).det ≠ 0 := by
      rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero d hc) hB)
    {u : UnitAddTorus (Fin d) → ℝ} {z : UnitAddTorus (Fin d)}
    (hu : ContMDiffAt (TorusModel d) 𝓘(ℝ) 2 u z) :
    laplaceBeltrami (TorusModel d) (u ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (latticeFlatMetric hcB) z) =
      (c ^ 2)⁻¹ * laplaceBeltrami (TorusModel d) (u ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (latticeFlatMetric hB) z) := by
  obtain ⟨y, rfl⟩ := surjective_ofEuclidean d z
  have hu1 : ContMDiffAt (TorusModel d) 𝓘(ℝ) 2 (u ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y)) :=
    hu.comp (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y))
      WithMetric.contMDiff_ofWithMetric.contMDiffAt
  have hu2 : ContMDiffAt (TorusModel d) 𝓘(ℝ) 2 (u ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric (latticeFlatMetric hcB) (ofEuclidean d y)) :=
    hu.comp (WithMetric.toWithMetric (latticeFlatMetric hcB) (ofEuclidean d y))
      WithMetric.contMDiff_ofWithMetric.contMDiffAt
  have hcomp (g : Bundle.ContMDiffRiemannianMetric (TorusModel d) ∞ (Fin d → ℝ)
      (fun x : UnitAddTorus (Fin d) ↦ TangentSpace (TorusModel d) x)) :
      (u ∘ WithMetric.ofWithMetric) ∘ WithMetric.toWithMetric g ∘ ofEuclidean d =
        u ∘ ofEuclidean d := by
    ext w; simp
  rw [laplaceBeltrami_latticeTorus_eq_sum hcB hu2, laplaceBeltrami_latticeTorus_eq_sum hB hu1,
    hcomp (latticeFlatMetric hcB), hcomp (latticeFlatMetric hB)]
  simp only [inv_smul_matrix hB hc, Matrix.transpose_smul, smul_mul_smul_comm,
    Matrix.smul_apply, smul_eq_mul]
  rw [show c⁻¹ * c⁻¹ = (c ^ 2)⁻¹ by field_simp [hc]]
  simp_rw [mul_assoc, ← Finset.mul_sum]

end Operators

end UnitAddTorus
