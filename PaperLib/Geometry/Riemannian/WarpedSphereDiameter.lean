/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.WarpedIntervalSphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd

/-!
# Intrinsic Distance Bounds, Slice Volumes, and Boundary Convexity on `[a, b] ×_f S^m`

This module under standard Lean axioms complements
`PaperLib.Geometry.Riemannian.WarpedIntervalSphere` by
establishing the intrinsic Riemannian distance and diameter bounds, slice volume formulas, and
boundary second fundamental form / convexity criterion for the compact warped-product manifold
`[a, b] ×_f S^m` (`a < b`, `m : ℕ`, smooth strictly positive warping function `f : ℝ → ℝ`).

## Main declarations

* **Round sphere geodesic distance (`S^m`)**:
  `TauCeti.Manifold.exists_sphereGreatCircle_connecting`,
  `TauCeti.Manifold.arccos_le_riemannianEDist_sphere`,
  `TauCeti.Manifold.riemannianEDist_sphere_le_arccos`,
  `TauCeti.Manifold.riemannianEDist_sphere_eq_arccos`,
  `TauCeti.Manifold.riemannianEDist_sphere_le_pi`.
* **Intrinsic distance & diameter bounds on `[a, b] ×_f S^m`**:
  `TauCeti.Manifold.edist_flatIccCoord_le_riemannianEDist`,
  `TauCeti.Manifold.abs_flatIccCoord_sub_le_riemannianEDist_toReal`,
  `TauCeti.Manifold.pythagorean_le_riemannianEDist_warpedIntervalSphere`,
  `TauCeti.Manifold.riemannianEDist_warpedIntervalSphere_le`,
  `TauCeti.Manifold.riemannianEDist_warpedIntervalSphere_toReal_le_sqrt`,
  `TauCeti.Manifold.iSup_riemannianEDist_warpedIntervalSphere_ne_top`,
  `TauCeti.Manifold.iSup_riemannianEDist_warpedIntervalSphere_toReal_le`,
  `TauCeti.Manifold.sqrt_le_iSup_riemannianEDist_warpedIntervalSphere_toReal`,
  `TauCeti.Manifold.sub_lt_iSup_riemannianEDist_warpedIntervalSphere_toReal`.
* **Radial slice volume**:
  `TauCeti.Manifold.integral_radial_warpedIntervalSphere_indicator`,
  `TauCeti.Manifold.volume_warpedIntervalSphere_slice`.
* **Boundary second fundamental form & convexity criterion**:
  `TauCeti.Manifold.warpedVerticalField`,
  `TauCeti.Manifold.warpedOutwardNormal`,
  `TauCeti.Manifold.norm_warpedOutwardNormal`,
  `TauCeti.Manifold.inner_warpedOutwardNormal_vertical`,
  `TauCeti.Manifold.inner_leviCivitaConnection_warpedVerticalField_outwardNormal`,
  `TauCeti.Manifold.inner_leviCivitaConnection_warpedVerticalField_left`,
  `TauCeti.Manifold.inner_leviCivitaConnection_warpedVerticalField_right`,
  `TauCeti.Manifold.boundary_secondFundamentalForm_nonneg_iff`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Set Topology VectorField
  Fact.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Geodesic Distance on the Round Unit Sphere `S^m` -/

section SphereDistance

private lemma inner_sphere_mem_Icc {m : ℕ}
    (y₁ y₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    inner ℝ (y₁ : EuclideanSpace ℝ (Fin (m + 1))) (y₂ : EuclideanSpace ℝ (Fin (m + 1))) ∈
      Icc (-1 : ℝ) 1 := by
  have hcs := abs_real_inner_le_norm (y₁ : EuclideanSpace ℝ (Fin (m + 1)))
    (y₂ : EuclideanSpace ℝ (Fin (m + 1)))
  rw [mem_sphere_zero_iff_norm.mp y₁.property, mem_sphere_zero_iff_norm.mp y₂.property, mul_one]
      at hcs
  exact abs_le.mp hcs

/-- Any two points `y₁, y₂` on the round unit sphere `S^m` (`1 ≤ m`) are joined by a unit-speed
great circle arc of angular length `arccos ⟪y₁, y₂⟫`. -/
theorem exists_sphereGreatCircle_connecting {m : ℕ} (hm : 1 ≤ m)
    (y₁ y₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ∃ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (hu : inner ℝ (y₁ : EuclideanSpace ℝ (Fin (m + 1)))
        (u : EuclideanSpace ℝ (Fin (m + 1))) = 0),
      TauCeti.sphereGreatCircle y₁ u hu
        (Real.arccos (inner ℝ (y₁ : EuclideanSpace ℝ (Fin (m + 1)))
          (y₂ : EuclideanSpace ℝ (Fin (m + 1))))) = y₂ := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let c : ℝ := inner ℝ (y₁ : E) (y₂ : E)
  have hc : c ∈ Icc (-1 : ℝ) 1 := inner_sphere_mem_Icc y₁ y₂
  have hy₁ : ‖(y₁ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp y₁.property
  have hy₂ : ‖(y₂ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp y₂.property
  let w : E := (y₂ : E) - c • (y₁ : E)
  have hwy₁ : inner ℝ (y₁ : E) w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hy₁, one_pow,
      mul_one, c, sub_self]
  have hw_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    have hcomm : inner ℝ (y₂ : E) (y₁ : E) = c := real_inner_comm _ _
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hy₁, hy₂, one_pow, mul_one, hcomm]
    change 1 - c * c - c * (c - c) = 1 - c ^ 2
    ring
  by_cases hw0 : w = 0
  · have hc_sq : c ^ 2 = 1 := by
      have h0 : ‖w‖ ^ 2 = 0 := by rw [hw0, norm_zero, zero_pow two_ne_zero]
      linarith
    have hdim_orth : 0 < Module.finrank ℝ (Submodule.span ℝ {(y₁ : E)})ᗮ := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {(y₁ : E)})
      have hspan : Module.finrank ℝ (Submodule.span ℝ {(y₁ : E)}) = 1 :=
        finrank_span_singleton (by intro h; rw [h, norm_zero] at hy₁; norm_num at hy₁)
      rw [hspan, finrank_euclideanSpace_fin] at hsum
      omega
    have hnt : Nontrivial (Submodule.span ℝ {(y₁ : E)})ᗮ :=
      Module.nontrivial_of_finrank_pos hdim_orth
    obtain ⟨v, hv_ne⟩ := exists_ne (0 : (Submodule.span ℝ {(y₁ : E)})ᗮ)
    have hv_norm : ‖(v : E)‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hv_ne)
    let u : Metric.sphere (0 : E) 1 :=
      ⟨‖(v : E)‖⁻¹ • (v : E), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hv_norm]⟩
    have hu : inner ℝ (y₁ : E) (u : E) = 0 := by
      have hv_orth : inner ℝ (y₁ : E) (v : E) = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
      simp only [u, inner_smul_right, hv_orth, mul_zero]
    refine ⟨u, hu, ?_⟩
    apply Subtype.ext
    have hsin : Real.sin (Real.arccos c) = 0 := by
      rw [Real.sin_arccos, hc_sq, sub_self, Real.sqrt_zero]
    have hwy : (y₂ : E) = c • (y₁ : E) := sub_eq_zero.mp hw0
    change (TauCeti.sphereGreatCircle y₁ u hu (Real.arccos c) : E) = (y₂ : E)
    rw [TauCeti.coe_sphereGreatCircle, Real.cos_arccos hc.1 hc.2, hsin, zero_smul, add_zero, hwy]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u : Metric.sphere (0 : E) 1 :=
      ⟨‖w‖⁻¹ • w, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hw_pos.ne']⟩
    have hu : inner ℝ (y₁ : E) (u : E) = 0 := by
      simp only [u, inner_smul_right, hwy₁, mul_zero]
    refine ⟨u, hu, ?_⟩
    apply Subtype.ext
    rw [TauCeti.coe_sphereGreatCircle, Real.cos_arccos hc.1 hc.2, Real.sin_arccos, ← hw_sq,
      Real.sqrt_sq hw_pos.le]
    simp only [u, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul, w, add_sub_cancel]

private lemma norm_mfderiv_sphereGreatCircle_mul {m : ℕ}
    (y₁ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (hu : inner ℝ (y₁ : EuclideanSpace ℝ (Fin (m + 1)))
      (u : EuclideanSpace ℝ (Fin (m + 1))) = 0)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (s : ℝ) :
    ‖mfderiv 𝓘(ℝ) (𝓡 m) (fun t : ℝ ↦ TauCeti.sphereGreatCircle y₁ u hu (θ * t)) s (1 : ℝ)‖ =
      θ := by
  have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (I'' := 𝓡 m) s
    ((TauCeti.contMDiff_sphereGreatCircle y₁ u hu).mdifferentiable (by simp) (θ * s))
    ((contDiff_const.mul contDiff_id).contMDiff.mdifferentiable one_ne_zero s)
  have h1eq : mfderiv 𝓘(ℝ) (𝓡 m) (TauCeti.sphereGreatCircle y₁ u hu ∘ fun t : ℝ ↦ θ * t) s (1 : ℝ) =
      mfderiv 𝓘(ℝ) (𝓡 m) (TauCeti.sphereGreatCircle y₁ u hu) (θ * s)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ θ * t) s (1 : ℝ)) :=
    congrArg (fun L ↦ L (1 : ℝ)) hcomp
  let one : TangentSpace 𝓘(ℝ) (θ * s) := (1 : ℝ)
  have hmul : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ θ * t) s (1 : ℝ) = θ • one := by
    have hd : HasDerivAt (fun t : ℝ ↦ θ * t) θ s := by
      simpa using (hasDerivAt_id s).const_mul θ
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun t : ℝ ↦ θ * t) s (1 : ℝ) = θ • (1 : ℝ)
    rw [fderiv_apply_one_eq_deriv, hd.deriv, smul_eq_mul, mul_one]
  change ‖mfderiv 𝓘(ℝ) (𝓡 m) (TauCeti.sphereGreatCircle y₁ u hu ∘ fun t : ℝ ↦ θ * t) s (1 : ℝ)‖ = θ
  rw [h1eq, hmul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
  dsimp only [one]
  rw [← Manifold.curveVelocity_apply, TauCeti.norm_curveVelocity_sphereGreatCircle, mul_one]

/-- Exact upper bound for the Riemannian distance on the round unit sphere `S^m` (`1 ≤ m`):
`d_{S^m}(y₁, y₂) ≤ arccos ⟪y₁, y₂⟫`. -/
theorem riemannianEDist_sphere_le_arccos {m : ℕ} (hm : 1 ≤ m)
    (y₁ y₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    riemannianEDist (𝓡 m) y₁ y₂ ≤
      ENNReal.ofReal (Real.arccos (inner ℝ (y₁ : EuclideanSpace ℝ (Fin (m + 1)))
        (y₂ : EuclideanSpace ℝ (Fin (m + 1))))) := by
  let θ : ℝ := Real.arccos (inner ℝ (y₁ : EuclideanSpace ℝ (Fin (m + 1)))
    (y₂ : EuclideanSpace ℝ (Fin (m + 1))))
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  obtain ⟨u, hu, hgc⟩ := exists_sphereGreatCircle_connecting hm y₁ y₂
  let σ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    fun s ↦ TauCeti.sphereGreatCircle y₁ u hu (θ * s)
  have hσ_smooth : ContMDiff 𝓘(ℝ) (𝓡 m) 1 σ :=
    ((TauCeti.contMDiff_sphereGreatCircle y₁ u hu).of_le le_top).comp
      ((contDiff_const.mul contDiff_id).contMDiff)
  have h0 : σ 0 = y₁ := by simp [σ]
  have h1 : σ 1 = y₂ := by simpa [σ, θ] using hgc
  refine (riemannianEDist_le_pathELength hσ_smooth.contMDiffOn h0 h1 zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  have hlen : (∫⁻ s in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ) (𝓡 m) σ s (1 : ℝ)‖ₑ) = ENNReal.ofReal θ := by
    calc ∫⁻ s in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ) (𝓡 m) σ s (1 : ℝ)‖ₑ
        = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal θ :=
          setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
            rw [← ofReal_norm, norm_mfderiv_sphereGreatCircle_mul y₁ u hu hθ0 s]
      _ = ENNReal.ofReal θ := by simp
  exact hlen.le

/-- Exact lower bound for the Riemannian distance on the round unit sphere `S^m`:
`arccos ⟪y₁, y₂⟫ ≤ d_{S^m}(y₁, y₂)` for every `m : ℕ`. -/
theorem arccos_le_riemannianEDist_sphere {m : ℕ}
    (y₁ y₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ENNReal.ofReal (Real.arccos (inner ℝ (y₁ : EuclideanSpace ℝ (Fin (m + 1)))
        (y₂ : EuclideanSpace ℝ (Fin (m + 1))))) ≤
      riemannianEDist (𝓡 m) y₁ y₂ := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hy₁ : ‖(y₁ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp y₁.property
  have hle_r : ∀ r : ℝ, 0 < r → r < 1 →
      ENNReal.ofReal (Real.arccos (r * inner ℝ (y₁ : E) (y₂ : E)) - Real.arccos r) ≤
        riemannianEDist (𝓡 m) y₁ y₂ := fun r hr0 hr1 ↦ by
    let L : E →L[ℝ] ℝ := r • innerSL ℝ (y₁ : E)
    let g : Metric.sphere (0 : E) 1 → ℝ := fun z ↦ Real.arccos (L (z : E))
    have hinner_bd : ∀ z : Metric.sphere (0 : E) 1,
        |r * inner ℝ (y₁ : E) (z : E)| ≤ r := fun z ↦ by
      have hz := abs_le.mpr (inner_sphere_mem_Icc y₁ z)
      rw [abs_mul, abs_of_pos hr0]
      exact mul_le_of_le_one_right hr0.le hz
    have hlin_c1 : ContMDiff (𝓡 m) 𝓘(ℝ) 1 (fun z : Metric.sphere (0 : E) 1 ↦ L (z : E)) :=
      L.contDiff.contMDiff.comp (contMDiff_coe_sphere (E := E) (n := m))
    have harc_on : ContDiffOn ℝ 1 Real.arccos (Ioo (-1 : ℝ) 1) := by
      rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun t ht ↦
          (Real.hasDerivAt_arccos ht.1.ne' ht.2.ne).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      rw [contDiffOn_zero]
      refine ContinuousOn.congr (f := fun t : ℝ ↦ -(1 / Real.sqrt (1 - t ^ 2))) ?_ ?_
      · intro t ht
        have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        exact (((continuousAt_const.div
          ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt)
          (Real.sqrt_pos.mpr hpos).ne')).neg).continuousWithinAt
      · intro t ht
        exact (Real.hasDerivAt_arccos ht.1.ne' ht.2.ne).deriv
    have hg_smooth : ContMDiff (𝓡 m) 𝓘(ℝ) 1 g := by
      intro z
      have hmem : L (z : E) ∈ Ioo (-1 : ℝ) 1 := by
        change r * inner ℝ (y₁ : E) (z : E) ∈ Ioo (-1 : ℝ) 1
        exact ⟨by linarith [(abs_le.mp (hinner_bd z)).1], by linarith [(abs_le.mp (hinner_bd z)).2]⟩
      exact ContMDiffAt.comp (g := Real.arccos) (f := fun w : Metric.sphere (0 : E) 1 ↦ L (w : E)) z
        (harc_on.contDiffAt (isOpen_Ioo.mem_nhds hmem)).contMDiffAt (hlin_c1 z)
    have hderiv_le : ∀ (z : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 m) z),
        ‖mvfderiv (𝓡 m) g z v‖ₑ ≤ (1 : ℝ≥0) * ‖v‖ₑ := fun z v ↦ by
      rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      let c := inner ℝ (y₁ : E) (z : E)
      have hc : c ∈ Icc (-1 : ℝ) 1 := inner_sphere_mem_Icc y₁ z
      have hrc : r * c ≠ -1 ∧ r * c ≠ 1 :=
        ⟨by linarith [(abs_le.mp (hinner_bd z)).1], by linarith [(abs_le.mp (hinner_bd z)).2]⟩
      have hcomp := TauCeti.mvfderiv_scalar_comp (hlin_c1.mdifferentiableAt one_ne_zero (x := z))
        (Real.hasDerivAt_arccos hrc.1 hrc.2).differentiableAt
      have hcomp_v := congrArg (fun M ↦ M v) hcomp
      rw [smul_apply, smul_eq_mul, show L (z : E) = r * c from rfl,
        (Real.hasDerivAt_arccos hrc.1 hrc.2).deriv] at hcomp_v
      have hι : MDifferentiableAt (𝓡 m) 𝓘(ℝ, E) ((↑) : Metric.sphere (0 : E) 1 → E) z :=
        (contMDiff_coe_sphere (E := E) (n := m) (m := 1)).mdifferentiableAt one_ne_zero
      have hlin_v : mvfderiv (𝓡 m) (fun w : Metric.sphere (0 : E) 1 ↦ L (w : E)) z v =
          r * inner ℝ (y₁ : E) (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : E) 1 → E) z v) :=
        L.mvfderiv_comp_apply hι v
      have hg_v : mvfderiv (𝓡 m) g z v =
          -(1 / Real.sqrt (1 - (r * c) ^ 2)) *
            (r * inner ℝ (y₁ : E) (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : E) 1 → E) z v)) := by
        change mvfderiv (𝓡 m) (Real.arccos ∘ fun w : Metric.sphere (0 : E) 1 ↦ L (w : E)) z v = _
        rw [hcomp_v, hlin_v]
      rw [hg_v]
      have horth : inner ℝ (z : E) (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : E) 1 → E) z v) = 0 :=
        TauCeti.inner_coe_mvfderiv_subtypeVal_sphere z v
      have hproj : inner ℝ (y₁ : E) (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : E) 1 → E) z v) =
          inner ℝ ((y₁ : E) - c • (z : E))
            (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : E) 1 → E) z v) := by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, horth, mul_zero, sub_zero]
      have hproj_norm : ‖(y₁ : E) - c • (z : E)‖ = Real.sqrt (1 - c ^ 2) := by
        have hcomm : inner ℝ (z : E) (y₁ : E) = c := real_inner_comm _ _
        have hsq : ‖(y₁ : E) - c • (z : E)‖ ^ 2 = 1 - c ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, hy₁,
            mem_sphere_zero_iff_norm.mp z.property, one_pow, mul_one, hcomm]
          change 1 - c * c - c * (c - c) = 1 - c ^ 2
          ring
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have hcs : |inner ℝ (y₁ : E) (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : E) 1 → E) z v)| ≤
          Real.sqrt (1 - c ^ 2) * ‖v‖ := by
        rw [hproj, ← hproj_norm, TauCeti.norm_tangentSpace_sphere]
        exact abs_real_inner_le_norm _ _
      have hc_sq : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
      have hr_sq : r ^ 2 < 1 := by nlinarith [hr0, hr1]
      have hden_pos : 0 < Real.sqrt (1 - (r * c) ^ 2) :=
        Real.sqrt_pos.mpr (by rw [mul_pow]; nlinarith [sq_nonneg r, sq_nonneg c])
      have hratio : r * Real.sqrt (1 - c ^ 2) ≤ Real.sqrt (1 - (r * c) ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt (by linarith), mul_pow]
        nlinarith [sq_nonneg c]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hden_pos,
        abs_mul, abs_of_pos hr0, one_div, inv_mul_eq_div, div_le_iff₀ hden_pos]
      calc r * |inner ℝ (y₁ : E) (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : E) 1 → E) z v)|
          ≤ r * (Real.sqrt (1 - c ^ 2) * ‖v‖) := mul_le_mul_of_nonneg_left hcs hr0.le
        _ = (r * Real.sqrt (1 - c ^ 2)) * ‖v‖ := by ring
        _ ≤ Real.sqrt (1 - (r * c) ^ 2) * ‖v‖ :=
            mul_le_mul_of_nonneg_right hratio (norm_nonneg v)
        _ = ‖v‖ * Real.sqrt (1 - (r * c) ^ 2) := mul_comm _ _
    have hed := TauCeti.Manifold.edist_le_mul_riemannianEDist (I := 𝓡 m) (C := 1)
      hg_smooth one_ne_zero hderiv_le y₁ y₂
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq] at hed
    have hg1 : g y₁ = Real.arccos r := by
      change Real.arccos (r * inner ℝ (y₁ : E) (y₁ : E)) = Real.arccos r
      simp only [real_inner_self_eq_norm_sq, hy₁, one_pow, mul_one]
    have hge : Real.arccos (r * inner ℝ (y₁ : E) (y₂ : E)) - Real.arccos r ≤ |g y₁ - g y₂| := by
      rw [hg1, abs_sub_comm]
      exact le_abs_self _
    exact (ENNReal.ofReal_le_ofReal hge).trans hed
  have htend : Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal (Real.arccos (r * inner ℝ (y₁ : E) (y₂ : E)) - Real.arccos r))
      (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (Real.arccos (inner ℝ (y₁ : E) (y₂ : E))))) := by
    have h1 : Tendsto (fun r : ℝ ↦ Real.arccos (r * inner ℝ (y₁ : E) (y₂ : E)) - Real.arccos r)
        (𝓝[<] 1) (𝓝 (Real.arccos (1 * inner ℝ (y₁ : E) (y₂ : E)) - Real.arccos 1)) :=
      ((Real.continuous_arccos.comp (continuous_id.mul continuous_const)).sub
        Real.continuous_arccos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simp only [one_mul, Real.arccos_one, sub_zero] at h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp h1
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact hle_r r hr.1 hr.2

/-- Exact Riemannian distance formula on the round unit sphere `S^m` (`1 ≤ m`):
`d_{S^m}(y₁, y₂) = arccos ⟪y₁, y₂⟫`. -/
theorem riemannianEDist_sphere_eq_arccos {m : ℕ} (hm : 1 ≤ m)
    (y₁ y₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    riemannianEDist (𝓡 m) y₁ y₂ =
      ENNReal.ofReal (Real.arccos (inner ℝ (y₁ : EuclideanSpace ℝ (Fin (m + 1)))
        (y₂ : EuclideanSpace ℝ (Fin (m + 1))))) :=
  le_antisymm (riemannianEDist_sphere_le_arccos hm y₁ y₂) (arccos_le_riemannianEDist_sphere y₁ y₂)

/-- The intrinsic Riemannian diameter of the round unit sphere `S^m` (`1 ≤ m`) is at most `π`. -/
theorem riemannianEDist_sphere_le_pi {m : ℕ} (hm : 1 ≤ m)
    (y₁ y₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    riemannianEDist (𝓡 m) y₁ y₂ ≤ ENNReal.ofReal Real.pi :=
  (riemannianEDist_sphere_le_arccos hm y₁ y₂).trans (ENNReal.ofReal_le_ofReal (Real.arccos_le_pi _))

end SphereDistance

/-! ### Section 2: Intrinsic Distance and Diameter Bounds on `[a, b] ×_f S^m` -/

section DistanceAndDiameter

variable {a b : ℝ} [hab : Fact (a < b)] {m : ℕ} {f : ℝ → ℝ}
  {hf_smooth : ContDiff ℝ ∞ f} {hf_pos : ∀ t ∈ Icc a b, 0 < f t}

private lemma norm_mfderiv_flatIcc_curve_eq_abs_deriv
    {γ₁ : ℝ → WithMetric (flatIccMetric a b)} {s : ℝ}
    (hγ₁s : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) γ₁ s) :
    ‖mfderiv 𝓘(ℝ) (𝓡∂ 1) γ₁ s (1 : ℝ)‖ = |deriv (flatIccCoord a b ∘ γ₁) s| := by
  have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ)) s
    ((contMDiff_flatIccCoord (a := a) (b := b) (k := 1)).mdifferentiableAt one_ne_zero) hγ₁s
  have h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (flatIccCoord a b ∘ γ₁) s (1 : ℝ) =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) (γ₁ s) (mfderiv 𝓘(ℝ) (𝓡∂ 1) γ₁ s (1 : ℝ)) :=
    congrArg (fun L ↦ L (1 : ℝ)) hcomp
  have hiso := (isLocalRiemannianIsometry_flatIccCoord (a := a) (b := b)).inner_mfderiv
    (γ₁ s) (mfderiv 𝓘(ℝ) (𝓡∂ 1) γ₁ s (1 : ℝ)) (mfderiv 𝓘(ℝ) (𝓡∂ 1) γ₁ s (1 : ℝ))
  rw [← h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hiso
  have hnorm_real :
      ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) (flatIccCoord a b ∘ γ₁) s (1 : ℝ)‖ =
        |deriv (flatIccCoord a b ∘ γ₁) s| := by
    rw [norm_tangentSpace_vectorSpace, mfderiv_eq_fderiv]
    change ‖fderiv ℝ (flatIccCoord a b ∘ γ₁) s (1 : ℝ)‖ = _
    rw [fderiv_apply_one_eq_deriv, Real.norm_eq_abs]
  rw [hnorm_real] at hiso
  nlinarith [norm_nonneg (mfderiv 𝓘(ℝ) (𝓡∂ 1) γ₁ s (1 : ℝ)),
    abs_nonneg (deriv (flatIccCoord a b ∘ γ₁) s)]

private lemma warpedTangentEquiv_mfderiv_curve
    {γ : ℝ → WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)} {s : ℝ}
    (hγs : MDifferentiableAt 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) γ s) :
    warpedTangentEquiv (γ s) (mfderiv 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) γ s (1 : ℝ)) =
      (mfderiv 𝓘(ℝ) (𝓡∂ 1) (fun t ↦ (γ t).ofWithMetric.1) s (1 : ℝ),
        mfderiv 𝓘(ℝ) (𝓡 m) (fun t ↦ (γ t).ofWithMetric.2) s (1 : ℝ)) := by
  have hof : MDifferentiableAt 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) (WithMetric.ofWithMetric ∘ γ) s :=
    (WithMetric.contMDiff_ofWithMetric.mdifferentiableAt one_ne_zero).comp s hγs
  have hcomp_of : mfderiv 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) (WithMetric.ofWithMetric ∘ γ) s (1 : ℝ) =
      mfderiv ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) WithMetric.ofWithMetric (γ s)
        (mfderiv 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) γ s (1 : ℝ)) :=
    congrArg (fun L ↦ L (1 : ℝ))
      (mfderiv_comp (I := 𝓘(ℝ)) (I' := (𝓡∂ 1).prod (𝓡 m)) (I'' := (𝓡∂ 1).prod (𝓡 m)) s
        (WithMetric.contMDiff_ofWithMetric.mdifferentiableAt one_ne_zero) hγs)
  have hcomp1 : mfderiv 𝓘(ℝ) (𝓡∂ 1) (fun t ↦ (γ t).ofWithMetric.1) s (1 : ℝ) =
      mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ 1) Prod.fst (γ s).ofWithMetric
        (mfderiv 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) (WithMetric.ofWithMetric ∘ γ) s (1 : ℝ)) :=
    congrArg (fun L ↦ L (1 : ℝ))
      (mfderiv_comp (I := 𝓘(ℝ)) (I' := (𝓡∂ 1).prod (𝓡 m)) (I'' := 𝓡∂ 1) s
        (contMDiff_fst.mdifferentiableAt one_ne_zero) hof)
  have hcomp2 : mfderiv 𝓘(ℝ) (𝓡 m) (fun t ↦ (γ t).ofWithMetric.2) s (1 : ℝ) =
      mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡 m) Prod.snd (γ s).ofWithMetric
        (mfderiv 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) (WithMetric.ofWithMetric ∘ γ) s (1 : ℝ)) :=
    congrArg (fun L ↦ L (1 : ℝ))
      (mfderiv_comp (I := 𝓘(ℝ)) (I' := (𝓡∂ 1).prod (𝓡 m)) (I'' := 𝓡 m) s
        (contMDiff_snd.mdifferentiableAt one_ne_zero) hof)
  rw [warpedTangentEquiv_apply, ← hcomp_of, tangentSpaceProdEquiv_apply]
  exact Prod.ext (by rw [hcomp1, mfderiv_fst]; rfl) (by rw [hcomp2, mfderiv_snd]; rfl)

/-- The interval coordinate projection `q ↦ flatIccCoord a b q.ofWithMetric.1` is 1-Lipschitz
with respect to the intrinsic Riemannian extended distance on `[a, b] ×_f S^m`. -/
theorem edist_flatIccCoord_le_riemannianEDist
    (p q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :
    edist (flatIccCoord a b p.ofWithMetric.1) (flatIccCoord a b q.ofWithMetric.1) ≤
      riemannianEDist ((𝓡∂ 1).prod (𝓡 m)) p q := by
  let φ : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) → ℝ :=
    fun r ↦ flatIccCoord a b r.ofWithMetric.1
  have hφ_smooth : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ) 1 φ :=
    (contMDiff_flatIccCoord (a := a) (b := b) (k := 1)).comp
      (contMDiff_fst.comp WithMetric.contMDiff_ofWithMetric)
  have hlip := TauCeti.Manifold.edist_le_mul_riemannianEDist (I := (𝓡∂ 1).prod (𝓡 m)) (C := 1)
    hφ_smooth one_ne_zero (fun r v ↦ ?_) p q
  · simpa [φ] using hlip
  rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcomp : mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ) φ r v =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) r.ofWithMetric.1 (warpedTangentEquiv r v).1 := by
    have h1 : mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ) φ r v =
        mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) r.ofWithMetric.1
          (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ 1) (Prod.fst ∘ WithMetric.ofWithMetric) r v) :=
      congrArg (fun L ↦ L v)
        (mfderiv_comp (I := (𝓡∂ 1).prod (𝓡 m)) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ)) r
          ((contMDiff_flatIccCoord (a := a) (b := b) (k := 1)).mdifferentiableAt one_ne_zero)
          ((contMDiff_fst.comp WithMetric.contMDiff_ofWithMetric).mdifferentiableAt one_ne_zero))
    have h2 : mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ 1) (Prod.fst ∘ WithMetric.ofWithMetric) r v =
        mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ 1) Prod.fst r.ofWithMetric
          (mfderiv ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) WithMetric.ofWithMetric r v) :=
      congrArg (fun L ↦ L v)
        (mfderiv_comp (I := (𝓡∂ 1).prod (𝓡 m)) (I' := (𝓡∂ 1).prod (𝓡 m)) (I'' := 𝓡∂ 1) r
          (contMDiff_fst.mdifferentiableAt one_ne_zero)
          (WithMetric.contMDiff_ofWithMetric.mdifferentiableAt one_ne_zero))
    rw [h1, h2, warpedTangentEquiv_apply, tangentSpaceProdEquiv_apply, mfderiv_fst]
    rfl
  have hiso := (isLocalRiemannianIsometry_flatIccCoord (a := a) (b := b)).inner_mfderiv
    r.ofWithMetric.1 (warpedTangentEquiv r v).1 (warpedTangentEquiv r v).1
  rw [inner_tangentSpace_vectorSpace, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hiso
  have hnorm1 : ‖mvfderiv ((𝓡∂ 1).prod (𝓡 m)) φ r v‖ = ‖(warpedTangentEquiv r v).1‖ := by
    have hfrom : mvfderiv ((𝓡∂ 1).prod (𝓡 m)) φ r v =
        NormedSpace.fromTangentSpace (flatIccCoord a b r.ofWithMetric.1)
          (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) r.ofWithMetric.1 (warpedTangentEquiv r v).1) := by
      rw [← hcomp]; rfl
    rw [hfrom]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hiso
  rw [hnorm1]
  have hle_sq : ‖(warpedTangentEquiv r v).1‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_warpedIntervalSphere_eq]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq

/-- Real-valued 1-Lipschitz lower bound for the interval coordinate projection on `[a, b] ×_f S^m`
(`1 ≤ m`): `|t(p) - t(q)| ≤ d(p, q)`. -/
theorem abs_flatIccCoord_sub_le_riemannianEDist_toReal (hm : 1 ≤ m)
    (p q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :
    |flatIccCoord a b p.ofWithMetric.1 - flatIccCoord a b q.ofWithMetric.1| ≤
      (riemannianEDist ((𝓡∂ 1).prod (𝓡 m)) p q).toReal := by
  have _ : ConnectedSpace (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :=
    connectedSpace_warpedIntervalSphere hm
  have hne : riemannianEDist ((𝓡∂ 1).prod (𝓡 m)) p q ≠ ⊤ := riemannianEDist_ne_top _ p q
  have h := ENNReal.toReal_mono hne (edist_flatIccCoord_le_riemannianEDist p q)
  rwa [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] at h

private lemma lintegral_sqrt_sq_add_sq_ge {u v : ℝ → ℝ}
    (hu_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ u s) (hv_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ v s)
    (hu_meas : AEMeasurable (fun s ↦ ENNReal.ofReal (u s)) (volume.restrict (Ioo (0 : ℝ) 1)))
    {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ENNReal.ofReal A ≤ ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (u s))
    (hB : ENNReal.ofReal B ≤ ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (v s)) :
    ENNReal.ofReal (Real.sqrt (A ^ 2 + B ^ 2)) ≤
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (u s ^ 2 + v s ^ 2)) := by
  set R : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
  rcases eq_or_lt_of_le (show 0 ≤ R from Real.sqrt_nonneg _) with hR0 | hRpos
  · rw [← hR0, ENNReal.ofReal_zero]
    exact zero_le
  · let α : ℝ := A / R
    let β : ℝ := B / R
    have hα0 : 0 ≤ α := div_nonneg hA0 hRpos.le
    have hβ0 : 0 ≤ β := div_nonneg hB0 hRpos.le
    have hRsq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
    have hunit : α ^ 2 + β ^ 2 = 1 := by
      dsimp only [α, β]
      rw [div_pow, div_pow, ← add_div, ← hRsq, div_self (pow_ne_zero 2 hRpos.ne')]
    have hcomb : α * A + β * B = R := by
      dsimp only [α, β]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, ← hRsq, sq,
        mul_div_cancel_right₀ _ hRpos.ne']
    calc ENNReal.ofReal R
        = ENNReal.ofReal α * ENNReal.ofReal A + ENNReal.ofReal β * ENNReal.ofReal B := by
          rw [← ENNReal.ofReal_mul hα0, ← ENNReal.ofReal_mul hβ0,
            ← ENNReal.ofReal_add (mul_nonneg hα0 hA0) (mul_nonneg hβ0 hB0), hcomb]
      _ ≤ ENNReal.ofReal α * (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (u s)) +
          ENNReal.ofReal β * (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (v s)) := by
          gcongr
      _ = (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal α * ENNReal.ofReal (u s)) +
          (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal β * ENNReal.ofReal (v s)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ s in Ioo (0 : ℝ) 1,
            (ENNReal.ofReal α * ENNReal.ofReal (u s) +
              ENNReal.ofReal β * ENNReal.ofReal (v s)) :=
          (lintegral_add_left' (hu_meas.const_mul _) _).symm
      _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (u s ^ 2 + v s ^ 2)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
          rw [← ENNReal.ofReal_mul hα0, ← ENNReal.ofReal_mul hβ0,
            ← ENNReal.ofReal_add (mul_nonneg hα0 (hu_nn s hs)) (mul_nonneg hβ0 (hv_nn s hs))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq : (α * u s + β * v s) ^ 2 ≤ u s ^ 2 + v s ^ 2 := by
            have hcs : (α * u s + β * v s) ^ 2 + (α * v s - β * u s) ^ 2 =
                (α ^ 2 + β ^ 2) * (u s ^ 2 + v s ^ 2) := by ring
            rw [hunit, one_mul] at hcs
            nlinarith [sq_nonneg (α * v s - β * u s)]
          rw [← Real.sqrt_sq (add_nonneg (mul_nonneg hα0 (hu_nn s hs))
            (mul_nonneg hβ0 (hv_nn s hs)))]
          exact Real.sqrt_le_sqrt hsq

/-- Sharp Pythagorean lower bound for the intrinsic Riemannian distance on `[a, b] ×_f S^m`:
if `0 < c ≤ f(t)` for all `t ∈ [a, b]`, then
`√((t(p) - t(q))² + (c · arccos ⟪y(p), y(q)⟫)²) ≤ d(p, q)`. -/
theorem pythagorean_le_riemannianEDist_warpedIntervalSphere {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t ∈ Icc a b, c ≤ f t)
    (p q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :
    ENNReal.ofReal (Real.sqrt
        ((flatIccCoord a b p.ofWithMetric.1 - flatIccCoord a b q.ofWithMetric.1) ^ 2 +
          (c * Real.arccos (inner ℝ (p.ofWithMetric.2 : EuclideanSpace ℝ (Fin (m + 1)))
            (q.ofWithMetric.2 : EuclideanSpace ℝ (Fin (m + 1))))) ^ 2)) ≤
      riemannianEDist ((𝓡∂ 1).prod (𝓡 m)) p q := by
  refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  let γ₁ : ℝ → WithMetric (flatIccMetric a b) := fun s ↦ (γ s).ofWithMetric.1
  let γ₂ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := fun s ↦ (γ s).ofWithMetric.2
  have hγ₁ : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) 1 γ₁ (Icc 0 1) :=
    contMDiff_fst.comp_contMDiffOn (WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγ)
  have hγ₂ : ContMDiffOn 𝓘(ℝ) (𝓡 m) 1 γ₂ (Icc 0 1) :=
    contMDiff_snd.comp_contMDiffOn (WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγ)
  let tγ : ℝ → ℝ := flatIccCoord a b ∘ γ₁
  have htγ : ContDiffOn ℝ 1 tγ (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiff_flatIccCoord (a := a) (b := b) (k := 1)).comp_contMDiffOn hγ₁)
  let u : ℝ → ℝ := fun s ↦ ‖mfderiv 𝓘(ℝ) (𝓡∂ 1) γ₁ s (1 : ℝ)‖
  let v : ℝ → ℝ := fun s ↦ c * ‖mfderiv 𝓘(ℝ) (𝓡 m) γ₂ s (1 : ℝ)‖
  have hu_eq : ∀ s ∈ Ioo (0 : ℝ) 1, u s = |deriv tγ s| := fun s hs ↦
    norm_mfderiv_flatIcc_curve_eq_abs_deriv
      ((hγ₁.contMDiffAt (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt one_ne_zero)
  have hu_meas : AEMeasurable (fun s ↦ ENNReal.ofReal (u s)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hcont_deriv : ContinuousOn (fun s ↦ ENNReal.ofReal |deriv tγ s|) (Ioo (0 : ℝ) 1) := by
      have hc1 : ContinuousOn (deriv tγ) (Ioo (0 : ℝ) 1) :=
        ((htγ.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)
      exact ENNReal.continuous_ofReal.comp_continuousOn (continuous_abs.comp_continuousOn hc1)
    refine (hcont_deriv.aemeasurable measurableSet_Ioo).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [hu_eq s hs]
  have hA : ENNReal.ofReal |flatIccCoord a b p.ofWithMetric.1 - flatIccCoord a b q.ofWithMetric.1| ≤
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (u s) := by
    have hlen1 : pathELength (𝓡∂ 1) γ₁ 0 1 = ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (u s) := by
      rw [pathELength_eq_lintegral_mfderiv_Ioo]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [← ofReal_norm]; rfl
    rw [← hlen1]
    have hlen_eq : pathELength 𝓘(ℝ) tγ 0 1 = pathELength (𝓡∂ 1) γ₁ 0 1 := by
      rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm, norm_tangentSpace_vectorSpace, mfderiv_eq_fderiv]
      change ENNReal.ofReal ‖fderiv ℝ tγ s (1 : ℝ)‖ = _
      rw [fderiv_apply_one_eq_deriv, Real.norm_eq_abs, ← hu_eq s hs]
      rfl
    rw [← hlen_eq]
    have h0 : tγ 0 = flatIccCoord a b p.ofWithMetric.1 := by simp [tγ, γ₁, hγ0]
    have h1 : tγ 1 = flatIccCoord a b q.ofWithMetric.1 := by simp [tγ, γ₁, hγ1]
    have hed : edist (tγ 0) (tγ 1) ≤ pathELength 𝓘(ℝ) tγ 0 1 := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ))]
      exact riemannianEDist_le_pathELength (contMDiffOn_iff_contDiffOn.mpr htγ) rfl rfl zero_le_one
    rwa [h0, h1, edist_dist, Real.dist_eq] at hed
  have hB : ENNReal.ofReal (c * Real.arccos (inner ℝ
        (p.ofWithMetric.2 : EuclideanSpace ℝ (Fin (m + 1)))
        (q.ofWithMetric.2 : EuclideanSpace ℝ (Fin (m + 1))))) ≤
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (v s) := by
    have hlen2 : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (v s) =
        ENNReal.ofReal c * pathELength (𝓡 m) γ₂ 0 1 := by
      rw [pathELength_eq_lintegral_mfderiv_Ioo, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hc0.le]; rfl
    rw [hlen2, ENNReal.ofReal_mul hc0.le]
    gcongr
    exact (arccos_le_riemannianEDist_sphere p.ofWithMetric.2 q.ofWithMetric.2).trans
      (riemannianEDist_le_pathELength hγ₂ (by simp [γ₂, hγ0]) (by simp [γ₂, hγ1]) zero_le_one)
  have hmink := lintegral_sqrt_sq_add_sq_ge (u := u) (v := v)
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ mul_nonneg hc0.le (norm_nonneg _)) hu_meas
    (abs_nonneg _) (mul_nonneg hc0.le (Real.arccos_nonneg _)) hA hB
  rw [sq_abs] at hmink
  refine hmink.trans ?_
  refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hγs : MDifferentiableAt 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) γ s :=
    (hγ.contMDiffAt (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt one_ne_zero
  have hsq := norm_sq_warpedIntervalSphere_eq (γ s) (mfderiv 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) γ s (1 : ℝ))
  rw [warpedTangentEquiv_mfderiv_curve hγs] at hsq
  have hfc : c ≤ f (flatIccCoord a b (γ₁ s)) := by
    rw [flatIccCoord_def]
    exact hc _ (γ₁ s).ofWithMetric.property
  have hle_sq : u s ^ 2 + v s ^ 2 ≤ ‖mfderiv 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) γ s (1 : ℝ)‖ ^ 2 := by
    dsimp only [u, v]
    rw [hsq, mul_pow]
    have hf_sq : c ^ 2 ≤ f (flatIccCoord a b (γ₁ s)) ^ 2 :=
      pow_le_pow_left₀ hc0.le hfc 2
    nlinarith [sq_nonneg ‖mfderiv 𝓘(ℝ) (𝓡 m) γ₂ s (1 : ℝ)‖]
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hle_sq

private lemma contMDiffOn_flatIccClamp_affine
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b) :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) 1
      (fun s : ℝ ↦ flatIccClamp (a := a) (b := b) ((1 - s) * t₀ + s * t₁)) (Icc 0 1) := by
  let ℓ : ℝ → ℝ := fun s ↦ (1 - s) * t₀ + s * t₁
  have hℓ_mem : ∀ s ∈ Icc (0 : ℝ) 1, ℓ s ∈ Icc a b := fun s hs ↦
    ⟨by nlinarith [hs.1, hs.2, ht₀.1, ht₁.1], by nlinarith [hs.1, hs.2, ht₀.2, ht₁.2]⟩
  have hcont : Continuous (fun s : ℝ ↦ flatIccClamp (a := a) (b := b) (ℓ s)) :=
    continuous_flatIccClamp.comp (by fun_prop)
  intro s₀ hs₀
  refine contMDiffWithinAt_iff.mpr ⟨hcont.continuousWithinAt, ?_⟩
  let x₀ := flatIccClamp (a := a) (b := b) (ℓ s₀)
  have hx₀_coord : flatIccCoord a b x₀ = ℓ s₀ := flatIccCoord_flatIccClamp (hℓ_mem s₀ hs₀)
  by_cases hlt : ℓ s₀ < b
  · have hopen : IsOpen {s : ℝ | ℓ s < b} := isOpen_lt (by fun_prop) continuous_const
    have hev : (extChartAt (𝓡∂ 1) x₀ ∘ (fun s ↦ flatIccClamp (a := a) (b := b) (ℓ s)) ∘
          (extChartAt 𝓘(ℝ) s₀).symm) =ᶠ[𝓝[Icc 0 1] s₀]
        fun s : ℝ ↦ (ℓ s - a) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hlt), self_mem_nhdsWithin] with s _ hs_I
      simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, id_eq, WithMetric.extChartAt_apply]
      rw [TauCeti.extChartAt_Icc_apply]
      have hx₀_lt : (x₀.ofWithMetric : ℝ) < b := by
        rw [← flatIccCoord_def, hx₀_coord]; exact hlt
      have hs_val : ((flatIccClamp (a := a) (b := b) (ℓ s)).ofWithMetric : ℝ) = ℓ s := by
        simpa only [flatIccCoord_def] using flatIccCoord_flatIccClamp (hℓ_mem s hs_I)
      simp only [hx₀_lt, ↓reduceIte, hs_val]
      ext i; rw [Subsingleton.elim i 0]; simp
    have hsm : ContDiffWithinAt ℝ 1
        (fun s : ℝ ↦ (ℓ s - a) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (Icc 0 1) s₀ :=
      (((contDiff_const.sub contDiff_id).mul contDiff_const |>.add
        (contDiff_id.mul contDiff_const)).sub contDiff_const).smul contDiff_const
        |>.contDiffWithinAt
    have hsub : (extChartAt 𝓘(ℝ) s₀).symm ⁻¹' Icc 0 1 ∩ range 𝓘(ℝ) = Icc 0 1 := by simp
    rw [hsub]
    exact hsm.congr_of_eventuallyEq hev (by
      have := hev.self_of_nhdsWithin hs₀
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        Function.comp_apply, id_eq] using this)
  · have hEq : ℓ s₀ = b := le_antisymm (hℓ_mem s₀ hs₀).2 (not_lt.mp hlt)
    have hopen : IsOpen {s : ℝ | a < ℓ s} := isOpen_lt continuous_const (by fun_prop)
    have ha_lt : a < ℓ s₀ := hEq ▸ hab.out
    have hev : (extChartAt (𝓡∂ 1) x₀ ∘ (fun s ↦ flatIccClamp (a := a) (b := b) (ℓ s)) ∘
          (extChartAt 𝓘(ℝ) s₀).symm) =ᶠ[𝓝[Icc 0 1] s₀]
        fun s : ℝ ↦ (b - ℓ s) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ha_lt), self_mem_nhdsWithin] with s _ hs_I
      simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, id_eq, WithMetric.extChartAt_apply]
      rw [TauCeti.extChartAt_Icc_apply]
      have hx₀_notlt : ¬ (x₀.ofWithMetric : ℝ) < b := by
        rw [← flatIccCoord_def, hx₀_coord]; exact hlt
      have hs_val : ((flatIccClamp (a := a) (b := b) (ℓ s)).ofWithMetric : ℝ) = ℓ s := by
        simpa only [flatIccCoord_def] using flatIccCoord_flatIccClamp (hℓ_mem s hs_I)
      simp only [hx₀_notlt, ↓reduceIte, hs_val]
      ext i; rw [Subsingleton.elim i 0]; simp
    have hsm : ContDiffWithinAt ℝ 1
        (fun s : ℝ ↦ (b - ℓ s) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (Icc 0 1) s₀ :=
      (contDiff_const.sub (((contDiff_const.sub contDiff_id).mul contDiff_const).add
        (contDiff_id.mul contDiff_const))).smul contDiff_const |>.contDiffWithinAt
    have hsub : (extChartAt 𝓘(ℝ) s₀).symm ⁻¹' Icc 0 1 ∩ range 𝓘(ℝ) = Icc 0 1 := by simp
    rw [hsub]
    exact hsm.congr_of_eventuallyEq hev (by
      have := hev.self_of_nhdsWithin hs₀
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        Function.comp_apply, id_eq] using this)

/-- Sharp Pythagorean upper bound for the intrinsic Riemannian distance on `[a, b] ×_f S^m`
(`1 ≤ m`): if `f(t) ≤ M_f` on `[a, b]`, then
`d(p, q) ≤ √((t(p) - t(q))² + (M_f · arccos ⟪y(p), y(q)⟫)²)`. -/
theorem riemannianEDist_warpedIntervalSphere_le (hm : 1 ≤ m) {M_f : ℝ}
    (hM : ∀ t ∈ Icc a b, f t ≤ M_f)
    (p q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :
    riemannianEDist ((𝓡∂ 1).prod (𝓡 m)) p q ≤
      ENNReal.ofReal (Real.sqrt
        ((flatIccCoord a b p.ofWithMetric.1 - flatIccCoord a b q.ofWithMetric.1) ^ 2 +
          (M_f * Real.arccos (inner ℝ (p.ofWithMetric.2 : EuclideanSpace ℝ (Fin (m + 1)))
            (q.ofWithMetric.2 : EuclideanSpace ℝ (Fin (m + 1))))) ^ 2)) := by
  let t₀ : ℝ := flatIccCoord a b p.ofWithMetric.1
  let t₁ : ℝ := flatIccCoord a b q.ofWithMetric.1
  have ht₀ : t₀ ∈ Icc a b := by
    rw [show t₀ = flatIccCoord a b p.ofWithMetric.1 from rfl, flatIccCoord_def]
    exact p.ofWithMetric.1.ofWithMetric.property
  have ht₁ : t₁ ∈ Icc a b := by
    rw [show t₁ = flatIccCoord a b q.ofWithMetric.1 from rfl, flatIccCoord_def]
    exact q.ofWithMetric.1.ofWithMetric.property
  let θ : ℝ := Real.arccos (inner ℝ (p.ofWithMetric.2 : EuclideanSpace ℝ (Fin (m + 1)))
    (q.ofWithMetric.2 : EuclideanSpace ℝ (Fin (m + 1))))
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  obtain ⟨u, hu, hgc⟩ := exists_sphereGreatCircle_connecting hm p.ofWithMetric.2 q.ofWithMetric.2
  let γ₁ : ℝ → WithMetric (flatIccMetric a b) :=
    fun s ↦ flatIccClamp (a := a) (b := b) ((1 - s) * t₀ + s * t₁)
  let γ₂ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    fun s ↦ TauCeti.sphereGreatCircle p.ofWithMetric.2 u hu (θ * s)
  let γ : ℝ → WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) :=
    fun s ↦ WithMetric.toWithMetric _ (γ₁ s, γ₂ s)
  have hγ₁ : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) 1 γ₁ (Icc 0 1) := contMDiffOn_flatIccClamp_affine ht₀ ht₁
  have hγ₂ : ContMDiff 𝓘(ℝ) (𝓡 m) 1 γ₂ :=
    ((TauCeti.contMDiff_sphereGreatCircle p.ofWithMetric.2 u hu).of_le le_top).comp
      ((contDiff_const.mul contDiff_id).contMDiff)
  have hγ : ContMDiffOn 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) 1 γ (Icc 0 1) :=
    WithMetric.contMDiff_toWithMetric.comp_contMDiffOn (hγ₁.prodMk hγ₂.contMDiffOn)
  have hγ0 : γ 0 = p := by
    apply WithMetric.ext; apply Prod.ext
    · simp only [γ, γ₁, sub_zero, one_mul, zero_mul, add_zero, t₀, flatIccClamp_flatIccCoord]
    · simp only [γ, γ₂, mul_zero, TauCeti.sphereGreatCircle_zero]
  have hγ1 : γ 1 = q := by
    apply WithMetric.ext; apply Prod.ext
    · simp only [γ, γ₁, sub_self, zero_mul, one_mul, zero_add, t₁, flatIccClamp_flatIccCoord]
    · simpa only [γ, γ₂, mul_one, θ] using hgc
  refine (riemannianEDist_le_pathELength hγ hγ0 hγ1 zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  calc ∫⁻ s in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) γ s (1 : ℝ)‖ₑ
      ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt ((t₀ - t₁) ^ 2 + (M_f * θ) ^ 2)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hγs : MDifferentiableAt 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) γ s :=
          (hγ.contMDiffAt (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt one_ne_zero
        have hγ₁s : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) γ₁ s :=
          (hγ₁.contMDiffAt (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt one_ne_zero
        have hn1 : ‖mfderiv 𝓘(ℝ) (𝓡∂ 1) γ₁ s (1 : ℝ)‖ = |t₁ - t₀| := by
          rw [norm_mfderiv_flatIcc_curve_eq_abs_deriv hγ₁s]
          have hev_coord : (flatIccCoord a b ∘ γ₁) =ᶠ[𝓝 s] fun r ↦ (1 - r) * t₀ + r * t₁ := by
            filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
            exact flatIccCoord_flatIccClamp
              ⟨by nlinarith [hr.1, hr.2, ht₀.1, ht₁.1], by nlinarith [hr.1, hr.2, ht₀.2, ht₁.2]⟩
          have hd_lin : HasDerivAt (fun r : ℝ ↦ (1 - r) * t₀ + r * t₁) (t₁ - t₀) s := by
            have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r) * t₀) (-t₀) s := by
              simpa using ((hasDerivAt_id s).const_sub 1).mul_const t₀
            have h2 : HasDerivAt (fun r : ℝ ↦ r * t₁) t₁ s := by
              simpa using (hasDerivAt_id s).mul_const t₁
            have h3 : HasDerivAt (fun r : ℝ ↦ (1 - r) * t₀ + r * t₁) (-t₀ + t₁) s := h1.add h2
            rwa [neg_add_eq_sub] at h3
          rw [(hd_lin.congr_of_eventuallyEq hev_coord).deriv]
        have hn2 : ‖mfderiv 𝓘(ℝ) (𝓡 m) γ₂ s (1 : ℝ)‖ = θ :=
          norm_mfderiv_sphereGreatCircle_mul p.ofWithMetric.2 u hu hθ0 s
        have hsq := norm_sq_warpedIntervalSphere_eq (γ s)
          (mfderiv 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) γ s (1 : ℝ))
        rw [warpedTangentEquiv_mfderiv_curve hγs] at hsq
        have h1_eq : (fun t ↦ (γ t).ofWithMetric.1) = γ₁ := rfl
        have h2_eq : (fun t ↦ (γ t).ofWithMetric.2) = γ₂ := rfl
        rw [h1_eq, h2_eq, hn1, hn2, sq_abs] at hsq
        have hft_mem : flatIccCoord a b (γ s).ofWithMetric.1 ∈ Icc a b := by
          rw [flatIccCoord_def]; exact (γ s).ofWithMetric.1.ofWithMetric.property
        have hf_le : f (flatIccCoord a b (γ s).ofWithMetric.1) ^ 2 ≤ M_f ^ 2 :=
          pow_le_pow_left₀ (hf_pos _ hft_mem).le (hM _ hft_mem) 2
        have hbound_sq : ‖mfderiv 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m)) γ s (1 : ℝ)‖ ^ 2 ≤
            (t₀ - t₁) ^ 2 + (M_f * θ) ^ 2 := by
          rw [hsq, mul_pow]
          nlinarith [sq_nonneg θ]
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hbound_sq
    _ = ENNReal.ofReal (Real.sqrt ((t₀ - t₁) ^ 2 + (M_f * θ) ^ 2)) := by simp

/-- Uniform pairwise upper bound on `[a, b] ×_f S^m` (`1 ≤ m`):
if `0 ≤ M_f` and `f(t) ≤ M_f` on `[a, b]`, then
`d(p, q) ≤ √((b - a)² + (π M_f)²)`. -/
theorem riemannianEDist_warpedIntervalSphere_toReal_le_sqrt (hm : 1 ≤ m) {M_f : ℝ} (hM0 : 0 ≤ M_f)
    (hM : ∀ t ∈ Icc a b, f t ≤ M_f)
    (p q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :
    (riemannianEDist ((𝓡∂ 1).prod (𝓡 m)) p q).toReal ≤
      Real.sqrt ((b - a) ^ 2 + (Real.pi * M_f) ^ 2) := by
  have h1 := riemannianEDist_warpedIntervalSphere_le hm hM p q
  have h2 : Real.sqrt ((flatIccCoord a b p.ofWithMetric.1 - flatIccCoord a b q.ofWithMetric.1) ^ 2 +
      (M_f * Real.arccos (inner ℝ (p.ofWithMetric.2 : EuclideanSpace ℝ (Fin (m + 1)))
        (q.ofWithMetric.2 : EuclideanSpace ℝ (Fin (m + 1))))) ^ 2) ≤
      Real.sqrt ((b - a) ^ 2 + (Real.pi * M_f) ^ 2) := by
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · have hp := p.ofWithMetric.1.ofWithMetric.property
      have hq := q.ofWithMetric.1.ofWithMetric.property
      have habs :
          |flatIccCoord a b p.ofWithMetric.1 - flatIccCoord a b q.ofWithMetric.1| ≤ b - a := by
        rw [flatIccCoord_def, flatIccCoord_def]
        exact abs_le.mpr ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    · have hprod : M_f * Real.arccos (inner ℝ (p.ofWithMetric.2 : EuclideanSpace ℝ (Fin (m + 1)))
          (q.ofWithMetric.2 : EuclideanSpace ℝ (Fin (m + 1)))) ≤ Real.pi * M_f := by
        rw [mul_comm Real.pi M_f]
        exact mul_le_mul_of_nonneg_left (Real.arccos_le_pi _) hM0
      exact pow_le_pow_left₀ (mul_nonneg hM0 (Real.arccos_nonneg _)) hprod 2
  have h3 := h1.trans (ENNReal.ofReal_le_ofReal h2)
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h4

/-- The intrinsic Riemannian diameter of `[a, b] ×_f S^m` (`1 ≤ m`) is finite. -/
theorem iSup_riemannianEDist_warpedIntervalSphere_ne_top (hm : 1 ≤ m) :
    (⨆ (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
       (q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)),
       riemannianEDist ((𝓡∂ 1).prod (𝓡 m)) p q) ≠ ⊤ := by
  obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.out.le)
    hf_smooth.continuous.continuousOn
  have hM0 : 0 ≤ f tm := (hf_pos tm htm).le
  refine ne_top_of_le_ne_top
    (b := ENNReal.ofReal (Real.sqrt ((b - a) ^ 2 + (Real.pi * f tm) ^ 2)))
    ENNReal.ofReal_ne_top (iSup₂_le fun p q ↦ ?_)
  have h := riemannianEDist_warpedIntervalSphere_toReal_le_sqrt hm hM0
    (fun t ht ↦ hmax ht) p q
  have _ : ConnectedSpace (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :=
    connectedSpace_warpedIntervalSphere hm
  rw [← ENNReal.ofReal_toReal (riemannianEDist_ne_top _ p q)]
  exact ENNReal.ofReal_le_ofReal h

/-- Intrinsic diameter upper bound on `[a, b] ×_f S^m` (`1 ≤ m`):
if `0 ≤ M_f` and `f(t) ≤ M_f` on `[a, b]`, then
`diam([a, b] ×_f S^m) ≤ √((b - a)² + (π M_f)²)`. -/
theorem iSup_riemannianEDist_warpedIntervalSphere_toReal_le (hm : 1 ≤ m) {M_f : ℝ} (hM0 : 0 ≤ M_f)
    (hM : ∀ t ∈ Icc a b, f t ≤ M_f) :
    (⨆ (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
       (q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)),
       riemannianEDist ((𝓡∂ 1).prod (𝓡 m)) p q).toReal ≤
      Real.sqrt ((b - a) ^ 2 + (Real.pi * M_f) ^ 2) := by
  have _ : ConnectedSpace (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :=
    connectedSpace_warpedIntervalSphere hm
  have hle : (⨆ (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
      (q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)),
      riemannianEDist ((𝓡∂ 1).prod (𝓡 m)) p q) ≤
      ENNReal.ofReal (Real.sqrt ((b - a) ^ 2 + (Real.pi * M_f) ^ 2)) := by
    refine iSup₂_le fun p q ↦ ?_
    rw [← ENNReal.ofReal_toReal (riemannianEDist_ne_top _ p q)]
    exact ENNReal.ofReal_le_ofReal
      (riemannianEDist_warpedIntervalSphere_toReal_le_sqrt hm hM0 hM p q)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h

/-- Sharp Pythagorean diameter lower bound on `[a, b] ×_f S^m` (`1 ≤ m`):
if `0 < c ≤ f(t)` on `[a, b]`, then
`√((b - a)² + (c π)²) ≤ diam([a, b] ×_f S^m)`. -/
theorem sqrt_le_iSup_riemannianEDist_warpedIntervalSphere_toReal (hm : 1 ≤ m) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ t ∈ Icc a b, c ≤ f t) :
    Real.sqrt ((b - a) ^ 2 + (c * Real.pi) ^ 2) ≤
      (⨆ (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
         (q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)),
         riemannianEDist ((𝓡∂ 1).prod (𝓡 m)) p q).toReal := by
  let y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  let y₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨-(y₀ : EuclideanSpace ℝ (Fin (m + 1))), by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp y₀.property⟩
  let p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) :=
    WithMetric.toWithMetric _ (WithMetric.toWithMetric (flatIccMetric a b) ⊥, y₀)
  let q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) :=
    WithMetric.toWithMetric _ (WithMetric.toWithMetric (flatIccMetric a b) ⊤, y₁)
  have hp_coord : flatIccCoord a b p.ofWithMetric.1 = a := by simp [p, flatIccCoord_def]
  have hq_coord : flatIccCoord a b q.ofWithMetric.1 = b := by simp [q, flatIccCoord_def]
  have hinner : inner ℝ (p.ofWithMetric.2 : EuclideanSpace ℝ (Fin (m + 1)))
      (q.ofWithMetric.2 : EuclideanSpace ℝ (Fin (m + 1))) = -1 := by
    change inner ℝ (y₀ : EuclideanSpace ℝ (Fin (m + 1)))
      (-(y₀ : EuclideanSpace ℝ (Fin (m + 1)))) = -1
    rw [inner_neg_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp y₀.property,
        one_pow]
  have hpyth := pythagorean_le_riemannianEDist_warpedIntervalSphere hc0 hc p q
  rw [hp_coord, hq_coord, hinner, Real.arccos_neg_one, show (a - b) ^ 2 = (b - a) ^ 2 by ring]
    at hpyth
  have hsup : riemannianEDist ((𝓡∂ 1).prod (𝓡 m)) p q ≤
      ⨆ (p' : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
        (q' : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)),
        riemannianEDist ((𝓡∂ 1).prod (𝓡 m)) p' q' :=
    le_iSup₂_of_le p q le_rfl
  have h := ENNReal.toReal_mono (iSup_riemannianEDist_warpedIntervalSphere_ne_top hm)
    (hpyth.trans hsup)
  rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h

/-- Strict intrinsic diameter lower bound on `[a, b] ×_f S^m` (`1 ≤ m`):
`b - a < diam([a, b] ×_f S^m)`. -/
theorem sub_lt_iSup_riemannianEDist_warpedIntervalSphere_toReal (hm : 1 ≤ m) :
    b - a <
      (⨆ (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
         (q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)),
         riemannianEDist ((𝓡∂ 1).prod (𝓡 m)) p q).toReal := by
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.out.le)
    hf_smooth.continuous.continuousOn
  have hc0 : 0 < f tm := hf_pos tm htm
  have hlt : b - a < Real.sqrt ((b - a) ^ 2 + (f tm * Real.pi) ^ 2) := by
    have hpos : 0 < (f tm * Real.pi) ^ 2 := sq_pos_of_pos (mul_pos hc0 Real.pi_pos)
    have hsq : (b - a) ^ 2 < (b - a) ^ 2 + (f tm * Real.pi) ^ 2 := lt_add_of_pos_right _ hpos
    conv_lhs => rw [← Real.sqrt_sq (sub_pos.mpr hab.out).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  exact hlt.trans_le
    (sqrt_le_iSup_riemannianEDist_warpedIntervalSphere_toReal hm hc0 (fun t ht ↦ hmin ht))

end DistanceAndDiameter

/-! ### Section 3: Radial Slice Integrals and Volumes on `[a, b] ×_f S^m` -/

section SliceVolume

variable {a b : ℝ} [hab : Fact (a < b)] {m : ℕ} {f : ℝ → ℝ}
  {hf_smooth : ContDiff ℝ ∞ f} {hf_pos : ∀ t ∈ Icc a b, 0 < f t}

/-- Integration of a continuous radial function `u(x, y) = g (flatIccCoord a b x)` over a radial
slice `{q | flatIccCoord a b q.ofWithMetric.1 ∈ [c, d]}` (`[c, d] ⊆ [a, b]`):
`∫_{t ∈ [c, d]} g(t) dV = Vol(S^m) * ∫_c^d g(t) f(t)^m dt`. -/
theorem integral_radial_warpedIntervalSphere_indicator {c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ p in {q : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) |
          flatIccCoord a b q.ofWithMetric.1 ∈ Icc c d},
        g (flatIccCoord a b p.ofWithMetric.1)
        ∂(TauCeti.riemannianVolume ((𝓡∂ 1).prod (𝓡 m))
          (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)))) =
      (TauCeti.riemannianVolume (𝓡 m)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) univ).toReal *
        ∫ t in c..d, g t * f t ^ m := by
  let M := WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)
  let S : Set M := {q : M | flatIccCoord a b q.ofWithMetric.1 ∈ Icc c d}
  let A : Set (WithMetric (flatIccMetric a b)) := flatIccCoord a b ⁻¹' Icc c d
  have hmeas_coord : Measurable (flatIccCoord a b) :=
    (contMDiff_flatIccCoord (a := a) (b := b) (k := 1)).continuous.measurable
  have hA_meas : MeasurableSet A := measurableSet_Icc.preimage hmeas_coord
  have hS_meas : MeasurableSet S :=
    hA_meas.preimage (continuous_fst.comp WithMetric.continuous_ofWithMetric).measurable
  have hemb : MeasurableEmbedding (WithMetric.ofWithMetric :
      M → WithMetric (flatIccMetric a b) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
    simpa only [WithMetric.coe_homeomorph] using
      (WithMetric.homeomorph
        (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)).measurableEmbedding
  have hφ_cont : Continuous (f ∘ flatIccCoord a b) :=
    hf_smooth.continuous.comp (contMDiff_flatIccCoord (a := a) (b := b) (k := ∞)).continuous
  have hφ_pos : ∀ x : WithMetric (flatIccMetric a b), 0 < f (flatIccCoord a b x) := fun x ↦ by
    rw [flatIccCoord_def]; exact hf_pos _ x.ofWithMetric.property
  let μI : Measure (WithMetric (flatIccMetric a b)) :=
    (TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric a b))).withDensity
      (fun x ↦ ENNReal.ofReal (f (flatIccCoord a b x) ^ m))
  have hfin_w : IsFiniteMeasure μI := by
    obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMaxOn
      ⟨WithMetric.toWithMetric (flatIccMetric a b) ⊥, mem_univ _⟩
      (hφ_cont.pow m).continuousOn
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    refine (setLIntegral_mono_ae' MeasurableSet.univ (Eventually.of_forall fun x _ ↦
      ENNReal.ofReal_le_ofReal (hxm (mem_univ x)))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let F : WithMetric (flatIccMetric a b) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ :=
    (A ×ˢ univ).indicator (fun q ↦ g (flatIccCoord a b q.1))
  have hF_meas : AEStronglyMeasurable F
      (Measure.map WithMetric.ofWithMetric (TauCeti.riemannianVolume ((𝓡∂ 1).prod (𝓡 m)) M)) :=
    ((hg.comp ((contMDiff_flatIccCoord (a := a) (b := b) (k := ∞)).continuous.comp
      continuous_fst)).aestronglyMeasurable).indicator (hA_meas.prod MeasurableSet.univ)
  have hrew : (∫ p in S, g (flatIccCoord a b p.ofWithMetric.1)
        ∂(TauCeti.riemannianVolume ((𝓡∂ 1).prod (𝓡 m)) M)) =
      ∫ q, F q ∂(Measure.map WithMetric.ofWithMetric
        (TauCeti.riemannianVolume ((𝓡∂ 1).prod (𝓡 m)) M)) := by
    rw [← integral_indicator hS_meas, integral_map hemb.measurable.aemeasurable hF_meas]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    have hmem : p ∈ S ↔ p.ofWithMetric ∈ A ×ˢ univ := by simp [S, A]
    dsimp only [F]
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hmem.mp hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hmem.mpr hp)]
  rw [hrew, map_ofWithMetric_riemannianVolume_warpedIntervalSphere]
  have hF_int : Integrable F (μI.prod (TauCeti.riemannianVolume (𝓡 m)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))) :=
    ((hg.comp ((contMDiff_flatIccCoord (a := a) (b := b) (k := ∞)).continuous.comp
      continuous_fst)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator (hA_meas.prod MeasurableSet.univ)
  rw [integral_prod _ hF_int]
  have hinner_int : ∀ x : WithMetric (flatIccMetric a b),
      (∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, F (x, y)
          ∂(TauCeti.riemannianVolume (𝓡 m)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))) =
        (TauCeti.riemannianVolume (𝓡 m)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) univ).toReal *
          A.indicator (fun x' ↦ g (flatIccCoord a b x')) x := fun x ↦ by
    by_cases hx : x ∈ A
    · simp [F, hx, integral_const, smul_eq_mul, Measure.real_def]
    · simp [F, hx]
  simp_rw [hinner_int]
  rw [integral_const_mul]
  congr 1
  have hmeas_w : Measurable (fun x : WithMetric (flatIccMetric a b) ↦
      ENNReal.ofReal (f (flatIccCoord a b x) ^ m)) :=
    ENNReal.continuous_ofReal.measurable.comp (hφ_cont.pow m).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_w
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hfun : (fun x : WithMetric (flatIccMetric a b) ↦
        (ENNReal.ofReal (f (flatIccCoord a b x) ^ m)).toReal •
          A.indicator (fun x' ↦ g (flatIccCoord a b x')) x) =
      fun x ↦ (Icc c d).indicator (fun t ↦ g t * f t ^ m) (flatIccCoord a b x) := funext fun x ↦ by
    by_cases hx : x ∈ A
    · have hx' : flatIccCoord a b x ∈ Icc c d := hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', smul_eq_mul,
        ENNReal.toReal_ofReal (pow_nonneg (hφ_pos x).le m), mul_comm]
    · have hx' : flatIccCoord a b x ∉ Icc c d := hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx', smul_zero]
  rw [hfun]
  have hmeas_ind : AEStronglyMeasurable
      (fun x : WithMetric (flatIccMetric a b) ↦
        (Icc c d).indicator (fun t ↦ g t * f t ^ m) (flatIccCoord a b x))
      (TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric a b))) := by
    have hcont_gf : Continuous (fun t : ℝ ↦ g t * f t ^ m) := hg.mul (hf_smooth.continuous.pow m)
    exact ((hcont_gf.comp
        (contMDiff_flatIccCoord (k := 1)).continuous).aestronglyMeasurable.indicator hA_meas).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_apply]
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx,
            Set.indicator_of_mem (show flatIccCoord a b x ∈ Icc c d from hx)]
          rfl
        · rw [Set.indicator_of_notMem hx,
            Set.indicator_of_notMem (show flatIccCoord a b x ∉ Icc c d from hx)])
  rw [integral_flatIcc_eq_intervalIntegral hmeas_ind, intervalIntegral.integral_of_le hab.out.le,
    intervalIntegral.integral_of_le hcd, setIntegral_congr_set Ioc_ae_eq_Icc,
    setIntegral_congr_set Ioc_ae_eq_Icc]
  have hcongr : EqOn (fun t : ℝ ↦ (Icc c d).indicator (fun s ↦ g s * f s ^ m)
        (flatIccCoord a b (flatIccClamp (a := a) (b := b) t)))
      ((Icc c d).indicator (fun s ↦ g s * f s ^ m)) (Icc a b) := fun t ht ↦ by
    dsimp only
    rw [flatIccCoord_flatIccClamp ht]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr,
    setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr (Icc_subset_Icc hac hdb)]

/-- Exact Riemannian volume of a radial slice `{q | flatIccCoord a b q.ofWithMetric.1 ∈ [c, d]}`
in `[a, b] ×_f S^m` (`[c, d] ⊆ [a, b]`):
`Vol({t ∈ [c, d]}) = Vol(S^m) * ∫_c^d f(t)^m dt`. -/
theorem volume_warpedIntervalSphere_slice {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (TauCeti.riemannianVolume ((𝓡∂ 1).prod (𝓡 m))
        (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
        {q | flatIccCoord a b q.ofWithMetric.1 ∈ Icc c d}).toReal =
      (TauCeti.riemannianVolume (𝓡 m)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) univ).toReal *
        ∫ t in c..d, f t ^ m := by
  have h := integral_radial_warpedIntervalSphere_indicator (a := a) (b := b) (m := m) (f := f)
    (hf_smooth := hf_smooth) (hf_pos := hf_pos) hac hcd hdb (g := fun _ ↦ (1 : ℝ)) continuous_const
  simpa only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, one_mul] using h

end SliceVolume

/-! ### Section 4: Boundary Second Fundamental Form and Convexity Criterion -/

section BoundaryConvexity

private lemma inner_leviCivitaConnection_warpedProd_vertical_horizontal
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
    {φ : M → ℝ} (hg : ∀ q v w, g.inner q v w =
      inner ℝ (tangentSpaceProdEquiv q v).1 (tangentSpaceProdEquiv q w).1 +
        φ q.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv q v).2 (tangentSpaceProdEquiv q w).2)
    (p : WithMetric g) (hφ : MDifferentiableAt I 𝓘(ℝ) φ p.ofWithMetric.1)
    (V : Π y : N, TangentSpace J y)
    (hV : MDifferentiableAt J J.tangent (T% V) p.ofWithMetric.2)
    (w : TangentSpace J p.ofWithMetric.2) (ν : TangentSpace I p.ofWithMetric.1)
    (W : Π q : WithMetric g, TangentSpace (I.prod J) q)
    (hW : ∀ q : WithMetric g,
      mfderiv (I.prod J) (I.prod J) (WithMetric.ofWithMetric : WithMetric g → M × N) q (W q) =
        (tangentSpaceProdEquiv (I := I) (J := J) q.ofWithMetric).symm (0, V q.ofWithMetric.2))
    (vw vν : TangentSpace (I.prod J) p)
    (hvw : mfderiv (I.prod J) (I.prod J) (WithMetric.ofWithMetric : WithMetric g → M × N) p vw =
      (tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric).symm (0, w))
    (hvν : mfderiv (I.prod J) (I.prod J) (WithMetric.ofWithMetric : WithMetric g → M × N) p vν =
      (tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric).symm (ν, 0)) :
    inner ℝ (leviCivitaConnection (I.prod J) (WithMetric g) W p vw) vν =
      -(φ p.ofWithMetric.1 * inner ℝ w (V p.ofWithMetric.2)) *
        inner ℝ (mgradient I φ p.ofWithMetric.1) ν := by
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
  have hiso : TauCeti.IsLocalRiemannianIsometry (I.prod J) (I.prod J)
      (WithMetric.ofWithMetric : WithMetric g → M × N) :=
    ⟨WithMetric.contMDiff_ofWithMetric, fun q ↦ by
        rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
      fun q a b ↦ (WithMetric.inner_def q a b).symm⟩
  have hwarp : IsWarpedProduct I J N φ := ⟨hg⟩
  have h0_md : MDifferentiableAt I I.tangent
      (T% (0 : Π x : M, TangentSpace I x)) p.ofWithMetric.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace I)).mdifferentiableAt one_ne_zero
  have hprod_md : MDifferentiableAt (I.prod J) (I.prod J).tangent
      (T% (prodVectorField (0 : Π x : M, TangentSpace I x) V)) p.ofWithMetric :=
    mdifferentiableAt_prodVectorField h0_md hV
  have hpull : mpullback (I.prod J) (I.prod J) (WithMetric.ofWithMetric : WithMetric g → M × N)
      (prodVectorField (0 : Π x : M, TangentSpace I x) V) = W := by
    funext q
    rw [hiso.mpullback_apply_eq_iff, hW q]
    apply (tangentSpaceProdEquiv q.ofWithMetric).injective
    rw [tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have hlc := hiso.mfderiv_leviCivitaConnection_mpullback hprod_md vw
  rw [hpull] at hlc
  have hwp := hwarp.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hφ h0_md hV
    ((tangentSpaceProdEquiv (I := I) (J := J) p.ofWithMetric).symm (0, w))
  rw [ContinuousLinearEquiv.apply_symm_apply] at hwp
  have h0lc : leviCivitaConnection I M (0 : Π x : M, TangentSpace I x) p.ofWithMetric.1 0 = 0 := by
    simp
  rw [h0lc, zero_sub] at hwp
  rw [← hiso.inner_mfderiv p _ vν, hlc, hvw, hvν, hwarp.inner_eq, hwp,
    ContinuousLinearEquiv.apply_symm_apply]
  simp only [inner_zero_right, mul_zero, add_zero, inner_neg_left, inner_smul_left,
    RCLike.conj_to_real, neg_mul]

variable {a b : ℝ} [hab : Fact (a < b)] {m : ℕ} {f : ℝ → ℝ}
  {hf_smooth : ContDiff ℝ ∞ f} {hf_pos : ∀ t ∈ Icc a b, 0 < f t}

/-- Vertical lift of a tangent vector field `V` on `S^m` to `[a, b] ×_f S^m`. -/
def warpedVerticalField
    (V : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, TangentSpace (𝓡 m) y)
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :
    TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p :=
  (warpedTangentEquiv p).symm (0, V p.ofWithMetric.2)

theorem warpedTangentEquiv_warpedVerticalField
    (V : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, TangentSpace (𝓡 m) y)
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)) :
    warpedTangentEquiv p (warpedVerticalField (a := a) (b := b) (f := f)
        (hf_smooth := hf_smooth) (hf_pos := hf_pos) V p) =
      (0, V p.ofWithMetric.2) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- The outward unit normal vector to the boundary `{a, b} × S^m` of `[a, b] ×_f S^m`, lifted
horizontally from `unitOutwardNormal` on `WithMetric (flatIccMetric a b)`. -/
def warpedOutwardNormal
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (hx : p.ofWithMetric.1 ∈ (𝓡∂ (0 + 1)).boundary (WithMetric (flatIccMetric a b))) :
    TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p :=
  (warpedTangentEquiv p).symm (unitOutwardNormal (n := 0) hx, 0)

theorem warpedTangentEquiv_warpedOutwardNormal
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (hx : p.ofWithMetric.1 ∈ (𝓡∂ (0 + 1)).boundary (WithMetric (flatIccMetric a b))) :
    warpedTangentEquiv p (warpedOutwardNormal p hx) = (unitOutwardNormal (n := 0) hx, 0) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- `warpedOutwardNormal` has unit Riemannian norm. -/
theorem norm_warpedOutwardNormal
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (hx : p.ofWithMetric.1 ∈ (𝓡∂ (0 + 1)).boundary (WithMetric (flatIccMetric a b))) :
    ‖warpedOutwardNormal p hx‖ = 1 := by
  have hsq : ‖warpedOutwardNormal p hx‖ ^ 2 = 1 := by
    rw [norm_sq_warpedIntervalSphere_eq, warpedTangentEquiv_warpedOutwardNormal]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, norm_unitOutwardNormal, one_pow]
  nlinarith [norm_nonneg (warpedOutwardNormal p hx)]

/-- Every vertical tangent vector on `[a, b] ×_f S^m` is orthogonal to `warpedOutwardNormal`. -/
theorem inner_warpedOutwardNormal_vertical
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (hx : p.ofWithMetric.1 ∈ (𝓡∂ (0 + 1)).boundary (WithMetric (flatIccMetric a b)))
    (w : TangentSpace (𝓡 m) p.ofWithMetric.2) :
    inner ℝ ((warpedTangentEquiv p).symm (0, w)) (warpedOutwardNormal p hx) = 0 := by
  rw [inner_warpedIntervalSphere_eq, warpedTangentEquiv_warpedOutwardNormal,
    ContinuousLinearEquiv.apply_symm_apply]
  simp

/-- Exact Levi-Civita covariant derivative pairing with the outward unit normal at any boundary
point of `[a, b] ×_f S^m`:
`⟪∇_{(0, w)} (0, V), ν_out⟫ = ± (f'(t) / f(t)) ⟪(0, w), (0, V)⟫`
(with `+` at the left boundary `t = a` and `-` at the right boundary `t = b`). -/
theorem inner_leviCivitaConnection_warpedVerticalField_outwardNormal
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (hx : p.ofWithMetric.1 ∈ (𝓡∂ (0 + 1)).boundary (WithMetric (flatIccMetric a b)))
    (V : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, TangentSpace (𝓡 m) y)
    (hV : MDifferentiableAt (𝓡 m) (𝓡 m).tangent (T% V) p.ofWithMetric.2)
    (w : TangentSpace (𝓡 m) p.ofWithMetric.2) :
    inner ℝ (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 m))
          (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
          (warpedVerticalField V) p ((warpedTangentEquiv p).symm (0, w)))
        (warpedOutwardNormal p hx) =
      (if flatIccCoord a b p.ofWithMetric.1 < b then
          deriv f (flatIccCoord a b p.ofWithMetric.1) / f (flatIccCoord a b p.ofWithMetric.1)
        else
          -(deriv f (flatIccCoord a b p.ofWithMetric.1) / f (flatIccCoord a b p.ofWithMetric.1))) *
        inner ℝ ((warpedTangentEquiv p).symm (0, w)) (warpedVerticalField V p) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ TangentSpace (𝓡 m) y) :=
    IsContMDiffRiemannianBundle.of_le le_top
  have hφ_md : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (f ∘ flatIccCoord a b) p.ofWithMetric.1 :=
    (hf_smooth.contMDiff.comp (contMDiff_flatIccCoord (a := a) (b := b) (k := ∞))).mdifferentiableAt
      (by simp)
  have hmain := inner_leviCivitaConnection_warpedProd_vertical_horizontal
    (warpedIntervalSphereMetric a b m f hf_smooth hf_pos)
    (warpedIntervalSphereMetric_inner a b m f hf_smooth hf_pos)
    p hφ_md V hV w (unitOutwardNormal (n := 0) hx)
    (warpedVerticalField V) (fun q ↦ warpedTangentEquiv_symm_apply q 0 (V q.ofWithMetric.2))
    ((warpedTangentEquiv p).symm (0, w)) (warpedOutwardNormal p hx)
    (warpedTangentEquiv_symm_apply p 0 w)
    (warpedTangentEquiv_symm_apply p (unitOutwardNormal (n := 0) hx) 0)
  rw [hmain]
  have hgrad_nu := inner_mgradient_unitOutwardNormal_flatIcc (a := a) (b := b) hx
    ((hf_smooth.differentiable (by simp)) _)
  change -(f (flatIccCoord a b p.ofWithMetric.1) * inner ℝ w (V p.ofWithMetric.2)) *
      inner ℝ (mgradient (𝓡∂ (0 + 1)) (f ∘ flatIccCoord a b) p.ofWithMetric.1)
        (unitOutwardNormal (n := 0) hx) = _
  rw [hgrad_nu, inner_warpedIntervalSphere_eq, ContinuousLinearEquiv.apply_symm_apply,
    warpedTangentEquiv_warpedVerticalField]
  simp only [inner_zero_left, zero_add]
  have hf_ne : f (flatIccCoord a b p.ofWithMetric.1) ≠ 0 := by
    rw [flatIccCoord_def]; exact (hf_pos _ p.ofWithMetric.1.ofWithMetric.property).ne'
  have hmul : (deriv f (flatIccCoord a b p.ofWithMetric.1) /
      f (flatIccCoord a b p.ofWithMetric.1)) * f (flatIccCoord a b p.ofWithMetric.1) ^ 2 =
      deriv f (flatIccCoord a b p.ofWithMetric.1) * f (flatIccCoord a b p.ofWithMetric.1) := by
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ hf_ne]
  by_cases hlt : flatIccCoord a b p.ofWithMetric.1 < b
  · simp only [hlt, ↓reduceIte]
    rw [← mul_assoc, hmul]
    ring
  · simp only [hlt, ↓reduceIte]
    conv_rhs => rw [neg_mul, ← mul_assoc, hmul]
    ring

/-- At the left boundary `{a} × S^m`, the outward normal pairing of `∇_{(0, w)} (0, V)` is
`(f'(a) / f(a)) ⟪(0, w), (0, V)⟫` (so the second fundamental form eigenvalue is `-f'(a) / f(a)`). -/
theorem inner_leviCivitaConnection_warpedVerticalField_left
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (hx : p.ofWithMetric.1 ∈ (𝓡∂ (0 + 1)).boundary (WithMetric (flatIccMetric a b)))
    (hp_a : flatIccCoord a b p.ofWithMetric.1 = a)
    (V : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, TangentSpace (𝓡 m) y)
    (hV : MDifferentiableAt (𝓡 m) (𝓡 m).tangent (T% V) p.ofWithMetric.2)
    (w : TangentSpace (𝓡 m) p.ofWithMetric.2) :
    inner ℝ (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 m))
          (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
          (warpedVerticalField V) p ((warpedTangentEquiv p).symm (0, w)))
        (warpedOutwardNormal p hx) =
      (deriv f a / f a) *
        inner ℝ ((warpedTangentEquiv p).symm (0, w)) (warpedVerticalField V p) := by
  rw [inner_leviCivitaConnection_warpedVerticalField_outwardNormal p hx V hV w, hp_a]
  simp only [hab.out, ↓reduceIte]

/-- At the right boundary `{b} × S^m`, the outward normal pairing of `∇_{(0, w)} (0, V)` is
`-(f'(b) / f(b)) ⟪(0, w), (0, V)⟫` (so the second fundamental form eigenvalue is `f'(b) / f(b)`). -/
theorem inner_leviCivitaConnection_warpedVerticalField_right
    (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
    (hx : p.ofWithMetric.1 ∈ (𝓡∂ (0 + 1)).boundary (WithMetric (flatIccMetric a b)))
    (hp_b : flatIccCoord a b p.ofWithMetric.1 = b)
    (V : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, TangentSpace (𝓡 m) y)
    (hV : MDifferentiableAt (𝓡 m) (𝓡 m).tangent (T% V) p.ofWithMetric.2)
    (w : TangentSpace (𝓡 m) p.ofWithMetric.2) :
    inner ℝ (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 m))
          (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
          (warpedVerticalField V) p ((warpedTangentEquiv p).symm (0, w)))
        (warpedOutwardNormal p hx) =
      -(deriv f b / f b) *
        inner ℝ ((warpedTangentEquiv p).symm (0, w)) (warpedVerticalField V p) := by
  rw [inner_leviCivitaConnection_warpedVerticalField_outwardNormal p hx V hV w, hp_b]
  simp only [lt_irrefl, ↓reduceIte]

/-- Exact boundary convexity criterion on `[a, b] ×_f S^m` (`1 ≤ m`): the boundary second
fundamental form `II(V, V) = -⟪∇_V V, ν_out⟫` is everywhere nonnegative on `{a, b} × S^m` if and
only if `f'(a) ≤ 0` and `f'(b) ≥ 0`. -/
theorem boundary_secondFundamentalForm_nonneg_iff (hm : 1 ≤ m) :
    (∀ (p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
        (hx : p.ofWithMetric.1 ∈ (𝓡∂ (0 + 1)).boundary (WithMetric (flatIccMetric a b)))
        (V : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, TangentSpace (𝓡 m) y),
      MDifferentiableAt (𝓡 m) (𝓡 m).tangent (T% V) p.ofWithMetric.2 →
        0 ≤ -inner ℝ (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 m))
              (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
              (warpedVerticalField V) p (warpedVerticalField V p))
            (warpedOutwardNormal p hx)) ↔
      deriv f a ≤ 0 ∧ 0 ≤ deriv f b := by
  constructor
  · intro hconv
    let y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
      ⟨EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
    let w : TangentSpace (𝓡 m) y₀ := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
    have hw_ne : w ≠ 0 := by
      intro h0
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z ⟨0, hm⟩) h0
      change (1 : ℝ) = 0 at h1
      norm_num at h1
    let V : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, TangentSpace (𝓡 m) y :=
      FiberBundle.extend (EuclideanSpace ℝ (Fin m)) w
    have hV_md : MDifferentiableAt (𝓡 m) (𝓡 m).tangent (T% V) y₀ :=
      FiberBundle.mdifferentiableAt_extend (𝓡 m) (EuclideanSpace ℝ (Fin m)) w
    have hVy₀ : V y₀ = w := FiberBundle.extend_apply_self (EuclideanSpace ℝ (Fin m)) w
    constructor
    · let p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) :=
        WithMetric.toWithMetric _ (WithMetric.toWithMetric (flatIccMetric a b) ⊥, y₀)
      have hx : p.ofWithMetric.1 ∈ (𝓡∂ (0 + 1)).boundary (WithMetric (flatIccMetric a b)) :=
        (mem_boundary_flatIcc_iff _).mpr (Or.inl rfl)
      have hp_a : flatIccCoord a b p.ofWithMetric.1 = a := by simp [p, flatIccCoord_def]
      have hII := hconv p hx V hV_md
      change 0 ≤ -inner ℝ (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 m))
            (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
            (warpedVerticalField V) p ((warpedTangentEquiv p).symm (0, V p.ofWithMetric.2)))
          (warpedOutwardNormal p hx) at hII
      rw [inner_leviCivitaConnection_warpedVerticalField_left p hx hp_a V hV_md,
        show (warpedTangentEquiv p).symm (0, V p.ofWithMetric.2) = warpedVerticalField V p from rfl,
        real_inner_self_eq_norm_sq] at hII
      have hnorm_pos : 0 < ‖warpedVerticalField (a := a) (b := b) (f := f)
          (hf_smooth := hf_smooth) (hf_pos := hf_pos) V p‖ ^ 2 := by
        rw [norm_sq_warpedIntervalSphere_eq, warpedTangentEquiv_warpedVerticalField]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
          hp_a]
        exact mul_pos (sq_pos_of_pos (hf_pos a ⟨le_rfl, hab.out.le⟩))
          (sq_pos_of_pos (norm_pos_iff.mpr (by simpa [p, hVy₀] using hw_ne)))
      have hdiv_nonpos : deriv f a / f a ≤ 0 := by nlinarith
      have hfa_pos : 0 < f a := hf_pos a ⟨le_rfl, hab.out.le⟩
      exact (div_nonpos_iff.mp hdiv_nonpos).elim (fun h ↦ absurd h.2 (not_le.mpr hfa_pos))
        (fun h ↦ h.1)
    · let p : WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos) :=
        WithMetric.toWithMetric _ (WithMetric.toWithMetric (flatIccMetric a b) ⊤, y₀)
      have hx : p.ofWithMetric.1 ∈ (𝓡∂ (0 + 1)).boundary (WithMetric (flatIccMetric a b)) :=
        (mem_boundary_flatIcc_iff _).mpr (Or.inr rfl)
      have hp_b : flatIccCoord a b p.ofWithMetric.1 = b := by simp [p, flatIccCoord_def]
      have hII := hconv p hx V hV_md
      change 0 ≤ -inner ℝ (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 m))
            (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
            (warpedVerticalField V) p ((warpedTangentEquiv p).symm (0, V p.ofWithMetric.2)))
          (warpedOutwardNormal p hx) at hII
      rw [inner_leviCivitaConnection_warpedVerticalField_right p hx hp_b V hV_md,
        show (warpedTangentEquiv p).symm (0, V p.ofWithMetric.2) = warpedVerticalField V p from rfl,
        real_inner_self_eq_norm_sq] at hII
      have hnorm_pos : 0 < ‖warpedVerticalField (a := a) (b := b) (f := f)
          (hf_smooth := hf_smooth) (hf_pos := hf_pos) V p‖ ^ 2 := by
        rw [norm_sq_warpedIntervalSphere_eq, warpedTangentEquiv_warpedVerticalField]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
          hp_b]
        exact mul_pos (sq_pos_of_pos (hf_pos b ⟨hab.out.le, le_rfl⟩))
          (sq_pos_of_pos (norm_pos_iff.mpr (by simpa [p, hVy₀] using hw_ne)))
      have hdiv_nonneg : 0 ≤ deriv f b / f b := by nlinarith
      have hfb_pos : 0 < f b := hf_pos b ⟨hab.out.le, le_rfl⟩
      exact (div_nonneg_iff.mp hdiv_nonneg).elim (fun h ↦ h.1)
        (fun h ↦ absurd h.2 (not_le.mpr hfb_pos))
  · rintro ⟨hfa', hfb'⟩ p hx V hV
    change 0 ≤ -inner ℝ (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 m))
          (WithMetric (warpedIntervalSphereMetric a b m f hf_smooth hf_pos))
          (warpedVerticalField V) p ((warpedTangentEquiv p).symm (0, V p.ofWithMetric.2)))
        (warpedOutwardNormal p hx)
    rcases (mem_boundary_flatIcc_iff _).mp hx with hbot | htop
    · have hp_a : flatIccCoord a b p.ofWithMetric.1 = a := by rw [hbot]; simp [flatIccCoord_def]
      rw [inner_leviCivitaConnection_warpedVerticalField_left p hx hp_a V hV,
        show (warpedTangentEquiv p).symm (0, V p.ofWithMetric.2) = warpedVerticalField V p from rfl,
        real_inner_self_eq_norm_sq, ← neg_mul]
      exact mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hfa'
        (hf_pos a ⟨le_rfl, hab.out.le⟩).le)) (sq_nonneg _)
    · have hp_b : flatIccCoord a b p.ofWithMetric.1 = b := by rw [htop]; simp [flatIccCoord_def]
      rw [inner_leviCivitaConnection_warpedVerticalField_right p hx hp_b V hV,
        show (warpedTangentEquiv p).symm (0, V p.ofWithMetric.2) = warpedVerticalField V p from rfl,
        real_inner_self_eq_norm_sq, neg_mul, neg_neg]
      exact mul_nonneg (div_nonneg hfb' (hf_pos b ⟨hab.out.le, le_rfl⟩).le) (sq_nonneg _)

end BoundaryConvexity

/-- Negative non-tautology witness for boundary convexity: on `[0, 1] ×_{exp} S^1`, the left
boundary `{0} × S^1` has `deriv Real.exp 0 = 1 > 0`, so the boundary is not weakly convex. -/
theorem not_boundary_secondFundamentalForm_nonneg_exp :
    ¬ (∀ (p : WithMetric (warpedIntervalSphereMetric 0 1 1 Real.exp Real.contDiff_exp
          (fun t _ ↦ Real.exp_pos t)))
        (hx : p.ofWithMetric.1 ∈ (𝓡∂ (0 + 1)).boundary (WithMetric (flatIccMetric 0 1)))
        (V : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1, TangentSpace (𝓡 1) y),
        MDifferentiableAt (𝓡 1) (𝓡 1).tangent (T% V) p.ofWithMetric.2 →
        0 ≤ -inner ℝ (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 1))
            (WithMetric (warpedIntervalSphereMetric 0 1 1 Real.exp Real.contDiff_exp
              (fun t _ ↦ Real.exp_pos t)))
            (warpedVerticalField V) p (warpedVerticalField V p))
          (warpedOutwardNormal p hx)) := by
  rw [boundary_secondFundamentalForm_nonneg_iff (a := 0) (b := 1) (m := 1) (f := Real.exp)
    (hf_smooth := Real.contDiff_exp) (hf_pos := fun t _ ↦ Real.exp_pos t) le_rfl]
  simp

end TauCeti.Manifold

end
