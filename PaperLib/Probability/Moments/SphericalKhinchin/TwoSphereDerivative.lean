/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Moments.SphericalKhinchin.ShiftedMoment

import PaperLib.Probability.Moments.SphericalKhinchin.CoordinateByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Two-Vector Spherical Reduction and Dimension-Shifting Derivative Identities

This module establishes two-vector spherical rotational reduction for regularized and exact radial
powers, the dimension-shifting first derivative and fundamental theorem of calculus identities for
the two-sphere shifted moment functional, and the sign of the second derivative of
`shiftedSphereRegMoment` in the convex ($p \ge 2, d \ge 2$) and concave
($1 \le q \le 2, d \ge 3$) regimes.

## Main declarations

* `ProbabilityTheory.integral_two_sphere_regRadialPow_eq`,
  `ProbabilityTheory.integral_two_sphere_rpow_eq`: two-vector rotational reduction expressing
  regularized and exact two-sphere expectations in terms of `shiftedSphereRegMoment` and
  `shiftedSphereMoment`.
* `ProbabilityTheory.iteratedDeriv_two_shiftedSphereRegMoment_nonneg`,
  `ProbabilityTheory.iteratedDeriv_two_shiftedSphereRegMoment_nonpos`: sign of the second
  derivative of `shiftedSphereRegMoment` for $p \ge 2$ ($d \ge 2$) and $1 \le q \le 2$
  ($d \ge 3$).
* `ProbabilityTheory.hasDerivAt_integral_shiftedSphereRegMoment_two_sphere`,
  `ProbabilityTheory.sub_integral_shiftedSphereRegMoment_two_sphere_eq`: dimension-shifting
  derivative and FTC identity for the two-sphere shifted moment functional.

## References

* Jacek Jakimiuk, Colin Tang, Tomasz Tkocz, *Khinchin inequalities for uniforms on spheres with
  a deficit*, arXiv:2506.22040 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Two-Vector Spherical Rotational Reduction -/

section TwoSphereReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_sphere_linearIsometryEquiv {f : sphere (0 : E) 1 → ℝ}
    (hf : Continuous f) (U : E ≃ₗᵢ[ℝ] E) :
    ∫ u : sphere (0 : E) 1, f ⟨U (u : E), by simp⟩ ∂uniformSphereMeasure E =
      ∫ u : sphere (0 : E) 1, f u ∂uniformSphereMeasure E := by
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map U fun x hx ↦ by simpa using hx
  have hg : Measurable g := U.continuous.measurable.subtype_map _
  conv_rhs =>
    rw [← U.map_uniformSphereMeasure, integral_map hg.aemeasurable hf.aestronglyMeasurable]
  rfl

private lemma integral_two_sphere_radial_eq {f : ℝ → ℝ} (hf : Continuous f)
    (hd : 2 ≤ finrank ℝ E) (v : E) (e : sphere (0 : E) 1) (c₁ c₂ : ℝ) :
    ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        f (‖v + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖)
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E =
      ∫ θ : sphere (0 : E) 1, ∫ u : sphere (0 : E) 1,
        f (‖v + Real.sqrt (c₁ ^ 2 + c₂ ^ 2 + 2 * (c₁ * c₂) * ⟪(θ : E), (e : E)⟫) • (u : E)‖)
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let μ := uniformSphereMeasure E
  have hrot_inner : ∀ u : sphere (0 : E) 1,
      (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          f (‖v + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ ∂μ) =
        ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          f (‖‖v‖ • (u : E) + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ ∂μ := by
    intro u
    let R := (Submodule.orthogonal (ℝ ∙ (v - ‖v‖ • (u : E)))).reflection
    have hRv : R v = ‖v‖ • (u : E) := Submodule.reflection_sub (by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg (norm_nonneg v)])
    have h_in : ∀ ξ₁ : sphere (0 : E) 1,
        (∫ ξ₂ : sphere (0 : E) 1, f (‖v + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ) =
          ∫ ξ₂ : sphere (0 : E) 1,
            f (‖‖v‖ • (u : E) + c₁ • R (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ := fun ξ₁ ↦ by
      have hc : Continuous fun ξ₂ : sphere (0 : E) 1 ↦
          f (‖‖v‖ • (u : E) + c₁ • R (ξ₁ : E) + c₂ • (ξ₂ : E)‖) := by fun_prop
      rw [← integral_sphere_linearIsometryEquiv hc R]
      refine integral_congr_ae (ae_of_all _ fun ξ₂ ↦ ?_)
      dsimp only
      have hnorm : ‖‖v‖ • (u : E) + c₁ • R (ξ₁ : E) + c₂ • R (ξ₂ : E)‖ =
          ‖v + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖ := by
        rw [← hRv, ← map_smul, ← map_smul, ← map_add, ← map_add, R.norm_map]
      rw [hnorm]
    simp_rw [h_in]
    have hcont_out : Continuous fun ξ₁ : sphere (0 : E) 1 ↦
        ∫ ξ₂ : sphere (0 : E) 1, f (‖‖v‖ • (u : E) + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ := by
      have h2 : Continuous (fun (ξ₁ ξ₂ : sphere (0 : E) 1) ↦
          f (‖‖v‖ • (u : E) + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖)).uncurry := by fun_prop
      have heq : (fun ξ₁ : sphere (0 : E) 1 ↦
          ∫ ξ₂ : sphere (0 : E) 1, f (‖‖v‖ • (u : E) + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ) =
          fun ξ₁ : sphere (0 : E) 1 ↦
            ∫ ξ₂ in Set.univ, f (‖‖v‖ • (u : E) + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ := by
        ext ξ₁; rw [setIntegral_univ]
      rw [heq]
      exact continuous_parametric_integral_of_continuous h2 isCompact_univ
    have hrot_out := integral_sphere_linearIsometryEquiv hcont_out R
    change (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        f (‖‖v‖ • (u : E) + c₁ • R (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ ∂μ) =
      ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        f (‖‖v‖ • (u : E) + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ ∂μ at hrot_out
    exact hrot_out
  have h1 : (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        f (‖v + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ ∂μ) =
      ∫ u : sphere (0 : E) 1, ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        f (‖‖v‖ • (u : E) + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ ∂μ ∂μ := by
    calc (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          f (‖v + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ ∂μ)
        = ∫ _ : sphere (0 : E) 1, (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
            f (‖v + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ ∂μ) ∂μ := by simp [μ, probReal_univ]
      _ = ∫ u : sphere (0 : E) 1, ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
            f (‖‖v‖ • (u : E) + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ ∂μ ∂μ :=
          integral_congr_ae (ae_of_all _ hrot_inner)
  have hint_uξ₁ : Integrable (fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
      ∫ ξ₂ : sphere (0 : E) 1, f (‖‖v‖ • (q.1 : E) + c₁ • (q.2 : E) + c₂ • (ξ₂ : E)‖) ∂μ)
      (μ.prod μ) := by
    have hc : Continuous (fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        ∫ ξ₂ : sphere (0 : E) 1, f (‖‖v‖ • (q.1 : E) + c₁ • (q.2 : E) + c₂ • (ξ₂ : E)‖) ∂μ) := by
      have h3 : Continuous (fun (q : sphere (0 : E) 1 × sphere (0 : E) 1) (ξ₂ : sphere (0 : E) 1) ↦
          f (‖‖v‖ • (q.1 : E) + c₁ • (q.2 : E) + c₂ • (ξ₂ : E)‖)).uncurry := by fun_prop
      have heq : (fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
          ∫ ξ₂ : sphere (0 : E) 1, f (‖‖v‖ • (q.1 : E) + c₁ • (q.2 : E) + c₂ • (ξ₂ : E)‖) ∂μ) =
          fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
            ∫ ξ₂ in Set.univ, f (‖‖v‖ • (q.1 : E) + c₁ • (q.2 : E) + c₂ • (ξ₂ : E)‖) ∂μ := by
        ext q; rw [setIntegral_univ]
      rw [heq]
      exact continuous_parametric_integral_of_continuous h3 isCompact_univ
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2a : (∫ u : sphere (0 : E) 1, ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        f (‖‖v‖ • (u : E) + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ ∂μ ∂μ) =
      ∫ ξ₁ : sphere (0 : E) 1, ∫ u : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        f (‖‖v‖ • (u : E) + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ ∂μ ∂μ :=
    integral_integral_swap hint_uξ₁
  have h2b : ∀ ξ₁ : sphere (0 : E) 1,
      (∫ u : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          f (‖‖v‖ • (u : E) + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ ∂μ) =
        ∫ ξ₂ : sphere (0 : E) 1, ∫ u : sphere (0 : E) 1,
          f (‖‖v‖ • (u : E) + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ ∂μ := by
    intro ξ₁
    have hint_uξ₂ : Integrable (fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        f (‖‖v‖ • (q.1 : E) + c₁ • (ξ₁ : E) + c₂ • (q.2 : E)‖)) (μ.prod μ) :=
      (by fun_prop : Continuous fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        f (‖‖v‖ • (q.1 : E) + c₁ • (ξ₁ : E) + c₂ • (q.2 : E)‖))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact integral_integral_swap hint_uξ₂
  have h3 : ∀ ξ₁ ξ₂ : sphere (0 : E) 1,
      (∫ u : sphere (0 : E) 1, f (‖‖v‖ • (u : E) + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖) ∂μ) =
        ∫ u : sphere (0 : E) 1,
          f (‖v + ‖c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖ • (u : E)‖) ∂μ := by
    intro ξ₁ ξ₂
    set w := c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)
    have hadd_eq : ∀ u : sphere (0 : E) 1,
        ‖‖v‖ • (u : E) + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖ = ‖w + ‖v‖ • (u : E)‖ := fun u ↦ by
      rw [add_assoc, add_comm (‖v‖ • (u : E)) w]
    simp_rw [hadd_eq]
    let Rw := (Submodule.orthogonal (ℝ ∙ (w - ‖w‖ • (e : E)))).reflection
    have hRw : Rw w = ‖w‖ • (e : E) := Submodule.reflection_sub (by
      rw [norm_smul, norm_eq_of_mem_sphere e, mul_one, Real.norm_of_nonneg (norm_nonneg w)])
    let Rv := (Submodule.orthogonal (ℝ ∙ (v - ‖v‖ • (e : E)))).reflection
    have hRv : Rv v = ‖v‖ • (e : E) := Submodule.reflection_sub (by
      rw [norm_smul, norm_eq_of_mem_sphere e, mul_one, Real.norm_of_nonneg (norm_nonneg v)])
    have h_step_w : (∫ u : sphere (0 : E) 1, f (‖w + ‖v‖ • (u : E)‖) ∂μ) =
        ∫ u : sphere (0 : E) 1, f (‖‖w‖ • (e : E) + ‖v‖ • (u : E)‖) ∂μ := by
      have hc : Continuous fun u : sphere (0 : E) 1 ↦
          f (‖‖w‖ • (e : E) + ‖v‖ • (u : E)‖) := by fun_prop
      rw [← integral_sphere_linearIsometryEquiv hc Rw]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      have hnorm : ‖‖w‖ • (e : E) + ‖v‖ • Rw (u : E)‖ = ‖w + ‖v‖ • (u : E)‖ := by
        rw [← hRw, ← map_smul, ← map_add, Rw.norm_map]
      rw [hnorm]
    have h_step_v : (∫ u : sphere (0 : E) 1, f (‖v + ‖w‖ • (u : E)‖) ∂μ) =
        ∫ u : sphere (0 : E) 1, f (‖‖v‖ • (e : E) + ‖w‖ • (u : E)‖) ∂μ := by
      have hc : Continuous fun u : sphere (0 : E) 1 ↦
          f (‖‖v‖ • (e : E) + ‖w‖ • (u : E)‖) := by fun_prop
      rw [← integral_sphere_linearIsometryEquiv hc Rv]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      have hnorm : ‖‖v‖ • (e : E) + ‖w‖ • Rv (u : E)‖ = ‖v + ‖w‖ • (u : E)‖ := by
        rw [← hRv, ← map_smul, ← map_add, Rv.norm_map]
      rw [hnorm]
    rw [h_step_w, h_step_v]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    congr 1
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_add_sq_real,
      norm_smul, norm_smul, norm_smul, norm_smul, norm_eq_of_mem_sphere e, norm_eq_of_mem_sphere u,
      mul_one, mul_one, Real.norm_of_nonneg (norm_nonneg w), Real.norm_of_nonneg (norm_nonneg v),
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (u : E) (e : E)]
    ring
  have h4 : ∀ ξ₁ : sphere (0 : E) 1,
      (∫ ξ₂ : sphere (0 : E) 1, ∫ u : sphere (0 : E) 1,
          f (‖v + ‖c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖ • (u : E)‖) ∂μ ∂μ) =
        ∫ θ : sphere (0 : E) 1, ∫ u : sphere (0 : E) 1,
          f (‖v + Real.sqrt (c₁ ^ 2 + c₂ ^ 2 + 2 * (c₁ * c₂) * ⟪(θ : E), (e : E)⟫) • (u : E)‖)
            ∂μ ∂μ := by
    intro ξ₁
    let U := (Submodule.orthogonal (ℝ ∙ ((e : E) - (ξ₁ : E)))).reflection
    have hUe : U (e : E) = (ξ₁ : E) :=
      Submodule.reflection_sub (by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere])
    have hUe' : U (ξ₁ : E) = (e : E) := by
      calc U (ξ₁ : E) = U (U (e : E)) := by rw [hUe]
        _ = (e : E) := Submodule.reflection_reflection _ _
    have hc : Continuous fun θ : sphere (0 : E) 1 ↦
        ∫ u : sphere (0 : E) 1,
          f (‖v + Real.sqrt (c₁ ^ 2 + c₂ ^ 2 + 2 * (c₁ * c₂) * ⟪(θ : E), (e : E)⟫) • (u : E)‖)
            ∂μ := by
      have harg_cont : Continuous (fun (θ u : sphere (0 : E) 1) ↦
          f (‖v + Real.sqrt (c₁ ^ 2 + c₂ ^ 2 + 2 * (c₁ * c₂) * ⟪(θ : E), (e : E)⟫) • (u : E)‖)
          ).uncurry := by fun_prop
      have heq : (fun θ : sphere (0 : E) 1 ↦
          ∫ u : sphere (0 : E) 1,
            f (‖v + Real.sqrt (c₁ ^ 2 + c₂ ^ 2 + 2 * (c₁ * c₂) * ⟪(θ : E), (e : E)⟫) • (u : E)‖)
              ∂μ) =
          fun θ : sphere (0 : E) 1 ↦ ∫ u in Set.univ,
            f (‖v + Real.sqrt (c₁ ^ 2 + c₂ ^ 2 + 2 * (c₁ * c₂) * ⟪(θ : E), (e : E)⟫) • (u : E)‖)
              ∂μ := by
        ext θ; rw [setIntegral_univ]
      rw [heq]
      exact continuous_parametric_integral_of_continuous harg_cont isCompact_univ
    rw [← integral_sphere_linearIsometryEquiv hc U]
    refine integral_congr_ae (ae_of_all _ fun ξ₂ ↦ ?_)
    dsimp only
    have hnorm_eq : ‖c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖ =
        Real.sqrt (c₁ ^ 2 + c₂ ^ 2 + 2 * (c₁ * c₂) * ⟪U (ξ₂ : E), (e : E)⟫) := by
      have hinner_eq : ⟪U (ξ₂ : E), (e : E)⟫ = ⟪(ξ₁ : E), (ξ₂ : E)⟫ := by
        rw [← hUe', U.inner_map_map, real_inner_comm]
      have hsq : ‖c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖ ^ 2 =
          c₁ ^ 2 + c₂ ^ 2 + 2 * (c₁ * c₂) * ⟪U (ξ₂ : E), (e : E)⟫ := by
        rw [hinner_eq, norm_add_sq_real, norm_smul, norm_smul, norm_eq_of_mem_sphere ξ₁,
          norm_eq_of_mem_sphere ξ₂, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hnorm_eq]
  rw [h1, h2a]
  simp_rw [h2b, h3, h4]
  simp [μ, probReal_univ]

/-- **Two-vector spherical rotational reduction (regularized).** For `2 ≤ finrank ℝ E`, unit vector
`e`, shift `v : E`, `δ > 0`, and any `r c₁ c₂ : ℝ`, averaging `(‖v + c₁ ξ₁ + c₂ ξ₂‖² + δ)^{r/2}`
over two independent uniform sphere vectors equals the expectation of
`shiftedSphereRegMoment v r δ (c₁² + c₂² + 2 c₁ c₂ ⟪θ, e⟫)`. -/
theorem integral_two_sphere_regRadialPow_eq (hd : 2 ≤ finrank ℝ E)
    (e : sphere (0 : E) 1) (v : E) {r δ : ℝ} (hδ : 0 < δ) (c₁ c₂ : ℝ) :
    ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        (‖v + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖ ^ 2 + δ) ^ (r / 2)
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E =
      ∫ θ : sphere (0 : E) 1,
        shiftedSphereRegMoment v r δ (c₁ ^ 2 + c₂ ^ 2 + 2 * (c₁ * c₂) * ⟪(θ : E), (e : E)⟫)
          ∂uniformSphereMeasure E := by
  let f : ℝ → ℝ := fun x ↦ (x ^ 2 + δ) ^ (r / 2)
  have hf : Continuous f :=
    ((continuous_id.pow 2).add continuous_const).rpow_const fun x ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg x) hδ).ne'
  simpa [f, shiftedSphereRegMoment_def] using integral_two_sphere_radial_eq hf hd v e c₁ c₂

/-- **Two-vector spherical rotational reduction (exact).** For `2 ≤ finrank ℝ E`, unit vector `e`,
shift `v : E`, and `0 ≤ r`, averaging `‖v + c₁ ξ₁ + c₂ ξ₂‖^r` over two independent uniform sphere
vectors equals the expectation of `shiftedSphereMoment v r (c₁² + c₂² + 2 c₁ c₂ ⟪θ, e⟫)`. -/
theorem integral_two_sphere_rpow_eq (hd : 2 ≤ finrank ℝ E)
    (e : sphere (0 : E) 1) (v : E) {r : ℝ} (hr : 0 ≤ r) (c₁ c₂ : ℝ) :
    ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖v + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖ ^ r
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E =
      ∫ θ : sphere (0 : E) 1,
        shiftedSphereMoment v r (c₁ ^ 2 + c₂ ^ 2 + 2 * (c₁ * c₂) * ⟪(θ : E), (e : E)⟫)
          ∂uniformSphereMeasure E := by
  let f : ℝ → ℝ := fun x ↦ |x| ^ r
  have hf : Continuous f := continuous_abs.rpow_const fun _ ↦ Or.inr hr
  have h := integral_two_sphere_radial_eq hf hd v e c₁ c₂
  simp only [f, abs_norm, ← shiftedSphereMoment_def] at h
  exact h

end TwoSphereReduction

/-! ### 2. Dimension-Shifting Derivative and FTC for the Two-Sphere Functional -/

section DimensionShiftingTwoSphere

private lemma abs_inner_sphere_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ e : sphere (0 : E) 1) :
    |⟪(θ : E), (e : E)⟫| ≤ 1 := by
  calc |⟪(θ : E), (e : E)⟫| ≤ ‖(θ : E)‖ * ‖(e : E)‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [norm_eq_of_mem_sphere θ, norm_eq_of_mem_sphere e, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

private lemma contDiffOn_Ioi_shiftedSphereRegMoment (v : E) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiffOn ℝ 2 (shiftedSphereRegMoment v r δ) (Ioi 0) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : shiftedSphereRegMoment v r δ = fun _ ↦ 0 := by
      funext w
      simp [shiftedSphereRegMoment_def]
    rw [hzero]
    exact contDiffOn_const
  set g := shiftedSphereRegMoment v r δ
  have hΨ4 : ContDiff ℝ 4 (regRadialPow r δ : E → ℝ) := contDiff_regRadialPow r hδ
  have hΨ2 : ContDiff ℝ 2 (regRadialPow r δ : E → ℝ) := contDiff_regRadialPow r hδ
  have hg_eq : g = fun w ↦
      ∫ u : sphere (0 : E) 1, regRadialPow r δ (v + Real.sqrt w • (u : E))
        ∂uniformSphereMeasure E :=
    funext (shiftedSphereRegMoment_eq_integral_regRadialPow v r δ)
  set d := finrank ℝ E
  let g₁ : ℝ → ℝ := fun w ↦ (1 / (2 * (d : ℝ))) *
    ∫ x, (Δ (regRadialPow r δ : E → ℝ)) (v + Real.sqrt w • x) ∂uniformBallMeasure (0 : E) 1
  let g₂ : ℝ → ℝ := fun w ↦ (1 / (4 * (d : ℝ))) *
    ∫ ρ in Ioo (0 : ℝ) 1, ρ ^ (d + 1) *
      ∫ x, (Δ (Δ (regRadialPow r δ : E → ℝ))) (v + (ρ * Real.sqrt w) • x)
        ∂uniformBallMeasure (0 : E) 1
  have hg₁_eq : ∀ w > 0, HasDerivAt g (g₁ w) w := fun w hw ↦ by
    rw [hg_eq]; exact hasDerivAt_integral_uniformSphereMeasure_shift_sqrt hΨ2 v hw
  have hg₂_eq : ∀ w > 0, HasDerivAt (deriv g) (g₂ w) w := fun w hw ↦ by
    rw [hg_eq]; exact hasDerivAt_deriv_integral_uniformSphereMeasure_shift_sqrt hΨ4 v hw
  have hΔ2_cont : Continuous (Δ (Δ (regRadialPow r δ : E → ℝ))) :=
    (hΨ4.laplacian (m := 2) (by norm_num)).continuous_laplacian
  have hg₂_cont : Continuous g₂ := by
    refine continuous_const.mul ?_
    have hinner_cont : Continuous fun p_rw : ℝ × ℝ ↦
        ∫ x, (Δ (Δ (regRadialPow r δ : E → ℝ))) (v + (p_rw.1 * Real.sqrt p_rw.2) • x)
          ∂uniformBallMeasure (0 : E) 1 := by
      rw [continuous_iff_continuousAt]
      intro p₀
      set R₀ := (|p₀.1| + 1) * Real.sqrt (|p₀.2| + 1)
      obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall v R₀).exists_bound_of_continuousOn
        hΔ2_cont.continuousOn
      refine continuousAt_of_dominated (bound := fun _ ↦ C₂)
        (Eventually.of_forall fun q ↦ by fun_prop)
        (eventually_nhds_iff_ball.mpr ⟨1, one_pos, fun q hq ↦ by
          filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with x hx
          refine hC₂ _ ?_
          rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          have hx1 : ‖x‖ ≤ 1 := by simpa using hx
          rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
          have hr_le : |q.1| ≤ |p₀.1| + 1 := by
            have := abs_sub_lt_iff.mp hq.1
            rw [_root_.abs_le]
            constructor <;> linarith [neg_abs_le p₀.1, le_abs_self p₀.1]
          have hw_le : q.2 ≤ |p₀.2| + 1 := by
            have := abs_sub_lt_iff.mp hq.2
            linarith [le_abs_self p₀.2]
          calc |q.1| * Real.sqrt q.2 * ‖x‖
              ≤ (|p₀.1| + 1) * Real.sqrt (|p₀.2| + 1) * 1 := by gcongr
            _ = R₀ := mul_one _⟩)
        (integrable_const C₂)
        (ae_of_all _ fun x ↦
          (hΔ2_cont.comp (continuous_const.add
            ((continuous_fst.mul (Real.continuous_sqrt.comp continuous_snd)).smul
              continuous_const))).continuousAt)
    rw [continuous_iff_continuousAt]
    intro w₀
    obtain ⟨C₃, hC₃⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_closedBall w₀ 1)) |>.exists_bound_of_continuousOn hinner_cont.continuousOn
    refine continuousAt_of_dominated (bound := fun _ ↦ |C₃|)
      (Eventually.of_forall fun w ↦
        ((continuous_id.pow (d + 1)).mul
          (hinner_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (eventually_nhds_iff_ball.mpr ⟨1, one_pos, fun w hw ↦
        ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hρ.1 _)]
          have hmem : (ρ, w) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall w₀ 1 :=
            ⟨⟨hρ.1.le, hρ.2.le⟩, ball_subset_closedBall hw⟩
          have hbd : |∫ x, (Δ (Δ (regRadialPow r δ : E → ℝ))) (v + (ρ * Real.sqrt w) • x)
              ∂uniformBallMeasure (0 : E) 1| ≤ |C₃| :=
            (hC₃ (ρ, w) hmem).trans (le_abs_self C₃)
          calc ρ ^ (d + 1) * |∫ x, (Δ (Δ (regRadialPow r δ : E → ℝ)))
                (v + (ρ * Real.sqrt w) • x) ∂uniformBallMeasure (0 : E) 1|
              ≤ 1 * |C₃| := mul_le_mul (pow_le_one₀ hρ.1.le hρ.2.le) hbd
                (abs_nonneg _) zero_le_one
            _ = |C₃| := one_mul _⟩)
      (integrableOn_const (by simp))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ _ ↦
        (continuous_const.mul (hinner_cont.comp (continuous_const.prodMk continuous_id)))
          |>.continuousAt)
  have hderiv_diff : DifferentiableOn ℝ (deriv g) (Ioi 0) := fun w hw ↦
    (hg₂_eq w hw).differentiableAt.differentiableWithinAt
  have hderiv2_cont : ContinuousOn (deriv (deriv g)) (Ioi 0) :=
    hg₂_cont.continuousOn.congr fun w hw ↦ (hg₂_eq w hw).deriv
  have hderiv_c1 : ContDiffOn ℝ 1 (deriv g) (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hderiv_diff, fun h ↦ by simp at h, ?_⟩
    simpa [contDiffOn_zero] using hderiv2_cont
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun w hw ↦ (hg₁_eq w hw).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, hderiv_c1⟩

/-- For $d \ge 2$, $p \ge 2$, and $\delta > 0$, the second radial derivative of
`shiftedSphereRegMoment v p δ` is nonnegative on $(0, \infty)$. -/
theorem iteratedDeriv_two_shiftedSphereRegMoment_nonneg (hd : 2 ≤ finrank ℝ E)
    (v : E) {p δ u : ℝ} (hp2 : 2 ≤ p) (hδ : 0 < δ) (hu : 0 < u) :
    0 ≤ iteratedDeriv 2 (shiftedSphereRegMoment v p δ) u := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hΨ4 : ContDiff ℝ 4 (regRadialPow p δ : E → ℝ) := contDiff_regRadialPow p hδ
  have hg_eq : shiftedSphereRegMoment v p δ = fun w ↦
      ∫ z : sphere (0 : E) 1, regRadialPow p δ (v + Real.sqrt w • (z : E))
        ∂uniformSphereMeasure E :=
    funext (shiftedSphereRegMoment_eq_integral_regRadialPow v p δ)
  rw [hg_eq, iteratedDeriv_two_integral_uniformSphereMeasure_shift_sqrt hΨ4 v hu]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun r hr ↦ ?_)
  refine mul_nonneg (pow_nonneg hr.1.le _) (integral_nonneg fun x ↦ ?_)
  exact biharmonic_regRadialPow_nonneg hd hp2 hδ _

/-- For $d \ge 3$, $1 \le q \le 2$, and $\delta > 0$, the second radial derivative of
`shiftedSphereRegMoment v q δ` is nonpositive on $(0, \infty)$. -/
theorem iteratedDeriv_two_shiftedSphereRegMoment_nonpos (hd : 3 ≤ finrank ℝ E)
    (v : E) {q δ u : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hδ : 0 < δ) (hu : 0 < u) :
    iteratedDeriv 2 (shiftedSphereRegMoment v q δ) u ≤ 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hΨ4 : ContDiff ℝ 4 (regRadialPow q δ : E → ℝ) := contDiff_regRadialPow q hδ
  have hg_eq : shiftedSphereRegMoment v q δ = fun w ↦
      ∫ z : sphere (0 : E) 1, regRadialPow q δ (v + Real.sqrt w • (z : E))
        ∂uniformSphereMeasure E :=
    funext (shiftedSphereRegMoment_eq_integral_regRadialPow v q δ)
  rw [hg_eq, iteratedDeriv_two_integral_uniformSphereMeasure_shift_sqrt hΨ4 v hu]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (setIntegral_nonpos measurableSet_Ioo fun r hr ↦ ?_)
  refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr.1.le _) (integral_nonpos fun x ↦ ?_)
  exact biharmonic_regRadialPow_nonpos hd hq1 hq2 hδ _

/-- **Dimension-shifting derivative for the two-vector spherical functional.** For `2 ≤ d`,
`finrank ℝ E = d`, `finrank ℝ E' = d + 2`, unit vectors `e : sphere (0 : E) 1`,
`e' : sphere (0 : E') 1`, `0 < δ`, and `u` with `|2 * u| < σ ^ 2`,
the derivative of `s ↦ ∫ θ, shiftedSphereRegMoment v r δ (σ² + 2 s ⟪θ, e⟫)` at `u` equals
`(2 / d) * (2 * u) * ∫ θ', iteratedDeriv 2 (shiftedSphereRegMoment v r δ) (σ² + 2 u ⟪θ', e'⟫)`.
-/
theorem hasDerivAt_integral_shiftedSphereRegMoment_two_sphere {d : ℕ} (hd : 2 ≤ d)
    (hE : finrank ℝ E = d) (hE' : finrank ℝ E' = d + 2)
    (e : sphere (0 : E) 1) (e' : sphere (0 : E') 1)
    (v : E) (r : ℝ) {δ σ u : ℝ} (hδ : 0 < δ) (hu : |2 * u| < σ ^ 2) :
    HasDerivAt (fun s : ℝ ↦ ∫ θ : sphere (0 : E) 1,
        shiftedSphereRegMoment v r δ (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫)
          ∂uniformSphereMeasure E)
      ((2 / (d : ℝ)) * (2 * u) * ∫ θ' : sphere (0 : E') 1,
        iteratedDeriv 2 (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
          ∂uniformSphereMeasure E') u := by
  have he : ‖(e : E)‖ = 1 := norm_eq_of_mem_sphere e
  have he' : ‖(e' : E')‖ = 1 := norm_eq_of_mem_sphere e'
  have hc2 := contDiffOn_Ioi_shiftedSphereRegMoment v r hδ
  set ε := (σ ^ 2 - |2 * u|) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hs_pos : ∀ s ∈ ball u ε, ∀ x ∈ Icc (-1 : ℝ) 1, 0 < σ ^ 2 + 2 * s * x := by
    intro s hs x hx
    rw [mem_ball, Real.dist_eq] at hs
    have hs_abs : |s| < |u| + ε := by linarith [abs_sub_abs_le_abs_sub s u]
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
    have h2u : 2 * |u| = |2 * u| := by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hmul : |2 * s * x| ≤ 2 * (|u| + ε) := by
      rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      calc 2 * |s| * |x| ≤ 2 * (|u| + ε) * 1 := by gcongr
        _ = 2 * (|u| + ε) := mul_one _
    have hneg : -(2 * (|u| + ε)) ≤ 2 * s * x := by linarith [neg_abs_le (2 * s * x)]
    dsimp [ε] at hneg ⊢
    linarith
  have hcompact_bound : ∃ B : ℝ, ∀ s ∈ ball u ε, ∀ x ∈ Icc (-1 : ℝ) 1,
      |deriv (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * s * x)| ≤ B := by
    set lo := σ ^ 2 - 2 * (|u| + ε)
    set hi := σ ^ 2 + 2 * (|u| + ε)
    have h2u : 2 * |u| = |2 * u| := by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hlo_pos : 0 < lo := by dsimp [lo, ε]; linarith
    have hcd1 : ContinuousOn (deriv (shiftedSphereRegMoment v r δ)) (Icc lo hi) := by
      have hcd_oi : ContinuousOn (deriv (shiftedSphereRegMoment v r δ)) (Ioi 0) :=
        (hc2.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn (by norm_num)).congr
          fun w hw ↦ (derivWithin_of_isOpen isOpen_Ioi hw).symm
      exact hcd_oi.mono fun w hw ↦ hlo_pos.trans_le hw.1
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd1
    refine ⟨B, fun s hs x hx ↦ hB _ ⟨?_, ?_⟩⟩
    · rw [mem_ball, Real.dist_eq] at hs
      have hs_abs : |s| < |u| + ε := by linarith [abs_sub_abs_le_abs_sub s u]
      have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
      have hmul : |2 * s * x| ≤ 2 * (|u| + ε) := by
        rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        calc 2 * |s| * |x| ≤ 2 * (|u| + ε) * 1 := by gcongr
          _ = 2 * (|u| + ε) := mul_one _
      dsimp [lo]; linarith [neg_abs_le (2 * s * x)]
    · rw [mem_ball, Real.dist_eq] at hs
      have hs_abs : |s| < |u| + ε := by linarith [abs_sub_abs_le_abs_sub s u]
      have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
      have hmul : |2 * s * x| ≤ 2 * (|u| + ε) := by
        rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        calc 2 * |s| * |x| ≤ 2 * (|u| + ε) * 1 := by gcongr
          _ = 2 * (|u| + ε) := mul_one _
      dsimp [hi]; linarith [le_abs_self (2 * s * x)]
  obtain ⟨B, hB⟩ := hcompact_bound
  have hB_nn : 0 ≤ B :=
    (abs_nonneg _).trans (hB u (mem_ball_self hε) 0 ⟨by norm_num, by norm_num⟩)
  let F : ℝ → sphere (0 : E) 1 → ℝ := fun s θ ↦
    shiftedSphereRegMoment v r δ (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫)
  let F' : ℝ → sphere (0 : E) 1 → ℝ := fun s θ ↦
    deriv (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫) *
      (2 * ⟪(θ : E), (e : E)⟫)
  have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := ball u ε) (x₀ := u) (μ := uniformSphereMeasure E)
    (F := F) (F' := F') (bound := fun _ ↦ 2 * B)
    (ball_mem_nhds u hε)
    (Eventually.of_forall fun s ↦
      ((continuous_shiftedSphereRegMoment v r hδ).comp (by fun_prop)).aestronglyMeasurable)
    (((continuous_shiftedSphereRegMoment v r hδ).comp (by fun_prop))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (by
      have hmeas_g' : Measurable (deriv (shiftedSphereRegMoment v r δ)) :=
        measurable_deriv (𝕜 := ℝ) (shiftedSphereRegMoment v r δ)
      exact ((hmeas_g'.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun θ s hs ↦ by
      have hθ_mem : ⟪(θ : E), (e : E)⟫ ∈ Icc (-1 : ℝ) 1 :=
        abs_le.mp (abs_inner_sphere_le_one θ e)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      calc |deriv (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫)| *
            (2 * |⟪(θ : E), (e : E)⟫|)
          ≤ B * (2 * 1) := mul_le_mul (hB s hs _ hθ_mem)
            (mul_le_mul_of_nonneg_left (abs_inner_sphere_le_one θ e) zero_le_two)
            (by positivity) hB_nn
        _ = 2 * B := by ring)
    (integrable_const _)
    (ae_of_all _ fun θ s hs ↦ by
      have hθ_mem : ⟪(θ : E), (e : E)⟫ ∈ Icc (-1 : ℝ) 1 :=
        abs_le.mp (abs_inner_sphere_le_one θ e)
      have hpos := hs_pos s hs _ hθ_mem
      have hdiff_g : HasDerivAt (shiftedSphereRegMoment v r δ)
          (deriv (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫))
          (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫) :=
        ((hc2.contDiffAt (Ioi_mem_nhds hpos)).differentiableAt (by norm_num)).hasDerivAt
      have hdiff_lin : HasDerivAt (fun s : ℝ ↦ σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫)
          (2 * ⟪(θ : E), (e : E)⟫) s := by
        have hlin : (fun s : ℝ ↦ σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫) =
            fun s ↦ σ ^ 2 + (2 * ⟪(θ : E), (e : E)⟫) * s := by ext t; ring
        rw [hlin]
        simpa using ((hasDerivAt_id s).const_mul (2 * ⟪(θ : E), (e : E)⟫)).const_add (σ ^ 2)
      exact hdiff_g.comp s hdiff_lin)
  let f : ℝ → ℝ := fun x ↦ deriv (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * u * x)
  have hf_c1 : ContDiffOn ℝ 1 f (Icc (-1 : ℝ) 1) := by
    have haff : ContDiffOn ℝ 1 (fun x : ℝ ↦ σ ^ 2 + 2 * u * x) (Icc (-1 : ℝ) 1) :=
      contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)
    have hc1_deriv : ContDiffOn ℝ 1 (deriv (shiftedSphereRegMoment v r δ)) (Ioi 0) :=
      (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hc2 |>.2.2
    exact hc1_deriv.comp haff fun x hx ↦ hs_pos u (mem_ball_self hε) x hx
  have hibp := ProbabilityTheory.integral_mul_inner_uniformSphereMeasure_of_contDiffOn
    hd hE hE' he he' hf_c1
  have hLHS : (∫ θ : sphere (0 : E) 1, F' u θ ∂uniformSphereMeasure E) =
      2 * ∫ θ : sphere (0 : E) 1, f ⟪(e : E), (θ : E)⟫ * ⟪(e : E), (θ : E)⟫
        ∂uniformSphereMeasure E := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only [F', f]
    rw [real_inner_comm (θ : E) (e : E)]
    ring
  have hRHS_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1,
      deriv f x = (2 * u) * iteratedDeriv 2 (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * u * x) := by
    intro x hx
    have hpos : 0 < σ ^ 2 + 2 * u * x := hs_pos u (mem_ball_self hε) x ⟨hx.1.le, hx.2.le⟩
    have hd_g' : HasDerivAt (deriv (shiftedSphereRegMoment v r δ))
        (iteratedDeriv 2 (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * u * x))
        (σ ^ 2 + 2 * u * x) := by
      have hc1_deriv : ContDiffOn ℝ 1 (deriv (shiftedSphereRegMoment v r δ)) (Ioi 0) :=
        (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hc2 |>.2.2
      have hdiff := (hc1_deriv.contDiffAt (Ioi_mem_nhds hpos)).differentiableAt one_ne_zero
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hdiff.hasDerivAt
    have hd_aff : HasDerivAt (fun y : ℝ ↦ σ ^ 2 + 2 * u * y) (2 * u) x := by
      have hlin : (fun y : ℝ ↦ σ ^ 2 + 2 * u * y) = fun y ↦ σ ^ 2 + (2 * u) * y := by
        ext y; ring
      rw [hlin]
      simpa using ((hasDerivAt_id x).const_mul (2 * u)).const_add (σ ^ 2)
    have hcomp := (hd_g'.comp x hd_aff).deriv
    change deriv (deriv (shiftedSphereRegMoment v r δ) ∘ fun y : ℝ ↦ σ ^ 2 + 2 * u * y) x = _
      at hcomp
    simpa [f, Function.comp_def, mul_comm] using hcomp
  have hd'_ge : 2 ≤ finrank ℝ E' := by omega
  have hRHS : (∫ θ' : sphere (0 : E') 1, deriv f ⟪(e' : E'), (θ' : E')⟫ ∂uniformSphereMeasure E') =
      (2 * u) * ∫ θ' : sphere (0 : E') 1,
        iteratedDeriv 2 (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
          ∂uniformSphereMeasure E' := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ProbabilityTheory.ae_mem_Ioo_inner_uniformSphereMeasure hd'_ge he'] with θ' hθ'
    rw [hRHS_deriv _ hθ', real_inner_comm (e' : E') (θ' : E')]
  have hderiv_val : (∫ θ : sphere (0 : E) 1, F' u θ ∂uniformSphereMeasure E) =
      (2 / (d : ℝ)) * (2 * u) * ∫ θ' : sphere (0 : E') 1,
        iteratedDeriv 2 (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
          ∂uniformSphereMeasure E' := by
    rw [hLHS, hibp, hRHS]
    ring
  rw [← hderiv_val]
  exact hleib.2

/-- **Fundamental theorem of calculus identity for the two-vector spherical functional.** For
`2 ≤ d`, `finrank ℝ E = d`, `finrank ℝ E' = d + 2`, unit vectors `e`, `e'`, `0 < δ`, and
`0 ≤ s₁ ≤ s₂` with `2 * s₂ < σ ^ 2`, the increment of
`s ↦ ∫ θ, shiftedSphereRegMoment v r δ (σ² + 2 s ⟪θ, e⟫)` from `s₁` to `s₂` equals
`(2 / d) * ∫ u in s₁..s₂, (2 * u) * ∫ θ', iteratedDeriv 2 (...) (σ² + 2 u ⟪θ', e'⟫)`.
-/
theorem sub_integral_shiftedSphereRegMoment_two_sphere_eq {d : ℕ} (hd : 2 ≤ d)
    (hE : finrank ℝ E = d) (hE' : finrank ℝ E' = d + 2)
    (e : sphere (0 : E) 1) (e' : sphere (0 : E') 1)
    (v : E) (r : ℝ) {δ σ s₁ s₂ : ℝ} (hδ : 0 < δ)
    (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hs₂ : 2 * s₂ < σ ^ 2) :
    (∫ θ : sphere (0 : E) 1,
        shiftedSphereRegMoment v r δ (σ ^ 2 + 2 * s₂ * ⟪(θ : E), (e : E)⟫)
          ∂uniformSphereMeasure E) -
      (∫ θ : sphere (0 : E) 1,
        shiftedSphereRegMoment v r δ (σ ^ 2 + 2 * s₁ * ⟪(θ : E), (e : E)⟫)
          ∂uniformSphereMeasure E) =
      (2 / (d : ℝ)) * ∫ u in s₁..s₂, (2 * u) * ∫ θ' : sphere (0 : E') 1,
        iteratedDeriv 2 (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
          ∂uniformSphereMeasure E' := by
  have hderiv : ∀ u ∈ uIcc s₁ s₂,
      HasDerivAt (fun s : ℝ ↦ ∫ θ : sphere (0 : E) 1,
          shiftedSphereRegMoment v r δ (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫)
            ∂uniformSphereMeasure E)
        ((2 / (d : ℝ)) * ((2 * u) * ∫ θ' : sphere (0 : E') 1,
          iteratedDeriv 2 (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
            ∂uniformSphereMeasure E')) u := by
    intro u hu
    rw [uIcc_of_le hs] at hu
    have hu_nn : 0 ≤ u := hs₁.trans hu.1
    have hu_lt : |2 * u| < σ ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg zero_le_two hu_nn)]
      linarith [hu.2]
    simpa [mul_assoc] using
      hasDerivAt_integral_shiftedSphereRegMoment_two_sphere hd hE hE' e e' v r hδ hu_lt
  have hcont_g2 : ContinuousOn (iteratedDeriv 2 (shiftedSphereRegMoment v r δ)) (Ioi 0) := by
    have hc2 := contDiffOn_Ioi_shiftedSphereRegMoment v r hδ
    have heq : EqOn (iteratedDeriv 2 (shiftedSphereRegMoment v r δ))
        (iteratedDerivWithin 2 (shiftedSphereRegMoment v r δ) (Ioi 0)) (Ioi 0) := fun w hw ↦
      (iteratedDerivWithin_of_isOpen isOpen_Ioi hw).symm
    exact (hc2.continuousOn_iteratedDerivWithin (n := 2) le_rfl
      isOpen_Ioi.uniqueDiffOn).congr heq
  have hlo : 0 < σ ^ 2 - 2 * s₂ := sub_pos.mpr hs₂
  have hcomp_bound : ∃ C : ℝ, ∀ u ∈ Icc s₁ s₂, ∀ θ' : sphere (0 : E') 1,
      |iteratedDeriv 2 (shiftedSphereRegMoment v r δ)
        (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := σ ^ 2 - 2 * s₂) (b := σ ^ 2 + 2 * s₂))
      |>.exists_bound_of_continuousOn
        (hcont_g2.mono fun w hw ↦ hlo.trans_le hw.1)
    refine ⟨C, fun u hu θ' ↦ hC _ ⟨?_, ?_⟩⟩
    · have hu_nn : 0 ≤ u := hs₁.trans hu.1
      have hθ' : -1 ≤ ⟪(θ' : E'), (e' : E')⟫ := (abs_le.mp (abs_inner_sphere_le_one θ' e')).1
      nlinarith [hu.2]
    · have hu_nn : 0 ≤ u := hs₁.trans hu.1
      have hθ' : ⟪(θ' : E'), (e' : E')⟫ ≤ 1 := (abs_le.mp (abs_inner_sphere_le_one θ' e')).2
      nlinarith [hu.2]
  obtain ⟨C, hC⟩ := hcomp_bound
  have hcont_param : ContinuousOn (fun u : ℝ ↦ ∫ θ' : sphere (0 : E') 1,
      iteratedDeriv 2 (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
        ∂uniformSphereMeasure E') (Icc s₁ s₂) := by
    intro u₀ hu₀
    refine continuousWithinAt_of_dominated (bound := fun _ ↦ C)
      (Eventually.of_forall fun u ↦ by
        have hmeas : Measurable (iteratedDeriv 2 (shiftedSphereRegMoment v r δ)) := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact measurable_deriv (𝕜 := ℝ) _
        exact (hmeas.comp (by fun_prop)).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun u hu ↦ ae_of_all _ fun θ' ↦ hC u hu θ')
      (integrable_const C)
      (ae_of_all _ fun θ' ↦ by
        have hu₀_nn : 0 ≤ u₀ := hs₁.trans hu₀.1
        have hθ' : -1 ≤ ⟪(θ' : E'), (e' : E')⟫ := (abs_le.mp (abs_inner_sphere_le_one θ' e')).1
        have harg_pos : 0 < σ ^ 2 + 2 * u₀ * ⟪(θ' : E'), (e' : E')⟫ := by nlinarith [hu₀.2]
        have hcont_at : ContinuousAt (iteratedDeriv 2 (shiftedSphereRegMoment v r δ))
            (σ ^ 2 + 2 * u₀ * ⟪(θ' : E'), (e' : E')⟫) :=
          hcont_g2.continuousAt (Ioi_mem_nhds harg_pos)
        have hlin_at : Continuous (fun u : ℝ ↦ σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫) := by
          fun_prop
        exact (hcont_at.comp (f := fun u : ℝ ↦ σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
          hlin_at.continuousAt).continuousWithinAt)
  have hcont_integrand : ContinuousOn (fun u : ℝ ↦ (2 * u) * ∫ θ' : sphere (0 : E') 1,
      iteratedDeriv 2 (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
        ∂uniformSphereMeasure E') (Icc s₁ s₂) :=
    (continuous_const.mul continuous_id).continuousOn.mul hcont_param
  have hint : IntervalIntegrable (fun u : ℝ ↦ (2 / (d : ℝ)) * ((2 * u) *
      ∫ θ' : sphere (0 : E') 1,
        iteratedDeriv 2 (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
          ∂uniformSphereMeasure E')) volume s₁ s₂ :=
    (continuousOn_const.mul hcont_integrand).intervalIntegrable_of_Icc hs
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [← hftc, intervalIntegral.integral_const_mul]

end DimensionShiftingTwoSphere

end ProbabilityTheory

end

end
