/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.KelloggWarschawski.BoundaryLift
public import PaperLib.Analysis.Complex.ExteriorHerglotz.Regularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Complex.Herglotz.Basic
import TauCeti.Analysis.Complex.Herglotz.WeakConvergence

/-!
# Chord-Difference Herglotz Representation of $\log f'$

This module establishes the exact Herglotz integral representation
$$L(z) = i\,\mathcal{H}_{\mathrm{int}}[v](z) + \mathrm{Re}\,L(0)$$
for a holomorphic branch $L = \log f'$ on $\mathbb{D}$ of an interior Riemann mapping
$f : \overline{\mathbb{D}} \to \overline{D}$ onto a $C^{1,\alpha}$-smooth Jordan domain
$D \subset \mathbb{C}$, via uniform convergence of the chord-difference quotients
$\Phi_h(z) = (f(ze^{ih}) - f(z)) / (z(e^{ih} - 1))$ as $h \to 0^+$.

## Main declarations

* `Complex.chord_quotient_herglotz_ident`: exact Herglotz formula for $\log f'$ via $\Phi_h$.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped Real

namespace Complex

private lemma exp_I_mul_mem_sphere_kw (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_I_mul_kw (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_exp_I_mul_kw :
    Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma hasDerivAt_exp_I_mul_kw (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
  simpa [mul_comm] using h1.cexp

private lemma exp_I_mul_add_int_two_pi (θ : ℝ) (m : ℤ) :
    Complex.exp (Complex.I * ((θ + m * (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have h1 : Complex.exp (Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [h1, mul_one]

private lemma norm_exp_I_sub_le_kw (θ φ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))‖ ≤ |θ - φ| := by
  have hlip : LipschitzWith 1 (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hasDerivAt_exp_I_mul_kw t).differentiableAt)
      fun t ↦ by
        rw [(hasDerivAt_exp_I_mul_kw t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
          norm_mul, Complex.norm_I, one_mul, norm_exp_I_mul_kw]
  simpa [dist_eq_norm, Real.dist_eq] using hlip.dist_le_mul θ φ

private lemma two_div_pi_mul_abs_le_norm_exp_sub_kw {θ φ : ℝ} (h : |θ - φ| ≤ Real.pi) :
    (2 / Real.pi) * |θ - φ| ≤
      ‖Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))‖ := by
  have hfac : Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (φ : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) *
        (Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, norm_exp_I_mul_kw, one_mul]
  exact two_div_pi_mul_abs_le_norm_exp_sub_one h

private lemma exists_shift_abs_le_pi (θ φ : ℝ) :
    ∃ m : ℤ, |θ - (φ + m * (2 * Real.pi))| ≤ Real.pi := by
  let m : ℤ := ⌊(θ - φ) / (2 * Real.pi) + 1 / 2⌋
  refine ⟨m, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h2 : ((m : ℝ) - 1 / 2) * (2 * Real.pi) ≤ θ - φ := by
      have := mul_le_mul_of_nonneg_right (show (m : ℝ) - 1 / 2 ≤ (θ - φ) / (2 * Real.pi) by
        linarith [Int.floor_le ((θ - φ) / (2 * Real.pi) + 1 / 2)]) Real.two_pi_pos.le
      rwa [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at this
    linarith
  · have h1 := Int.lt_floor_add_one ((θ - φ) / (2 * Real.pi) + 1 / 2)
    have h2 : θ - φ ≤ ((m : ℝ) + 1 / 2) * (2 * Real.pi) := by
      have := mul_le_mul_of_nonneg_right (show (θ - φ) / (2 * Real.pi) ≤ (m : ℝ) + 1 / 2 by
        linarith) Real.two_pi_pos.le
      rwa [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at this
    linarith

private lemma exists_exp_I_eq_kw {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) = ζ := by
  rw [mem_sphere_zero_iff_norm] at hζ
  refine ⟨Complex.arg ζ, ?_⟩
  rw [mul_comm]
  have h := Complex.norm_mul_exp_arg_mul_I ζ
  rwa [hζ, Complex.ofReal_one, one_mul] at h

private lemma periodic_deriv_kw {γ : ℝ → ℂ} {T : ℝ} (hper : Function.Periodic γ T) :
    Function.Periodic (deriv γ) T := fun x ↦ by
  have hfun : (fun s ↦ γ (s + T)) = γ := funext hper
  simpa [hfun] using (deriv_comp_add_const γ T x).symm

private lemma holder_real_lift_of_unit_holder {α : ℝ} (hα0 : 0 < α)
    {U : ℂ → ℂ} {v : ℂ → ℝ}
    (hU_norm : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖U ζ‖ = 1)
    (hv_exp : ∀ ζ ∈ sphere (0 : ℂ) 1, Complex.exp (Complex.I * (v ζ : ℂ)) = U ζ)
    (hv_cont : ContinuousOn v (sphere (0 : ℂ) 1))
    (hU_holder : ∃ HU ≥ 0, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖U ζ - U η‖ ≤ HU * ‖ζ - η‖ ^ α) :
    ∃ Hv ≥ 0, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      |v ζ - v η| ≤ Hv * ‖ζ - η‖ ^ α := by
  obtain ⟨HU, hHU0, hHU⟩ := hU_holder
  have hsph_comp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  obtain ⟨ζ₀, _, hmax_v⟩ := hsph_comp.exists_isMaxOn ⟨1, by simp⟩ hv_cont.abs
  let Mv : ℝ := |v ζ₀| + 1
  have hMv_pos : 0 < Mv := by positivity
  have hunif_v := hsph_comp.uniformContinuousOn_of_continuous hv_cont
  rw [Metric.uniformContinuousOn_iff] at hunif_v
  obtain ⟨δv, hδv_pos, hδv⟩ := hunif_v 1 one_pos
  let δ₁ : ℝ := min δv ((1 / (2 * (HU + 1))) ^ (1 / α))
  have hδ₁_pos : 0 < δ₁ := lt_min hδv_pos (Real.rpow_pos_of_pos (by positivity) _)
  let Hv : ℝ := max (2 * HU) (2 * Mv / δ₁ ^ α)
  refine ⟨Hv, by positivity, fun ζ hζ η hη ↦ ?_⟩
  by_cases hclose : ‖ζ - η‖ < δ₁
  · have hU_half : ‖U ζ / U η - 1‖ ≤ 1 / 2 := by
      have hne : U η ≠ 0 := norm_pos_iff.mp (by rw [hU_norm η hη]; exact one_pos)
      rw [show U ζ / U η - 1 = (U ζ - U η) / U η by field_simp [hne], norm_div, hU_norm η hη,
        div_one]
      have h1 : ‖ζ - η‖ ^ α ≤ 1 / (2 * (HU + 1)) := by
        calc ‖ζ - η‖ ^ α ≤ δ₁ ^ α := Real.rpow_le_rpow (norm_nonneg _) hclose.le hα0.le
          _ ≤ ((1 / (2 * (HU + 1))) ^ (1 / α)) ^ α :=
              Real.rpow_le_rpow hδ₁_pos.le (min_le_right _ _) hα0.le
          _ = 1 / (2 * (HU + 1)) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
      have hHU1 : (0 : ℝ) < HU + 1 := by positivity
      calc ‖U ζ - U η‖ ≤ HU * ‖ζ - η‖ ^ α := hHU ζ hζ η hη
        _ ≤ (HU + 1) * (1 / (2 * (HU + 1))) :=
            mul_le_mul (by linarith) h1 (Real.rpow_nonneg (norm_nonneg _) _) hHU1.le
        _ = 1 / 2 := by field_simp [hHU1.ne']
    have hdiv_norm : ‖U ζ / U η‖ = 1 := by rw [norm_div, hU_norm ζ hζ, hU_norm η hη, div_one]
    have hdiv_ne : U ζ / U η ≠ 0 := norm_pos_iff.mp (by rw [hdiv_norm]; exact one_pos)
    have hre0 : (Complex.log (U ζ / U η)).re = 0 := by
      rw [Complex.log_re, hdiv_norm, Real.log_one]
    have hlog_eq : Complex.I * ((Complex.log (U ζ / U η)).im : ℂ) = Complex.log (U ζ / U η) := by
      apply Complex.ext <;> simp [hre0]
    have hexp1 : Complex.exp (Complex.I *
        ((v ζ - v η - (Complex.log (U ζ / U η)).im : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((v ζ - v η - (Complex.log (U ζ / U η)).im : ℝ) : ℂ) =
        (Complex.I * (v ζ : ℂ) - Complex.I * (v η : ℂ)) -
          Complex.I * ((Complex.log (U ζ / U η)).im : ℂ) by push_cast; ring,
        Complex.exp_sub, Complex.exp_sub, hv_exp ζ hζ, hv_exp η hη, hlog_eq,
        Complex.exp_log hdiv_ne, div_self hdiv_ne]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hk_eq : v ζ - v η - (Complex.log (U ζ / U η)).im = k * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (by rw [hk]; push_cast; ring))
    have hv_lt1 : |v ζ - v η| < 1 := by
      have hd : dist ζ η < δv := by rw [dist_eq_norm]; exact hclose.trans_le (min_le_left _ _)
      simpa [Real.dist_eq] using hδv ζ hζ η hη hd
    have hlog_le1 : |(Complex.log (U ζ / U η)).im| ≤ 1 := by
      have := (Complex.abs_im_le_norm _).trans (norm_log_le_two_mul_norm_sub_one hU_half).2
      linarith
    have hk0 : k = 0 := by
      by_contra hnz
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
      have h2 := abs_sub (v ζ - v η) (Complex.log (U ζ / U η)).im
      rw [hk_eq, abs_mul, abs_of_pos Real.two_pi_pos] at h2
      nlinarith [Real.pi_gt_three]
    have heq : v ζ - v η = (Complex.log (U ζ / U η)).im := by
      rw [hk0, Int.cast_zero, zero_mul] at hk_eq; linarith
    rw [heq]
    have hne : U η ≠ 0 := norm_pos_iff.mp (by rw [hU_norm η hη]; exact one_pos)
    have hnorm_sub : ‖U ζ / U η - 1‖ = ‖U ζ - U η‖ := by
      rw [show U ζ / U η - 1 = (U ζ - U η) / U η by field_simp [hne], norm_div, hU_norm η hη,
        div_one]
    calc |(Complex.log (U ζ / U η)).im|
        ≤ ‖Complex.log (U ζ / U η)‖ := Complex.abs_im_le_norm _
      _ ≤ 2 * ‖U ζ / U η - 1‖ := (norm_log_le_two_mul_norm_sub_one hU_half).2
      _ = 2 * ‖U ζ - U η‖ := by rw [hnorm_sub]
      _ ≤ 2 * (HU * ‖ζ - η‖ ^ α) := mul_le_mul_of_nonneg_left (hHU ζ hζ η hη) zero_le_two
      _ = (2 * HU) * ‖ζ - η‖ ^ α := by ring
      _ ≤ Hv * ‖ζ - η‖ ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  · push Not at hclose
    have h1 : |v ζ - v η| ≤ 2 * Mv := by
      have := abs_sub (v ζ) (v η)
      have hζb : |v ζ| ≤ Mv := (hmax_v hζ).trans (by dsimp [Mv]; linarith)
      have hηb : |v η| ≤ Mv := (hmax_v hη).trans (by dsimp [Mv]; linarith)
      linarith
    have h2 : δ₁ ^ α ≤ ‖ζ - η‖ ^ α := Real.rpow_le_rpow hδ₁_pos.le hclose hα0.le
    calc |v ζ - v η| ≤ 2 * Mv := h1
      _ = (2 * Mv / δ₁ ^ α) * δ₁ ^ α := by
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ₁_pos _).ne']
      _ ≤ (2 * Mv / δ₁ ^ α) * ‖ζ - η‖ ^ α := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ Hv * ‖ζ - η‖ ^ α :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

private lemma interiorHerglotz_tendsto_of_unif_im {Ln : ℕ → ℂ → ℂ} {v : ℂ → ℝ} {c0 : ℂ}
    (hLn_c : ∀ n : ℕ, ContinuousOn (Ln n) (closedBall (0 : ℂ) 1))
    (hv_cont : ContinuousOn v (sphere (0 : ℂ) 1))
    (hv_unif : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ζ ∈ sphere (0 : ℂ) 1, |(Ln n ζ).im - v ζ| < δ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun n ↦ Complex.I * interiorHerglotz (fun ζ ↦ ((Ln n ζ).im : ℂ)) z + c0) atTop
      (nhds (Complex.I * interiorHerglotz (fun ζ ↦ (v ζ : ℂ)) z + c0)) := by
  refine ((tendsto_const_nhds.mul ?_).add tendsto_const_nhds)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hker_bnd : ∀ θ : ℝ, ‖(Complex.exp (Complex.I * (θ : ℂ)) + z) /
      (Complex.exp (Complex.I * (θ : ℂ)) - z)‖ ≤ 2 / (1 - ‖z‖) := fun θ ↦ by
    rw [norm_div]
    have hnum : ‖Complex.exp (Complex.I * (θ : ℂ)) + z‖ ≤ 2 := by
      have := norm_add_le (Complex.exp (Complex.I * (θ : ℂ))) z
      rw [norm_exp_I_mul_kw] at this; linarith
    have hden : 1 - ‖z‖ ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - z‖ := by
      have := norm_sub_norm_le (Complex.exp (Complex.I * (θ : ℂ))) z
      rw [norm_exp_I_mul_kw] at this; exact this
    exact div_le_div₀ (by norm_num) hnum (by linarith) hden
  obtain ⟨N, hN⟩ := hv_unif (δ * (1 - ‖z‖) / 4) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, interiorHerglotz_def, interiorHerglotz_def, ← mul_sub]
  have hker : Continuous (fun θ : ℝ ↦ (Complex.exp (Complex.I * (θ : ℂ)) + z) /
      (Complex.exp (Complex.I * (θ : ℂ)) - z)) :=
    (continuous_exp_I_mul_kw.add continuous_const).div
      (continuous_exp_I_mul_kw.sub continuous_const) fun θ h0 ↦ by
        have : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = ‖z‖ := by rw [sub_eq_zero.mp h0]
        rw [norm_exp_I_mul_kw] at this; linarith
  have hcont_n : Continuous (fun θ : ℝ ↦
      ((Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im : ℂ) *
        ((Complex.exp (Complex.I * (θ : ℂ)) + z) /
          (Complex.exp (Complex.I * (θ : ℂ)) - z))) :=
    (Complex.continuous_ofReal.comp
      ((Complex.continuous_im.comp_continuousOn
        ((hLn_c n).mono sphere_subset_closedBall)).comp_continuous
        continuous_exp_I_mul_kw exp_I_mul_mem_sphere_kw)).mul hker
  have hcont_v : Continuous (fun θ : ℝ ↦
      (v (Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
        ((Complex.exp (Complex.I * (θ : ℂ)) + z) /
          (Complex.exp (Complex.I * (θ : ℂ)) - z))) :=
    (Complex.continuous_ofReal.comp
      (hv_cont.comp_continuous continuous_exp_I_mul_kw exp_I_mul_mem_sphere_kw)).mul hker
  rw [← intervalIntegral.integral_sub (hcont_n.intervalIntegrable _ _)
    (hcont_v.intervalIntegrable _ _)]
  have hsub_eq : ∀ θ : ℝ,
      ((Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im : ℂ) *
        ((Complex.exp (Complex.I * (θ : ℂ)) + z) / (Complex.exp (Complex.I * (θ : ℂ)) - z)) -
      (v (Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
        ((Complex.exp (Complex.I * (θ : ℂ)) + z) / (Complex.exp (Complex.I * (θ : ℂ)) - z)) =
      (Complex.exp (Complex.I * (θ : ℂ)) + z) / (Complex.exp (Complex.I * (θ : ℂ)) - z) *
        (((Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im -
          v (Complex.exp (Complex.I * (θ : ℂ))) : ℝ) : ℂ) :=
    fun θ ↦ by push_cast; ring
  simp_rw [hsub_eq]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 2 * Real.pi) (C := δ / 2)
    (f := fun θ : ℝ ↦
      (Complex.exp (Complex.I * (θ : ℂ)) + z) / (Complex.exp (Complex.I * (θ : ℂ)) - z) *
        (((Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im -
          v (Complex.exp (Complex.I * (θ : ℂ))) : ℝ) : ℂ)) fun θ _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hker_bnd θ
      have h2 := hN n hn _ (exp_I_mul_mem_sphere_kw θ)
      calc ‖(Complex.exp (Complex.I * (θ : ℂ)) + z) / (Complex.exp (Complex.I * (θ : ℂ)) - z)‖ *
            |(Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im -
              v (Complex.exp (Complex.I * (θ : ℂ)))|
          ≤ (2 / (1 - ‖z‖)) * (δ * (1 - ‖z‖) / 4) :=
            mul_le_mul h1 h2.le (abs_nonneg _) (by positivity)
        _ = δ / 2 := by field_simp [(by linarith : (0 : ℝ) < 1 - ‖z‖).ne']; ring
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
  rw [norm_mul, norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (Complex.I * (θ : ℂ)) + z) / (Complex.exp (Complex.I * (θ : ℂ)) - z) *
          (((Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im -
            v (Complex.exp (Complex.I * (θ : ℂ))) : ℝ) : ℂ)‖
      ≤ (2 * Real.pi)⁻¹ * (δ / 2 * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = δ / 2 := by field_simp [Real.two_pi_pos.ne']
    _ < δ := half_lt_self hδ

/-- Existence of chord-difference logarithms `Ln n` on `closedBall 0 1` converging pointwise on
`ball 0 1` to the holomorphic logarithm `L = log (deriv f)`. -/
private lemma chord_quotient_log_seq {α : ℝ} {D : Set ℂ} {f : ℂ → ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain 1 α D)
    (hfc : ContinuousOn f (closedBall (0 : ℂ) 1)) (hfd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfbij : BijOn f (ball (0 : ℂ) 1) D) (hf_inj : InjOn f (closedBall (0 : ℂ) 1)) :
    let Φ : ℝ → ℂ → ℂ := fun h z ↦
      if z = 0 then deriv f 0
      else (f (z * Complex.exp (Complex.I * (h : ℂ))) - f z) /
        (z * (Complex.exp (Complex.I * (h : ℂ)) - 1))
    let hseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    ∃ (L : ℂ → ℂ) (Ln : ℕ → ℂ → ℂ) (cf Cf : ℝ),
      0 < cf ∧ 0 < Cf ∧
      DifferentiableOn ℂ L (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Complex.exp (L z) = deriv f z) ∧
      (∀ n : ℕ, ContinuousOn (Φ (hseq n)) (closedBall (0 : ℂ) 1) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, cf ≤ ‖Φ (hseq n) z‖ ∧ ‖Φ (hseq n) z‖ ≤ Cf) ∧
      (∀ n : ℕ, ContinuousOn (Ln n) (closedBall (0 : ℂ) 1)) ∧
      (∀ n : ℕ, DifferentiableOn ℂ (Ln n) (ball (0 : ℂ) 1)) ∧
      (∀ n : ℕ, ∀ z ∈ closedBall (0 : ℂ) 1, Complex.exp (Ln n z) = Φ (hseq n) z) ∧
      (∀ n : ℕ, Ln n 0 = L 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ Ln n z) atTop (nhds (L z))) := by
  intro Φ hseq
  obtain ⟨cf, hcf_pos, Cf, hCf_pos, hfbilip⟩ :=
    exists_bilipschitz_of_isCkHolderJordanDomain hα0 hα1.le hD hfc hfd hfbij hf_inj
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) :=
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      Convex.contractibleSpace (convex_ball 0 1) (nonempty_ball.mpr zero_lt_one)
    SimplyConnectedSpace.ofContractible _
  have hdf_diff : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) :=
    ((hfd.analyticOnNhd isOpen_ball).deriv_of_isOpen isOpen_ball).differentiableOn
  have hdf_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz ↦
    TauCeti.deriv_ne_zero_of_injOn hfd isOpen_ball hfbij.injOn hz
  obtain ⟨L, hLd, hLexp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hdf_diff
    (by rintro ⟨z, hz, h0⟩; exact hdf_ne z hz h0)
  have hexp_sub_ne : ∀ h : ℝ, 0 < h → h < Real.pi →
      Complex.exp (Complex.I * (h : ℂ)) - 1 ≠ 0 := fun h hh0 hhπ h0 ↦ by
    have hnorm := two_div_pi_mul_abs_le_norm_exp_sub_one (t := h)
      (by rw [abs_of_pos hh0]; exact hhπ.le)
    rw [h0, norm_zero, abs_of_pos hh0] at hnorm
    nlinarith [div_pos (show (0 : ℝ) < 2 by norm_num) Real.pi_pos]
  have hΦ_props : ∀ h : ℝ, 0 < h → h < Real.pi →
      ContinuousOn (Φ h) (closedBall (0 : ℂ) 1) ∧
      DifferentiableOn ℂ (Φ h) (ball (0 : ℂ) 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, cf ≤ ‖Φ h z‖ ∧ ‖Φ h z‖ ≤ Cf) := by
    intro h hh0 hhπ
    have hden0 : Complex.exp (Complex.I * (h : ℂ)) - 1 ≠ 0 := hexp_sub_ne h hh0 hhπ
    have hΦ_t0 : Tendsto (Φ h) (nhdsWithin 0 {0}ᶜ) (nhds (deriv f 0)) := by
      have h1 : HasDerivAt (fun z ↦ f (z * Complex.exp (Complex.I * (h : ℂ))) - f z)
          (deriv f 0 * (Complex.exp (Complex.I * (h : ℂ)) - 1)) 0 := by
        have hfd0 :=
          (hfd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
        have hmul : HasDerivAt (fun z : ℂ ↦ z * Complex.exp (Complex.I * (h : ℂ)))
            (1 * Complex.exp (Complex.I * (h : ℂ))) 0 :=
          (hasDerivAt_id (0 : ℂ)).mul_const _
        have hfd0' : HasDerivAt f (deriv f 0) (0 * Complex.exp (Complex.I * (h : ℂ))) := by
          simpa using hfd0
        have hcomp : HasDerivAt (fun z ↦ f (z * Complex.exp (Complex.I * (h : ℂ))))
            (deriv f 0 * Complex.exp (Complex.I * (h : ℂ))) 0 := by
          simpa [Function.comp_def] using hfd0'.comp (0 : ℂ) hmul
        have hsub := hcomp.sub hfd0
        convert hsub using 1; ring
      rw [hasDerivAt_iff_tendsto_slope] at h1
      have hslope : Tendsto (fun z ↦ (f (z * Complex.exp (Complex.I * (h : ℂ))) - f z) /
          (z * (Complex.exp (Complex.I * (h : ℂ)) - 1))) (nhdsWithin 0 {0}ᶜ)
          (nhds (deriv f 0)) := by
        have h2 := h1.div_const (Complex.exp (Complex.I * (h : ℂ)) - 1)
        rw [mul_div_cancel_right₀ _ hden0] at h2
        refine h2.congr' (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [slope_def_field, sub_zero, zero_mul, sub_self]
        rw [div_div]
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      simp only [Φ, ite_eq_right hz]
    have hΦ_at0 : ContinuousAt (Φ h) 0 := by
      rw [continuousAt_iff_punctured_nhds, show Φ h 0 = deriv f 0 by simp [Φ]]
      exact hΦ_t0
    have hΦ_cont : ContinuousOn (Φ h) (closedBall (0 : ℂ) 1) := by
      intro z hz
      rcases eq_or_ne z 0 with rfl | hz0
      · exact hΦ_at0.continuousWithinAt
      · have hnum : ContinuousOn (fun w ↦ f (w * Complex.exp (Complex.I * (h : ℂ))) - f w)
            (closedBall (0 : ℂ) 1) :=
          (hfc.comp (continuous_id.mul continuous_const).continuousOn fun w hw ↦ by
            change w * Complex.exp (Complex.I * (h : ℂ)) ∈ closedBall (0 : ℂ) 1
            rw [mem_closedBall_zero_iff, norm_mul, norm_exp_I_mul_kw, mul_one]
            exact mem_closedBall_zero_iff.mp hw).sub hfc
        have hden : ContinuousOn (fun w ↦ w * (Complex.exp (Complex.I * (h : ℂ)) - 1))
            (closedBall (0 : ℂ) 1) := (continuous_id.mul continuous_const).continuousOn
        have hquot := (hnum z hz).div (hden z hz) (mul_ne_zero hz0 hden0)
        refine hquot.congr_of_eventuallyEq ?_ (by simp [Φ, hz0])
        filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hz0)] with w
          (hw : w ≠ 0)
        simp only [Φ, ite_eq_right hw]; rfl
    have hΦ_diff : DifferentiableOn ℂ (Φ h) (ball (0 : ℂ) 1) := by
      have hdiff_punct : DifferentiableOn ℂ (Φ h) (ball (0 : ℂ) 1 \ {0}) := by
        have hnum : DifferentiableOn ℂ (fun w ↦ f (w * Complex.exp (Complex.I * (h : ℂ))) - f w)
            (ball (0 : ℂ) 1) :=
          (hfd.comp (differentiableOn_id.mul (differentiableOn_const _)) fun w hw ↦ by
            change w * Complex.exp (Complex.I * (h : ℂ)) ∈ ball (0 : ℂ) 1
            rw [mem_ball_zero_iff, norm_mul, norm_exp_I_mul_kw, mul_one]
            exact mem_ball_zero_iff.mp hw).sub hfd
        have hden : DifferentiableOn ℂ (fun w ↦ w * (Complex.exp (Complex.I * (h : ℂ)) - 1))
            (ball (0 : ℂ) 1) := differentiableOn_id.mul (differentiableOn_const _)
        refine ((hnum.mono sdiff_subset).div (hden.mono sdiff_subset)
          fun w hw ↦ mul_ne_zero hw.2 hden0).congr fun w hw ↦ ?_
        have hw0 : w ≠ 0 := hw.2
        simp only [Φ, ite_eq_right hw0]; rfl
      exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mp ⟨hdiff_punct, hΦ_at0⟩
    have hΦ_bnds : ∀ z ∈ closedBall (0 : ℂ) 1, cf ≤ ‖Φ h z‖ ∧ ‖Φ h z‖ ≤ Cf := by
      intro z hz
      have hnz : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 0 → cf ≤ ‖Φ h w‖ ∧ ‖Φ h w‖ ≤ Cf := by
        intro w hw hw0
        have hw'_cl : w * Complex.exp (Complex.I * (h : ℂ)) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, norm_exp_I_mul_kw, mul_one]
          exact mem_closedBall_zero_iff.mp hw
        have hbl := hfbilip _ hw'_cl _ hw
        have hdiff : w * Complex.exp (Complex.I * (h : ℂ)) - w =
            w * (Complex.exp (Complex.I * (h : ℂ)) - 1) := by ring
        rw [hdiff] at hbl
        have hden_pos : 0 < ‖w * (Complex.exp (Complex.I * (h : ℂ)) - 1)‖ :=
          norm_pos_iff.mpr (mul_ne_zero hw0 hden0)
        simp only [Φ, ite_eq_right hw0, norm_div]
        exact ⟨(le_div_iff₀ hden_pos).mpr hbl.1, (div_le_iff₀ hden_pos).mpr hbl.2⟩
      rcases eq_or_ne z 0 with rfl | hz0
      · have hseq0 : Tendsto (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 2)) atTop (nhds 0) := by
          have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
            have :=
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
            refine this.congr fun n ↦ ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
          exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).congr fun n ↦ by simp
        have hmem : ∀ n : ℕ, (1 : ℂ) / ((n : ℂ) + 2) ∈ closedBall (0 : ℂ) 1 ∧
            (1 : ℂ) / ((n : ℂ) + 2) ≠ 0 := fun n ↦ by
          have hcast : (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; rfl
          refine ⟨?_, one_div_ne_zero
            (by rw [hcast]; exact Complex.ofReal_ne_zero.mpr (by positivity))⟩
          rw [mem_closedBall_zero_iff, norm_div, norm_one, hcast, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
          linarith
        have hlim : Tendsto (fun n : ℕ ↦ ‖Φ h (1 / ((n : ℂ) + 2))‖) atTop (nhds ‖Φ h 0‖) :=
          ((hΦ_cont 0 (mem_closedBall_self zero_le_one)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq0
              (Filter.Eventually.of_forall fun n ↦ (hmem n).1))).norm
        exact ⟨ge_of_tendsto hlim
            (Filter.Eventually.of_forall fun n ↦ (hnz _ (hmem n).1 (hmem n).2).1),
          le_of_tendsto hlim
            (Filter.Eventually.of_forall fun n ↦ (hnz _ (hmem n).1 (hmem n).2).2)⟩
      · exact hnz z hz hz0
    exact ⟨hΦ_cont, hΦ_diff, hΦ_bnds⟩
  have hh_pos : ∀ n : ℕ, 0 < hseq n := fun n ↦ by dsimp [hseq]; positivity
  have hh_lt_pi : ∀ n : ℕ, hseq n < Real.pi := fun n ↦ by
    have : hseq n ≤ 1 / 2 := by
      dsimp [hseq]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [Real.pi_gt_three]
  have hh_tendsto : Tendsto hseq atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n ↦ ?_
    simp only [hseq, Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
  have hlog_seq : ∀ n : ℕ, ∃ Ln : ℂ → ℂ,
      ContinuousOn Ln (closedBall (0 : ℂ) 1) ∧
      DifferentiableOn ℂ Ln (ball (0 : ℂ) 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Complex.exp (Ln z) = Φ (hseq n) z) ∧
      Ln 0 = L 0 := fun n ↦ by
    obtain ⟨hΦc, hΦd, hΦb⟩ := hΦ_props (hseq n) (hh_pos n) (hh_lt_pi n)
    obtain ⟨L₀, hL₀c, hL₀d, hL₀e⟩ := exists_log_closedBall hΦc hΦd fun z hz ↦
      norm_pos_iff.mp (lt_of_lt_of_le hcf_pos (hΦb z hz).1)
    have hexp0 : Complex.exp (L 0 - L₀ 0) = 1 := by
      have hL0 : Complex.exp (L 0) = deriv f 0 := hLexp (mem_ball_self zero_lt_one)
      rw [Complex.exp_sub, hL0, hL₀e 0 (mem_closedBall_self zero_le_one)]
      simp [Φ, div_self (hdf_ne 0 (mem_ball_self zero_lt_one))]
    refine ⟨fun z ↦ L₀ z + (L 0 - L₀ 0), hL₀c.add continuousOn_const,
      hL₀d.add (differentiableOn_const _), fun z hz ↦ ?_, by ring⟩
    rw [Complex.exp_add, hL₀e z hz, hexp0, mul_one]
  choose Ln hLn_c hLn_d hLn_exp hLn_0 using hlog_seq
  have hLn_tendsto_ball : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ Ln n z) atTop (nhds (L z)) := by
    intro z hz
    let r : ℝ := max (1 / 2) ‖z‖
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr1 : r < 1 := max_lt (by norm_num) (mem_ball_zero_iff.mp hz)
    have hz_cl : z ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.mpr (le_max_right _ _)
    have hd2_cont : ContinuousOn (fun w ↦ ‖deriv (deriv f) w‖) (closedBall (0 : ℂ) r) :=
      (((hfd.analyticOnNhd isOpen_ball).deriv_of_isOpen isOpen_ball).deriv_of_isOpen
        isOpen_ball).continuousOn.norm.mono (closedBall_subset_ball hr1)
    obtain ⟨w₀, _, hmax2⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
      (nonempty_closedBall.mpr hr0.le) hd2_cont
    let M2 : ℝ := ‖deriv (deriv f) w₀‖ + 1
    have hM2_pos : 0 < M2 := by positivity
    have hΦ_close : ∀ n : ℕ, ∀ w ∈ closedBall (0 : ℂ) r,
        ‖Φ (hseq n) w - deriv f w‖ ≤ M2 * hseq n := by
      intro n w hw
      rcases eq_or_ne w 0 with rfl | hw0
      · simp only [Φ, ↓reduceIte, sub_self, norm_zero]; positivity
      · set w₁ := w * Complex.exp (Complex.I * (hseq n : ℂ))
        let seg : ℝ → ℂ := fun t ↦ w + (t : ℂ) * (w₁ - w)
        have hseg_cl : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ closedBall (0 : ℂ) r := fun t ht ↦ by
          rw [mem_closedBall_zero_iff]
          have heq : seg t = ((1 - t : ℝ) : ℂ) * w + (t : ℂ) * w₁ := by
            dsimp [seg]; push_cast; ring
          rw [heq]
          have hw_le : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw
          have hw₁_le : ‖w₁‖ ≤ r := by simp [w₁, hw_le]
          calc ‖((1 - t : ℝ) : ℂ) * w + (t : ℂ) * w₁‖
              ≤ ‖((1 - t : ℝ) : ℂ) * w‖ + ‖(t : ℂ) * w₁‖ := norm_add_le _ _
            _ = (1 - t) * ‖w‖ + t * ‖w₁‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
            _ ≤ (1 - t) * r + t * r := by nlinarith [ht.1, ht.2]
            _ = r := by ring
        have hdiff_seg : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv f (seg t) - deriv f w‖ ≤ M2 * ‖w₁ - w‖ := by
          intro t ht
          let ψ : ℝ → ℂ := fun u ↦ deriv f (seg u)
          have hseg_d : ∀ u : ℝ, HasDerivAt seg (w₁ - w) u := fun u ↦ by
            simpa [seg] using
              ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (w₁ - w)).const_add w
          have hψ_d : ∀ u ∈ Icc (0 : ℝ) 1,
              HasDerivAt ψ (deriv (deriv f) (seg u) * (w₁ - w)) u := fun u hu ↦ by
            have hd2 := (hdf_diff.differentiableAt
              (isOpen_ball.mem_nhds (closedBall_subset_ball hr1 (hseg_cl u hu)))).hasDerivAt
            have hc := hd2.scomp u (hseg_d u)
            simpa [ψ, Function.comp_def, smul_eq_mul, mul_comm] using hc
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := ψ) (f' := fun u ↦ deriv (deriv f) (seg u) * (w₁ - w))
            (s := Icc (0 : ℝ) 1) (C := M2 * ‖w₁ - w‖)
            (fun u hu ↦ (hψ_d u hu).hasDerivWithinAt)
            (fun u hu ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right
                ((hmax2 (hseg_cl u hu)).trans (by dsimp [M2]; linarith)) (norm_nonneg _))
            (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) ht
          have hψ0 : ψ 0 = deriv f w := by simp [ψ, seg]
          rw [hψ0, sub_zero, Real.norm_of_nonneg ht.1] at hmv
          exact hmv.trans (mul_le_of_le_one_right (by positivity) ht.2)
        let G : ℝ → ℂ := fun t ↦ f (seg t) - deriv f w * seg t
        have hseg_d : ∀ u : ℝ, HasDerivAt seg (w₁ - w) u := fun u ↦ by
          simpa [seg] using
            ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (w₁ - w)).const_add w
        have hG_d : ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivAt G ((deriv f (seg t) - deriv f w) * (w₁ - w)) t := fun t ht ↦ by
          have hf_at := (hfd.differentiableAt
            (isOpen_ball.mem_nhds (closedBall_subset_ball hr1 (hseg_cl t ht)))).hasDerivAt
          have h1 : HasDerivAt (fun u ↦ f (seg u)) (deriv f (seg t) * (w₁ - w)) t := by
            have hc := hf_at.scomp t (hseg_d t)
            simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc
          have h2 : HasDerivAt (fun u ↦ deriv f w * seg u) (deriv f w * (w₁ - w)) t :=
            (hseg_d t).const_mul (deriv f w)
          have hsub := h1.sub h2
          convert hsub using 1; ring
        have hmvG := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := G) (f' := fun t ↦ (deriv f (seg t) - deriv f w) * (w₁ - w))
          (s := Icc (0 : ℝ) 1) (C := M2 * ‖w₁ - w‖ * ‖w₁ - w‖)
          (fun t ht ↦ (hG_d t ht).hasDerivWithinAt)
          (fun t ht ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hdiff_seg t ht) (norm_nonneg _))
          (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        have hG10 : G 1 - G 0 = (f w₁ - f w) - deriv f w * (w₁ - w) := by
          simp only [G, seg, Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero,
            zero_mul, add_zero]; ring
        rw [hG10, sub_zero, norm_one, mul_one] at hmvG
        have hw1w : w₁ - w = w * (Complex.exp (Complex.I * (hseq n : ℂ)) - 1) := by dsimp [w₁]; ring
        have hden_ne : w₁ - w ≠ 0 := by
          rw [hw1w]; exact mul_ne_zero hw0 (hexp_sub_ne _ (hh_pos n) (hh_lt_pi n))
        have hΦ_sub : Φ (hseq n) w - deriv f w =
            ((f w₁ - f w) - deriv f w * (w₁ - w)) / (w₁ - w) := by
          have hΦw : Φ (hseq n) w = (f w₁ - f w) / (w₁ - w) := by
            simp only [Φ, ite_eq_right hw0, ← hw1w, w₁]
          rw [hΦw, div_sub' hden_ne]; ring
        rw [hΦ_sub, norm_div]
        have hdiv_le : ‖(f w₁ - f w) - deriv f w * (w₁ - w)‖ / ‖w₁ - w‖ ≤ M2 * ‖w₁ - w‖ := by
          rw [div_le_iff₀ (norm_pos_iff.mpr hden_ne)]; exact hmvG
        have hw1w_le : ‖w₁ - w‖ ≤ hseq n := by
          rw [hw1w, norm_mul]
          have h2 : ‖Complex.exp (Complex.I * (hseq n : ℂ)) - 1‖ ≤ hseq n := by
            simpa [abs_of_pos (hh_pos n)] using norm_exp_I_sub_le_kw (hseq n) 0
          have hw1 : ‖w‖ ≤ 1 := (mem_closedBall_zero_iff.mp hw).trans hr1.le
          exact (mul_le_of_le_one_left (norm_nonneg _) hw1).trans h2
        exact hdiv_le.trans (mul_le_mul_of_nonneg_left hw1w_le hM2_pos.le)
    obtain ⟨m_d, hm_d_pos, hm_d⟩ : ∃ m > 0, ∀ w ∈ closedBall (0 : ℂ) r, m ≤ ‖deriv f w‖ := by
      obtain ⟨w₁, hw₁, hmin⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMinOn
        (nonempty_closedBall.mpr hr0.le)
        (hdf_diff.continuousOn.norm.mono (closedBall_subset_ball hr1))
      exact ⟨‖deriv f w₁‖, norm_pos_iff.mpr (hdf_ne w₁ (closedBall_subset_ball hr1 hw₁)),
        fun w hw ↦ hmin hw⟩
    have hident_ev : ∀ᶠ n : ℕ in atTop,
        ∀ w ∈ closedBall (0 : ℂ) r, Ln n w - L w = Complex.log (Φ (hseq n) w / deriv f w) ∧
          ‖Ln n w - L w‖ ≤ (2 * M2 / m_d) * hseq n := by
      filter_upwards [(tendsto_order.mp hh_tendsto).2 (m_d / (2 * M2)) (by positivity)] with n hn
      have hratio_close : ∀ w ∈ closedBall (0 : ℂ) r,
          ‖Φ (hseq n) w / deriv f w - 1‖ ≤ (M2 / m_d) * hseq n := fun w hw ↦ by
        have hne : deriv f w ≠ 0 := hdf_ne w (closedBall_subset_ball hr1 hw)
        rw [show Φ (hseq n) w / deriv f w - 1 = (Φ (hseq n) w - deriv f w) / deriv f w by
          field_simp [hne], norm_div]
        calc ‖Φ (hseq n) w - deriv f w‖ / ‖deriv f w‖
            ≤ (M2 * hseq n) / m_d :=
              div_le_div₀ (by positivity) (hΦ_close n w hw) hm_d_pos (hm_d w hw)
          _ = (M2 / m_d) * hseq n := by ring
      have hhalf : ∀ w ∈ closedBall (0 : ℂ) r,
          ‖Φ (hseq n) w / deriv f w - 1‖ ≤ 1 / 2 := fun w hw ↦ by
        have h1 := hratio_close w hw
        have h2 : (M2 / m_d) * hseq n < (M2 / m_d) * (m_d / (2 * M2)) :=
          mul_lt_mul_of_pos_left hn (by positivity)
        have h3 : (M2 / m_d) * (m_d / (2 * M2)) = 1 / 2 := by
          field_simp [hM2_pos.ne', hm_d_pos.ne']
        linarith
      have hdiff_cont : ContinuousOn (fun w ↦ (Ln n w - L w) -
          Complex.log (Φ (hseq n) w / deriv f w)) (closedBall (0 : ℂ) r) := by
        have h1 := ((hLn_c n).mono (closedBall_subset_closedBall hr1.le)).sub
          (hLd.continuousOn.mono (closedBall_subset_ball hr1))
        have h2 : ContinuousOn (fun w ↦ Φ (hseq n) w / deriv f w) (closedBall (0 : ℂ) r) :=
          ((hΦ_props (hseq n) (hh_pos n) (hh_lt_pi n)).1.mono
            (closedBall_subset_closedBall hr1.le)).div
            (hdf_diff.continuousOn.mono (closedBall_subset_ball hr1))
            (fun w hw ↦ hdf_ne w (closedBall_subset_ball hr1 hw))
        exact h1.sub (h2.clog fun w hw ↦ (norm_log_le_two_mul_norm_sub_one (hhalf w hw)).1)
      have hexp1 : ∀ w ∈ closedBall (0 : ℂ) r,
          Complex.exp ((Ln n w - L w) - Complex.log (Φ (hseq n) w / deriv f w)) = 1 := fun w hw ↦ by
        have hne : deriv f w ≠ 0 := hdf_ne w (closedBall_subset_ball hr1 hw)
        have hΦne : Φ (hseq n) w ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le hcf_pos
            ((hΦ_props (hseq n) (hh_pos n) (hh_lt_pi n)).2.2 w
              (closedBall_subset_closedBall hr1.le hw)).1)
        have hLw : Complex.exp (L w) = deriv f w := hLexp (closedBall_subset_ball hr1 hw)
        rw [Complex.exp_sub, Complex.exp_sub, hLn_exp n w (closedBall_subset_closedBall hr1.le hw),
          hLw, Complex.exp_log (div_ne_zero hΦne hne), div_self (div_ne_zero hΦne hne)]
      have h0_eq : (Ln n 0 - L 0) - Complex.log (Φ (hseq n) 0 / deriv f 0) = 0 := by
        rw [hLn_0 n, sub_self, show Φ (hseq n) 0 = deriv f 0 by simp [Φ],
          div_self (hdf_ne 0 (mem_ball_self zero_lt_one)), Complex.log_one, sub_zero]
      intro w hw
      have hconst := TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one
        ((convex_closedBall (0 : ℂ) r).isPreconnected.image _ hdiff_cont)
        (by rintro _ ⟨u, hu, rfl⟩; exact hexp1 u hu)
        ⟨w, hw, rfl⟩ ⟨0, mem_closedBall_self hr0.le, rfl⟩
      dsimp only at hconst
      rw [h0_eq, sub_eq_zero] at hconst
      refine ⟨hconst, ?_⟩
      rw [hconst]
      calc ‖Complex.log (Φ (hseq n) w / deriv f w)‖
          ≤ 2 * ‖Φ (hseq n) w / deriv f w - 1‖ := (norm_log_le_two_mul_norm_sub_one (hhalf w hw)).2
        _ ≤ 2 * ((M2 / m_d) * hseq n) := mul_le_mul_of_nonneg_left (hratio_close w hw) zero_le_two
        _ = (2 * M2 / m_d) * hseq n := by ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by simpa using hh_tendsto.const_mul (2 * M2 / m_d))
    filter_upwards [hident_ev] with n hn
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using (hn z hz_cl).2
  exact ⟨L, Ln, cf, Cf, hcf_pos, hCf_pos, hLd, fun z hz ↦ hLexp hz,
    fun n ↦ ⟨(hΦ_props (hseq n) (hh_pos n) (hh_lt_pi n)).1,
      (hΦ_props (hseq n) (hh_pos n) (hh_lt_pi n)).2.2⟩,
    hLn_c, hLn_d, hLn_exp, hLn_0, hLn_tendsto_ball⟩

/-- Uniform convergence on `ball 0 1` and on `sphere 0 1` of the chord-difference logarithms
yields the exact Herglotz representation `L z = I * interiorHerglotz v z + (L 0).re` for a
holomorphic branch `L` of `log (deriv f)` on `ball 0 1`, where `v` is the `α`-Hölder boundary
argument of `ε * γ'(s θ) / (I * e^{iθ})`. -/
theorem chord_quotient_herglotz_ident {α : ℝ} {D : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ}
    {s : ℝ → ℝ} {ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain 1 α D)
    (hfc : ContinuousOn f (closedBall (0 : ℂ) 1)) (hfd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfbij : BijOn f (ball (0 : ℂ) 1) D) (hf_inj : InjOn f (closedBall (0 : ℂ) 1))
    (hper : Function.Periodic γ (2 * Real.pi)) (hcd : ContDiff ℝ 1 γ)
    (hreg : ∀ t : ℝ, deriv γ t ≠ 0)
    (hHγ : ∃ Hγ ≥ 0, ∀ t₁ t₂ : ℝ, ‖deriv γ t₁ - deriv γ t₂‖ ≤ Hγ * |t₁ - t₂| ^ α)
    (hε : ε = 1 ∨ ε = -1)
    (hs_γ : ∀ θ : ℝ, f (Complex.exp (Complex.I * (θ : ℂ))) = γ (s θ))
    (hs_per : ∀ θ : ℝ, s (θ + 2 * Real.pi) = s θ + ε * (2 * Real.pi))
    (hs_bilip : ∃ cs > 0, ∃ Cs > 0, ∀ θ₁ θ₂ : ℝ,
      cs * |θ₁ - θ₂| ≤ |s θ₁ - s θ₂| ∧ |s θ₁ - s θ₂| ≤ Cs * |θ₁ - θ₂|)
    (hs_mono : ∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ → 0 < ε * (s θ₂ - s θ₁)) :
    ∃ (L : ℂ → ℂ) (v : ℂ → ℝ),
      DifferentiableOn ℂ L (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Complex.exp (L z) = deriv f z) ∧
      (∀ θ : ℝ, Complex.exp (Complex.I * (v (Complex.exp (Complex.I * (θ : ℂ))) : ℂ)) =
        ((ε : ℂ) * deriv γ (s θ) / (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) /
          (‖deriv γ (s θ)‖ : ℂ)) ∧
      (∃ Hv ≥ 0, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
        |v ζ - v η| ≤ Hv * ‖ζ - η‖ ^ α) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        L z = Complex.I * interiorHerglotz (fun ζ ↦ (v ζ : ℂ)) z + ((L 0).re : ℂ)) := by
  let Φ : ℝ → ℂ → ℂ := fun h z ↦
    if z = 0 then deriv f 0
    else (f (z * Complex.exp (Complex.I * (h : ℂ))) - f z) /
      (z * (Complex.exp (Complex.I * (h : ℂ)) - 1))
  let hseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  obtain ⟨L, Ln, cf, Cf, hcf_pos, _, hLd, hLexp, hΦ_seq, hLn_c, hLn_d, hLn_exp, hLn_0,
    hLn_tendsto_ball⟩ := chord_quotient_log_seq hα0 hα1 hD hfc hfd hfbij hf_inj
  have hh_pos : ∀ n : ℕ, 0 < hseq n := fun n ↦ by dsimp [hseq]; positivity
  have hh_lt_pi : ∀ n : ℕ, hseq n < Real.pi := fun n ↦ by
    have : hseq n ≤ 1 / 2 := by
      dsimp [hseq]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [Real.pi_gt_three]
  have hh_tendsto : Tendsto hseq atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n ↦ ?_
    simp only [hseq, Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
  have hexp_sub_ne : ∀ h : ℝ, 0 < h → h < Real.pi →
      Complex.exp (Complex.I * (h : ℂ)) - 1 ≠ 0 := fun h hh0 hhπ h0 ↦ by
    have hnorm := two_div_pi_mul_abs_le_norm_exp_sub_one (t := h)
      (by rw [abs_of_pos hh0]; exact hhπ.le)
    rw [h0, norm_zero, abs_of_pos hh0] at hnorm
    nlinarith [div_pos (show (0 : ℝ) < 2 by norm_num) Real.pi_pos]
  obtain ⟨cs, hcs_pos, Cs, hCs_pos, hs_bl⟩ := hs_bilip
  obtain ⟨Hγ, hHγ0, hHγ_bnd⟩ := hHγ
  have hγ_diff : Differentiable ℝ γ := (contDiff_one_iff_deriv.mp hcd).1
  have hγ'_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hcd).2
  have hper' : Function.Periodic (deriv γ) (2 * Real.pi) := periodic_deriv_kw hper
  obtain ⟨mγ, hmγ_pos, hmγ_le⟩ : ∃ m > 0, ∀ t : ℝ, m ≤ ‖deriv γ t‖ := by
    obtain ⟨t₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr Real.two_pi_pos.le) hγ'_cont.norm.continuousOn
    refine ⟨‖deriv γ t₀‖, norm_pos_iff.mpr (hreg t₀), fun t ↦ ?_⟩
    let q : ℤ := ⌊t / (2 * Real.pi)⌋
    have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
    have hpt : deriv γ t = deriv γ (t - q * (2 * Real.pi)) := by
      simpa [sub_eq_add_neg, mul_comm] using (hper'.int_mul (-q) t).symm
    rw [hpt]; exact hmin ⟨by linarith, by linarith⟩
  -- Step 5: Uniform convergence of unit boundary direction `U_n(ζ) → U(ζ)` on `sphere 0 1`!
  have hs_shift_int : ∀ (θ : ℝ) (k : ℤ),
      s (θ + k * (2 * Real.pi)) = s θ + (k : ℝ) * ε * (2 * Real.pi) := by
    intro θ k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast at ih ⊢
      rw [show θ + ((n : ℝ) + 1) * (2 * Real.pi) = (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi
        by ring, hs_per, ih]; ring
    | pred n ih =>
      push_cast at ih ⊢
      have h1 := hs_per (θ + (-(n : ℝ) - 1) * (2 * Real.pi))
      rw [show θ + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
        θ + (-(n : ℝ)) * (2 * Real.pi) by ring] at h1
      rw [ih] at h1; linarith
  have hγ'_s_per : ∀ (θ : ℝ) (k : ℤ), deriv γ (s (θ + k * (2 * Real.pi))) = deriv γ (s θ) := by
    intro θ k
    rw [hs_shift_int]
    rcases hε with rfl | rfl
    · simpa [mul_comm] using hper'.int_mul k (s θ)
    · simpa [mul_comm, mul_neg, neg_mul] using hper'.int_mul (-k) (s θ)
  let U : ℂ → ℂ := fun ζ ↦
    let θ := Complex.arg ζ
    ((ε : ℂ) * deriv γ (s θ) / (Complex.I * ζ)) / (‖deriv γ (s θ)‖ : ℂ)
  have hU_exp : ∀ θ : ℝ, U (Complex.exp (Complex.I * (θ : ℂ))) =
      ((ε : ℂ) * deriv γ (s θ) / (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) /
        (‖deriv γ (s θ)‖ : ℂ) := by
    intro θ
    set ζ := Complex.exp (Complex.I * (θ : ℂ))
    have harg : Complex.exp (Complex.I * (Complex.arg ζ : ℂ)) = ζ := by
      have h := Complex.norm_mul_exp_arg_mul_I ζ
      rw [show ‖ζ‖ = 1 from norm_exp_I_mul_kw θ, Complex.ofReal_one, one_mul, mul_comm] at h
      exact h
    have hsub : Complex.exp (Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ) =
        Complex.I * (Complex.arg ζ : ℂ) - Complex.I * (θ : ℂ) by push_cast; ring,
        Complex.exp_sub, harg, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hsub
    have hdiff : Complex.arg ζ = θ + k * (2 * Real.pi) := by
      have hk' : Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ) =
          Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hk]; push_cast; ring
      have := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hk')
      linarith
    dsimp [U]; rw [hdiff, hγ'_s_per θ k]
  have hε_norm : ‖(ε : ℂ)‖ = 1 := by
    rcases hε with rfl | rfl <;> simp
  have hU_norm : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖U ζ‖ = 1 := by
    intro ζ hζ
    obtain ⟨θ, rfl⟩ := exists_exp_I_eq_kw hζ
    rw [hU_exp, norm_div, norm_div, norm_mul, norm_mul, hε_norm, Complex.norm_I, norm_exp_I_mul_kw,
      one_mul, one_mul, div_one, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_pos_iff.mpr (hreg (s θ))).ne']
  -- Uniform convergence of `Φ(h_n, ζ) / ‖Φ(h_n, ζ)‖ → U ζ` on `sphere 0 1`!
  have hU_unif_conv : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ζ ∈ sphere (0 : ℂ) 1,
      ‖Φ (hseq n) ζ / (‖Φ (hseq n) ζ‖ : ℂ) - U ζ‖ < δ := by
    intro δ hδ
    -- Let `A(n, θ) = (γ(s(θ+h_n)) - γ(s θ)) / (s(θ+h_n) - s θ)` (within `Hγ * (Cs * h_n)^α`
    -- of `γ'(s θ)`) and `B(n) = (e^{ih_n} - 1) / (i * h_n)` (within `h_n` of `1`).
    -- Since `ε * (s(θ+h_n) - s θ) / h_n > 0`, normalizing eliminates `|s(θ+h_n) - s θ| / h_n`.
    let R_bnd : ℝ := (2 * Hγ * Cs ^ α / mγ + 4) + 1
    have hR_pos : 0 < R_bnd := by positivity
    have hpow_t : Tendsto (fun n : ℕ ↦ (hseq n) ^ α) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ x ^ α) (nhdsWithin 0 (Ici 0)) (nhds (0 ^ α)) :=
        (Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).continuousWithinAt.tendsto
      rw [Real.zero_rpow hα0.ne'] at h0
      exact h0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_tendsto
        (Filter.Eventually.of_forall fun n ↦ (hh_pos n).le))
    have hcomb_t : Tendsto (fun n : ℕ ↦ (2 * Hγ * Cs ^ α / mγ) * (hseq n) ^ α + 4 * hseq n)
        atTop (nhds 0) := by
      simpa using (hpow_t.const_mul (2 * Hγ * Cs ^ α / mγ)).add (hh_tendsto.const_mul 4)
    have hev : ∀ᶠ n : ℕ in atTop,
        (2 * Hγ * Cs ^ α / mγ) * (hseq n) ^ α + 4 * hseq n < min δ (1 / 2) ∧
        hseq n < 1 / 4 :=
      ((tendsto_order.mp hcomb_t).2 (min δ (1 / 2)) (lt_min hδ (by norm_num))).and
        ((tendsto_order.mp hh_tendsto).2 (1 / 4) (by norm_num))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn ζ hζ ↦ ?_⟩
    obtain ⟨θ, rfl⟩ := exists_exp_I_eq_kw hζ
    have ⟨hsmall, hh4⟩ := hN n hn
    set h := hseq n
    have hh0 : 0 < h := hh_pos n
    have hΔs_pos : 0 < ε * (s (θ + h) - s θ) := hs_mono θ (θ + h) (by linarith)
    have hΔs_ne : s (θ + h) - s θ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hΔs_pos; exact lt_irrefl 0 hΔs_pos
    have hΔs_abs : |s (θ + h) - s θ| = ε * (s (θ + h) - s θ) := by
      rcases hε with rfl | rfl
      · rw [one_mul] at hΔs_pos ⊢; exact abs_of_pos hΔs_pos
      · have hneg : s (θ + h) - s θ < 0 := by linarith
        rw [abs_of_neg hneg]; ring
    have hΔs_le : |s (θ + h) - s θ| ≤ Cs * h := by
      have := (hs_bl (θ + h) θ).2
      rwa [add_sub_cancel_left, abs_of_pos hh0] at this
    -- Bound `‖A - γ'(s θ)‖ ≤ Hγ * (Cs * h)^α` where `A = (γ(s(θ+h)) - γ(s θ)) / (s(θ+h) - s θ)`.
    let A : ℂ := (γ (s (θ + h)) - γ (s θ)) / ((s (θ + h) - s θ : ℝ) : ℂ)
    have hA_close : ‖A - deriv γ (s θ)‖ ≤ Hγ * Cs ^ α * h ^ α := by
      let G : ℝ → ℂ := fun t ↦ γ t - ((t : ℂ) * deriv γ (s θ))
      have hG_d : ∀ t : ℝ, HasDerivAt G (deriv γ t - deriv γ (s θ)) t := fun t ↦
        (hγ_diff t).hasDerivAt.sub
          (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (deriv γ (s θ)))
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := G)
        (s := segment ℝ (s θ) (s (θ + h)))
        (C := Hγ * |s (θ + h) - s θ| ^ α)
        (fun t _ ↦ (hG_d t).differentiableAt)
        (fun t ht ↦ by
          rw [(hG_d t).deriv]
          obtain ⟨a, b, ha, hb, hab, rfl⟩ := ht
          have ht_le : |a • s θ + b • s (θ + h) - s θ| ≤ |s (θ + h) - s θ| := by
            have : a • s θ + b • s (θ + h) - s θ = b * (s (θ + h) - s θ) := by
              simp only [smul_eq_mul]; rw [show a = 1 - b by linarith]; ring
            rw [this, abs_mul, abs_of_nonneg hb]
            exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
          exact (hHγ_bnd _ _).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) ht_le hα0.le) hHγ0))
        (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      have hG_sub : G (s (θ + h)) - G (s θ) =
          (γ (s (θ + h)) - γ (s θ)) - ((s (θ + h) - s θ : ℝ) : ℂ) * deriv γ (s θ) := by
        dsimp [G]; push_cast; ring
      rw [hG_sub, Real.norm_eq_abs] at hmv
      have hA_sub : A - deriv γ (s θ) =
          ((γ (s (θ + h)) - γ (s θ)) - ((s (θ + h) - s θ : ℝ) : ℂ) * deriv γ (s θ)) /
            ((s (θ + h) - s θ : ℝ) : ℂ) := by
        dsimp [A]
        rw [div_sub' (Complex.ofReal_ne_zero.mpr hΔs_ne)]
      have hA_norm : ‖A - deriv γ (s θ)‖ =
          ‖(γ (s (θ + h)) - γ (s θ)) - ((s (θ + h) - s θ : ℝ) : ℂ) * deriv γ (s θ)‖ /
            |s (θ + h) - s θ| := by
        rw [hA_sub, norm_div, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖(γ (s (θ + h)) - γ (s θ)) - ((s (θ + h) - s θ : ℝ) : ℂ) * deriv γ (s θ)‖ /
          |s (θ + h) - s θ| ≤ Hγ * |s (θ + h) - s θ| ^ α := by
        rw [div_le_iff₀ (abs_pos.mpr hΔs_ne)]; exact hmv
      calc ‖A - deriv γ (s θ)‖
          ≤ Hγ * |s (θ + h) - s θ| ^ α := hA_norm.le.trans h1
        _ ≤ Hγ * (Cs * h) ^ α := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) hΔs_le hα0.le) hHγ0
        _ = Hγ * Cs ^ α * h ^ α := by rw [Real.mul_rpow hCs_pos.le hh0.le]; ring
    -- Bound `‖B - 1‖ ≤ h` where `B = (exp(I * h) - 1) / (I * h)`.
    let B : ℂ := (Complex.exp (Complex.I * (h : ℂ)) - 1) / (Complex.I * (h : ℂ))
    have hB_close : ‖B - 1‖ ≤ h := by
      let gB : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ)) - Complex.I * (t : ℂ)
      have hgB_d : ∀ t : ℝ,
          HasDerivAt gB (Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1)) t := by
        intro t
        have h1 := hasDerivAt_exp_I_mul_kw t
        have h2 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
        have hsub := h1.sub h2
        convert hsub using 1; ring
      have hmvB := Convex.norm_image_sub_le_of_norm_deriv_le (f := gB) (s := Icc (0 : ℝ) h)
        (C := h) (fun t _ ↦ (hgB_d t).differentiableAt)
        (fun t ht ↦ by
          rw [(hgB_d t).deriv, norm_mul, Complex.norm_I, one_mul]
          have := norm_exp_I_sub_le_kw t 0
          simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero,
            abs_of_nonneg ht.1] at this
          exact this.trans ht.2)
        (convex_Icc 0 h) (left_mem_Icc.mpr hh0.le) (right_mem_Icc.mpr hh0.le)
      have hgB10 : gB h - gB 0 = (Complex.exp (Complex.I * (h : ℂ)) - 1) - Complex.I * (h : ℂ) := by
        simp [gB]; ring
      rw [hgB10, sub_zero, Real.norm_of_nonneg hh0.le] at hmvB
      have hB_sub : B - 1 = ((Complex.exp (Complex.I * (h : ℂ)) - 1) - Complex.I * (h : ℂ)) /
          (Complex.I * (h : ℂ)) := by
        dsimp [B]
        rw [div_sub_one (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh0.ne'))]
      rw [hB_sub, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hh0.le, div_le_iff₀ hh0]
      exact hmvB
    -- Express `Φ h (exp(I*θ))` in terms of `A`, `B`, and positive scalar `ρ`.
    let ρ : ℝ := (ε * (s (θ + h) - s θ)) / h
    have hρ_pos : 0 < ρ := div_pos hΔs_pos hh0
    have hΦ_eq : Φ h (Complex.exp (Complex.I * (θ : ℂ))) =
        (ρ : ℂ) * ((ε : ℂ) * A / (Complex.I * Complex.exp (Complex.I * (θ : ℂ)) * B)) := by
      have hexp_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      have hexp_add : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (h : ℂ)) =
          Complex.exp (Complex.I * ((θ + h : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hε2 : (ε : ℂ) * (ε : ℂ) = 1 := by rcases hε with rfl | rfl <;> simp
      simp only [Φ, ite_eq_right hexp_ne, hexp_add, hs_γ]
      dsimp [ρ, A, B]
      have h1 : ((ε * (s (θ + h) - s θ) / h : ℝ) : ℂ) =
          (ε : ℂ) * ((s (θ + h) - s θ : ℝ) : ℂ) / (h : ℂ) := by push_cast; ring
      rw [h1]
      have hden1 : Complex.exp (Complex.I * (h : ℂ)) - 1 ≠ 0 := hexp_sub_ne h hh0 (hh_lt_pi n)
      have hden2 : ((s (θ + h) - s θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔs_ne
      have hden3 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
      field_simp [hexp_ne, hden1, hden2, hden3, Complex.I_ne_zero]
      rcases hε with rfl | rfl <;> norm_num
    -- Cancel positive real factor `ρ` when normalizing!
    let W : ℂ := (ε : ℂ) * A / (Complex.I * Complex.exp (Complex.I * (θ : ℂ)) * B)
    let W₀ : ℂ := (ε : ℂ) * deriv γ (s θ) / (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))
    have hnorm_eq : Φ h (Complex.exp (Complex.I * (θ : ℂ))) /
        (‖Φ h (Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ) = W / (‖W‖ : ℂ) := by
      rw [hΦ_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, Complex.ofReal_mul]
      rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')]
    have hW0_norm : ‖W₀‖ = ‖deriv γ (s θ)‖ := by
      dsimp [W₀]
      rw [norm_div, norm_mul, norm_mul, hε_norm, Complex.norm_I, norm_exp_I_mul_kw,
        one_mul, one_mul, div_one]
    have hU_eq : U (Complex.exp (Complex.I * (θ : ℂ))) = W₀ / (‖W₀‖ : ℂ) := by
      rw [hU_exp, hW0_norm]
    rw [hnorm_eq, hU_eq]
    -- Use elementary inequality `‖W / ‖W‖ - W₀ / ‖W₀‖‖ ≤ 2 * ‖W - W₀‖ / ‖W₀‖`!
    have hunit_diff : ∀ (a b : ℂ), a ≠ 0 → b ≠ 0 →
        ‖a / (‖a‖ : ℂ) - b / (‖b‖ : ℂ)‖ ≤ 2 * ‖a - b‖ / ‖b‖ := fun a b ha hb ↦ by
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      have heq : a / (‖a‖ : ℂ) - b / (‖b‖ : ℂ) =
          (a - b) / (‖b‖ : ℂ) + a * (((‖b‖ - ‖a‖ : ℝ) : ℂ) / ((‖a‖ : ℂ) * (‖b‖ : ℂ))) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha_pos.ne',
          Complex.ofReal_ne_zero.mpr hb_pos.ne']; ring
      rw [heq]
      have h1 : ‖(a - b) / (‖b‖ : ℂ)‖ = ‖a - b‖ / ‖b‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb_pos.le]
      have h2 : ‖a * (((‖b‖ - ‖a‖ : ℝ) : ℂ) / ((‖a‖ : ℂ) * (‖b‖ : ℂ)))‖ ≤ ‖a - b‖ / ‖b‖ := by
        rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg hb_pos.le,
          mul_div_assoc', mul_div_mul_left _ _ ha_pos.ne']
        exact div_le_div_of_nonneg_right
          (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b) hb_pos.le
      calc ‖(a - b) / (‖b‖ : ℂ) + a * (((‖b‖ - ‖a‖ : ℝ) : ℂ) / ((‖a‖ : ℂ) * (‖b‖ : ℂ)))‖
          ≤ ‖(a - b) / (‖b‖ : ℂ)‖ + ‖a * (((‖b‖ - ‖a‖ : ℝ) : ℂ) / ((‖a‖ : ℂ) * (‖b‖ : ℂ)))‖ :=
            norm_add_le _ _
        _ ≤ ‖a - b‖ / ‖b‖ + ‖a - b‖ / ‖b‖ := by linarith
        _ = 2 * ‖a - b‖ / ‖b‖ := by ring
    have hW0_ne : W₀ ≠ 0 := by
      rw [← norm_pos_iff, hW0_norm]; exact norm_pos_iff.mpr (hreg (s θ))
    have hB_ge : 3 / 4 ≤ ‖B‖ := by
      have := norm_sub_norm_le 1 B
      rw [norm_one, norm_sub_rev] at this; linarith
    have hB_ne : B ≠ 0 := norm_pos_iff.mp (by linarith)
    have hA_ne : A ≠ 0 := by
      have h1 : (2 * Hγ * Cs ^ α / mγ) * h ^ α < 1 / 2 := by
        have : 0 ≤ 4 * h := by positivity
        linarith [(min_le_right δ (1 / 2)).trans' hsmall.le]
      have h2 : Hγ * Cs ^ α * h ^ α < mγ / 4 := by
        have hmul := mul_lt_mul_of_pos_right h1 hmγ_pos
        have hcancel : (2 * Hγ * Cs ^ α / mγ) * h ^ α * mγ = 2 * (Hγ * Cs ^ α * h ^ α) := by
          field_simp [hmγ_pos.ne']
        rw [hcancel] at hmul; linarith
      have h3 := norm_sub_norm_le (deriv γ (s θ)) A
      rw [norm_sub_rev] at h3
      have h4 := hmγ_le (s θ)
      exact norm_pos_iff.mp (by linarith)
    -- Multiplicative split: `W / ‖W‖ = (u_dir * (A / ‖A‖)) * ((‖B‖ : ℂ) / B)`!
    let u_dir : ℂ := (ε : ℂ) / (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))
    have hu_dir_norm : ‖u_dir‖ = 1 := by
      dsimp [u_dir]; rw [norm_div, norm_mul, hε_norm, Complex.norm_I, norm_exp_I_mul_kw]; norm_num
    have hW_split : W / (‖W‖ : ℂ) = u_dir * (A / (‖A‖ : ℂ)) * ((‖B‖ : ℂ) / B) := by
      have hW_eq : W = u_dir * A / B := by dsimp [W, u_dir]; ring_nf
      have hWn : ‖W‖ = ‖A‖ / ‖B‖ := by rw [hW_eq, norm_div, norm_mul, hu_dir_norm, one_mul]
      rw [hWn, hW_eq, Complex.ofReal_div]
      have hAn : (‖A‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hA_ne).ne'
      have hBn : (‖B‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hB_ne).ne'
      field_simp [hB_ne, hAn, hBn]
    have hW0_split : W₀ / (‖W₀‖ : ℂ) = u_dir * (deriv γ (s θ) / (‖deriv γ (s θ)‖ : ℂ)) := by
      rw [hW0_norm]; dsimp [W₀, u_dir]; ring
    rw [hW_split, hW0_split]
    have htri : ‖u_dir * (A / (‖A‖ : ℂ)) * ((‖B‖ : ℂ) / B) -
          u_dir * (deriv γ (s θ) / (‖deriv γ (s θ)‖ : ℂ))‖ ≤
        ‖A / (‖A‖ : ℂ) - deriv γ (s θ) / (‖deriv γ (s θ)‖ : ℂ)‖ +
        ‖(‖B‖ : ℂ) / B - 1‖ := by
      have hre : u_dir * (A / (‖A‖ : ℂ)) * ((‖B‖ : ℂ) / B) -
          u_dir * (deriv γ (s θ) / (‖deriv γ (s θ)‖ : ℂ)) =
          u_dir * (A / (‖A‖ : ℂ)) * ((‖B‖ : ℂ) / B - 1) +
          u_dir * (A / (‖A‖ : ℂ) - deriv γ (s θ) / (‖deriv γ (s θ)‖ : ℂ)) := by ring
      rw [hre]
      have h1 := norm_add_le
        (u_dir * (A / (‖A‖ : ℂ)) * ((‖B‖ : ℂ) / B - 1))
        (u_dir * (A / (‖A‖ : ℂ) - deriv γ (s θ) / (‖deriv γ (s θ)‖ : ℂ)))
      have h2 : ‖u_dir * (A / (‖A‖ : ℂ))‖ = 1 := by
        rw [norm_mul, hu_dir_norm, one_mul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_pos_iff.mpr hA_ne).ne']
      rw [norm_mul, h2, one_mul, norm_mul, hu_dir_norm, one_mul] at h1
      linarith
    have hpartA : ‖A / (‖A‖ : ℂ) - deriv γ (s θ) / (‖deriv γ (s θ)‖ : ℂ)‖ ≤
        (2 * Hγ * Cs ^ α / mγ) * h ^ α := by
      calc ‖A / (‖A‖ : ℂ) - deriv γ (s θ) / (‖deriv γ (s θ)‖ : ℂ)‖
          ≤ 2 * ‖A - deriv γ (s θ)‖ / ‖deriv γ (s θ)‖ :=
            hunit_diff A (deriv γ (s θ)) hA_ne (hreg (s θ))
        _ ≤ 2 * (Hγ * Cs ^ α * h ^ α) / mγ :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hA_close zero_le_two)
              hmγ_pos (hmγ_le (s θ))
        _ = (2 * Hγ * Cs ^ α / mγ) * h ^ α := by ring
    have hpartB : ‖(‖B‖ : ℂ) / B - 1‖ ≤ 4 * h := by
      have h1 : ‖(‖B‖ : ℂ) / B - 1‖ = ‖B / (‖B‖ : ℂ) - 1‖ := by
        have heq : (‖B‖ : ℂ) / B - 1 = -(((‖B‖ : ℂ) / B) * (B / (‖B‖ : ℂ) - 1)) := by
          have hBn : (‖B‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hB_ne).ne'
          field_simp [hB_ne, hBn]; ring
        rw [heq, norm_neg, norm_mul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_pos_iff.mpr hB_ne).ne', one_mul]
      rw [h1]
      have h2 := hunit_diff B 1 hB_ne one_ne_zero
      simp only [norm_one, Complex.ofReal_one, div_one] at h2
      linarith
    calc ‖u_dir * (A / (‖A‖ : ℂ)) * ((‖B‖ : ℂ) / B) -
          u_dir * (deriv γ (s θ) / (‖deriv γ (s θ)‖ : ℂ))‖
        ≤ (2 * Hγ * Cs ^ α / mγ) * h ^ α + 4 * h := htri.trans (add_le_add hpartA hpartB)
      _ < min δ (1 / 2) := hsmall
      _ ≤ δ := min_le_left _ _
  -- Step 6: Extract `v : ℂ → ℝ` as the uniform limit of `Im (Ln n ζ)` on `sphere 0 1`.
  -- For `n ≥ N₀`, `‖U_n ζ / U_{N₀} ζ - 1‖ ≤ 1/2`, so `Im(Ln n) - Im(Ln N₀)` differs from
  -- `Im(log(U_n / U_{N₀}))` by `2π * k_n`; the mean-value identity at `0` forces `k_n = 0`.
  obtain ⟨N₀, hN₀⟩ := hU_unif_conv (1 / 4) (by norm_num)
  have hUn_eq : ∀ (n : ℕ) (ζ : ℂ), ζ ∈ sphere (0 : ℂ) 1 →
      Complex.exp (Complex.I * ((Ln n ζ).im : ℂ)) =
        Φ (hseq n) ζ / (‖Φ (hseq n) ζ‖ : ℂ) := fun n ζ hζ ↦ by
    have h1 : Complex.exp (Ln n ζ) = Φ (hseq n) ζ :=
      hLn_exp n ζ (sphere_subset_closedBall hζ)
    have hnorm : ‖Φ (hseq n) ζ‖ = Real.exp (Ln n ζ).re := by rw [← h1, Complex.norm_exp]
    rw [hnorm, ← h1, Complex.ofReal_exp, ← Complex.exp_sub]
    congr 1
    apply Complex.ext <;> simp
  -- Define `v(ζ) := (Ln N₀ ζ).im + (Complex.log (U ζ / U_{N₀} ζ)).im`!
  let U0 : ℂ → ℂ := fun ζ ↦ Φ (hseq N₀) ζ / (‖Φ (hseq N₀) ζ‖ : ℂ)
  have hU0_norm : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖U0 ζ‖ = 1 := fun ζ hζ ↦ by
    dsimp [U0]; rw [← hUn_eq N₀ ζ hζ, norm_exp_I_mul_kw]
  have hU_close_U0 : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖U ζ / U0 ζ - 1‖ < 1 / 4 := fun ζ hζ ↦ by
    have hne : U0 ζ ≠ 0 := norm_pos_iff.mp (by rw [hU0_norm ζ hζ]; exact one_pos)
    rw [show U ζ / U0 ζ - 1 = (U ζ - U0 ζ) / U0 ζ by field_simp [hne], norm_div, hU0_norm ζ hζ,
      div_one, norm_sub_rev]
    exact hN₀ N₀ le_rfl ζ hζ
  let v : ℂ → ℝ := fun ζ ↦ (Ln N₀ ζ).im + (Complex.log (U ζ / U0 ζ)).im
  have hv_exp : ∀ ζ ∈ sphere (0 : ℂ) 1, Complex.exp (Complex.I * (v ζ : ℂ)) = U ζ := fun ζ hζ ↦ by
    have hne0 : U0 ζ ≠ 0 := norm_pos_iff.mp (by rw [hU0_norm ζ hζ]; exact one_pos)
    have hneU : U ζ ≠ 0 := norm_pos_iff.mp (by rw [hU_norm ζ hζ]; exact one_pos)
    have hdiv_norm : ‖U ζ / U0 ζ‖ = 1 := by rw [norm_div, hU_norm ζ hζ, hU0_norm ζ hζ, div_one]
    have hre0 : (Complex.log (U ζ / U0 ζ)).re = 0 := by
      rw [Complex.log_re, hdiv_norm, Real.log_one]
    have hlog_eq : Complex.I * ((Complex.log (U ζ / U0 ζ)).im : ℂ) = Complex.log (U ζ / U0 ζ) := by
      apply Complex.ext <;> simp [hre0]
    dsimp [v]
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, hUn_eq N₀ ζ hζ, hlog_eq,
      Complex.exp_log (div_ne_zero hneU hne0)]
    exact mul_div_cancel₀ _ hne0
  -- Herglotz formula for `-I * Ln n` on `ball 0 1`!
  have hHerglotz_n : ∀ (n : ℕ) (z : ℂ), z ∈ ball (0 : ℂ) 1 →
      Ln n z = Complex.I * interiorHerglotz (fun ζ ↦ ((Ln n ζ).im : ℂ)) z + ((L 0).re : ℂ) := by
    intro n z hz
    have hdiff : DiffContOnCl ℂ (fun w ↦ -Complex.I * Ln n w) (ball (0 : ℂ) 1) := by
      refine ⟨(differentiableOn_const (-Complex.I)).mul (hLn_d n), ?_⟩
      rw [closure_ball 0 one_ne_zero]
      exact continuousOn_const.mul (hLn_c n)
    have hH := hdiff.circleAverage_herglotzRieszKernel_smul_re_add hz
    have hre : ∀ ζ : ℂ, (-Complex.I * Ln n ζ).re = (Ln n ζ).im := fun ζ ↦ by simp
    have him0 : (-Complex.I * Ln n 0).im = -(L 0).re := by rw [hLn_0 n]; simp
    simp_rw [hre] at hH
    rw [him0, ← interiorHerglotz_eq_circleAverage] at hH
    have hmul := congrArg (fun w : ℂ ↦ Complex.I * w) hH
    have hmul_rhs : Complex.I * (-Complex.I * Ln n z) = Ln n z := by
      calc Complex.I * (-Complex.I * Ln n z) = -(Complex.I * Complex.I) * Ln n z := by ring
        _ = Ln n z := by rw [Complex.I_mul_I]; ring
    have hconst : Complex.I * ((-(L 0).re : ℝ) * Complex.I) = ((L 0).re : ℂ) := by
      push_cast
      calc Complex.I * (-(L 0).re * Complex.I) = -(L 0).re * (Complex.I * Complex.I) := by ring
        _ = (L 0).re := by rw [Complex.I_mul_I]; ring
    rw [mul_add, hmul_rhs, hconst] at hmul
    exact hmul.symm
  -- Mean value at `z = 0`: `(2 * π)⁻¹ * ∫ θ in 0..2π, (Ln n (e^{iθ})).im = (L 0).im`!
  have hmean_im : ∀ n : ℕ,
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im =
          (L 0).im := fun n ↦ by
    have h0 := hHerglotz_n n 0 (mem_ball_self zero_lt_one)
    rw [hLn_0 n, interiorHerglotz_def] at h0
    have hsimp : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im : ℂ) *
          ((Complex.exp (Complex.I * (θ : ℂ)) + 0) / (Complex.exp (Complex.I * (θ : ℂ)) - 0)) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [add_zero, sub_zero, div_self (Complex.exp_ne_zero _), mul_one]
    rw [hsimp] at h0
    have him := congrArg Complex.im h0
    simp only [add_im, Complex.ofReal_im, add_zero, mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add] at him
    have hcast : ((2 * Real.pi : ℂ)⁻¹ *
        ((∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im : ℝ) : ℂ)).re =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im := by
      rw [show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hcast] at him
    exact him.symm
  -- Uniform convergence `|(Ln n ζ).im - v ζ| → 0` on `sphere 0 1`!
  have hv_unif : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ζ ∈ sphere (0 : ℂ) 1,
      |(Ln n ζ).im - v ζ| < δ := by
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := hU_unif_conv (min (δ / 2) (1 / 4)) (lt_min (half_pos hδ) (by norm_num))
    refine ⟨max N₀ N₁, fun n hn ζ hζ ↦ ?_⟩
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
    -- Compare `Ln n` with `Ln N₀` on `sphere 0 1`!
    let R : ℂ → ℂ := fun w ↦ (Φ (hseq n) w / (‖Φ (hseq n) w‖ : ℂ)) / U0 w
    have hR_close : ∀ w ∈ sphere (0 : ℂ) 1, ‖R w - 1‖ < 1 / 2 := fun w hw ↦ by
      have hne0 : U0 w ≠ 0 := norm_pos_iff.mp (by rw [hU0_norm w hw]; exact one_pos)
      have heq : R w - 1 = (Φ (hseq n) w / (‖Φ (hseq n) w‖ : ℂ) - U0 w) / U0 w := by
        dsimp [R]; field_simp [hne0]
      rw [heq, norm_div, hU0_norm w hw, div_one]
      have h1 := hN₀ n hn0 w hw
      have h2 := hN₀ N₀ le_rfl w hw
      have htri := norm_add_le (Φ (hseq n) w / (‖Φ (hseq n) w‖ : ℂ) - U w) (U w - U0 w)
      rw [sub_add_sub_cancel, norm_sub_rev (U w) (U0 w)] at htri
      linarith
    have hR_cont : ContinuousOn R (sphere (0 : ℂ) 1) := by
      have hΦn_c := (hΦ_seq n).1.mono sphere_subset_closedBall
      have hΦ0_c := (hΦ_seq N₀).1.mono sphere_subset_closedBall
      have hUn_c : ContinuousOn (fun w ↦ Φ (hseq n) w / (‖Φ (hseq n) w‖ : ℂ)) (sphere (0 : ℂ) 1) :=
        hΦn_c.div (Complex.continuous_ofReal.comp_continuousOn hΦn_c.norm) fun w hw ↦
          Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hcf_pos
            ((hΦ_seq n).2 w (sphere_subset_closedBall hw)).1).ne'
      have hU0_c : ContinuousOn U0 (sphere (0 : ℂ) 1) :=
        hΦ0_c.div (Complex.continuous_ofReal.comp_continuousOn hΦ0_c.norm) fun w hw ↦
          Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hcf_pos
            ((hΦ_seq N₀).2 w (sphere_subset_closedBall hw)).1).ne'
      exact hUn_c.div hU0_c fun w hw ↦ norm_pos_iff.mp (by rw [hU0_norm w hw]; exact one_pos)
    have hdiff_const : ∀ w ∈ sphere (0 : ℂ) 1,
        Complex.I * (((Ln n w).im - (Ln N₀ w).im - (Complex.log (R w)).im : ℝ) : ℂ) =
        Complex.I * (((Ln n 1).im - (Ln N₀ 1).im - (Complex.log (R 1)).im : ℝ) : ℂ) := by
      have hexp1 : ∀ w ∈ sphere (0 : ℂ) 1,
          Complex.exp (Complex.I *
            (((Ln n w).im - (Ln N₀ w).im - (Complex.log (R w)).im : ℝ) : ℂ)) = 1 := by
        intro w hw
        have hR_norm : ‖R w‖ = 1 := by
          dsimp [R]; rw [norm_div, ← hUn_eq n w hw, norm_exp_I_mul_kw, hU0_norm w hw, div_one]
        have hR_ne : R w ≠ 0 := norm_pos_iff.mp (by rw [hR_norm]; exact one_pos)
        have hre0 : (Complex.log (R w)).re = 0 := by rw [Complex.log_re, hR_norm, Real.log_one]
        have hlog_eq : Complex.I * ((Complex.log (R w)).im : ℂ) = Complex.log (R w) := by
          apply Complex.ext <;> simp [hre0]
        rw [show Complex.I * (((Ln n w).im - (Ln N₀ w).im - (Complex.log (R w)).im : ℝ) : ℂ) =
          (Complex.I * ((Ln n w).im : ℂ) - Complex.I * ((Ln N₀ w).im : ℂ)) -
            Complex.I * ((Complex.log (R w)).im : ℂ) by push_cast; ring,
          Complex.exp_sub, Complex.exp_sub, hUn_eq n w hw, hUn_eq N₀ w hw, hlog_eq,
          Complex.exp_log hR_ne, div_self hR_ne]
      have hcont_im : ContinuousOn (fun w ↦
          Complex.I * (((Ln n w).im - (Ln N₀ w).im - (Complex.log (R w)).im : ℝ) : ℂ))
          (sphere (0 : ℂ) 1) := by
        have h1 :=
          Complex.continuous_im.comp_continuousOn ((hLn_c n).mono sphere_subset_closedBall)
        have h2 :=
          Complex.continuous_im.comp_continuousOn ((hLn_c N₀).mono sphere_subset_closedBall)
        have h3 := Complex.continuous_im.comp_continuousOn
          (hR_cont.clog fun w hw ↦ (norm_log_le_two_mul_norm_sub_one (hR_close w hw).le).1)
        exact continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn ((h1.sub h2).sub h3))
      have hpre : IsPreconnected (sphere (0 : ℂ) 1) := by
        have hrange_eq :
            range (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) = sphere (0 : ℂ) 1 := by
          ext w; constructor
          · rintro ⟨θ, rfl⟩; exact exp_I_mul_mem_sphere_kw θ
          · intro hw; exact exists_exp_I_eq_kw hw
        rw [← hrange_eq]; exact isPreconnected_range continuous_exp_I_mul_kw
      intro w hw
      exact TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one (hpre.image _ hcont_im)
        (by rintro _ ⟨u, hu, rfl⟩; exact hexp1 u hu)
        ⟨w, hw, rfl⟩ ⟨1, by simp, rfl⟩
    -- Let `c_n := (Ln n 1).im - (Ln N₀ 1).im - (Complex.log (R 1)).im`. Show `c_n = 0`!
    set c_n : ℝ := (Ln n 1).im - (Ln N₀ 1).im - (Complex.log (R 1)).im
    have hcn_eq : ∀ w ∈ sphere (0 : ℂ) 1,
        (Ln n w).im - (Ln N₀ w).im = (Complex.log (R w)).im + c_n := fun w hw ↦ by
      have h1 := hdiff_const w hw
      have h2 := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h1)
      linarith
    have hcn_int : ∃ k : ℤ, c_n = k * (2 * Real.pi) := by
      have h1 : Complex.exp (Complex.I * (c_n : ℂ)) = 1 := by
        have hR_norm : ‖R 1‖ = 1 := by
          dsimp [R]; rw [norm_div, ← hUn_eq n 1 (by simp), norm_exp_I_mul_kw,
            hU0_norm 1 (by simp), div_one]
        have hR_ne : R 1 ≠ 0 := norm_pos_iff.mp (by rw [hR_norm]; exact one_pos)
        have hre0 : (Complex.log (R 1)).re = 0 := by rw [Complex.log_re, hR_norm, Real.log_one]
        have hlog_eq : Complex.I * ((Complex.log (R 1)).im : ℂ) = Complex.log (R 1) := by
          apply Complex.ext <;> simp [hre0]
        dsimp [c_n]
        rw [show Complex.I * (((Ln n 1).im - (Ln N₀ 1).im - (Complex.log (R 1)).im : ℝ) : ℂ) =
          (Complex.I * ((Ln n 1).im : ℂ) - Complex.I * ((Ln N₀ 1).im : ℂ)) -
            Complex.I * ((Complex.log (R 1)).im : ℂ) by push_cast; ring,
          Complex.exp_sub, Complex.exp_sub, hUn_eq n 1 (by simp), hUn_eq N₀ 1 (by simp), hlog_eq,
          Complex.exp_log hR_ne, div_self hR_ne]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      refine ⟨k, Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero ?_)⟩
      rw [hk]; push_cast; ring
    have hcn_zero : c_n = 0 := by
      -- Integrate `(Ln n e^{iθ}).im - (Ln N₀ e^{iθ}).im = (log (R e^{iθ})).im + c_n`.
      have hlogR_cont :
          Continuous (fun θ : ℝ ↦ (Complex.log (R (Complex.exp (Complex.I * (θ : ℂ))))).im) :=
        (Complex.continuous_im.comp_continuousOn (hR_cont.clog fun w hw ↦
          (norm_log_le_two_mul_norm_sub_one (hR_close w hw).le).1)).comp_continuous
          continuous_exp_I_mul_kw exp_I_mul_mem_sphere_kw
      have hLnn_cont : Continuous (fun θ : ℝ ↦ (Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im) :=
        (Complex.continuous_im.comp_continuousOn
          ((hLn_c n).mono sphere_subset_closedBall)).comp_continuous
          continuous_exp_I_mul_kw exp_I_mul_mem_sphere_kw
      have hLn0_cont : Continuous (fun θ : ℝ ↦ (Ln N₀ (Complex.exp (Complex.I * (θ : ℂ)))).im) :=
        (Complex.continuous_im.comp_continuousOn
          ((hLn_c N₀).mono sphere_subset_closedBall)).comp_continuous
          continuous_exp_I_mul_kw exp_I_mul_mem_sphere_kw
      have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im -
            (Ln N₀ (Complex.exp (Complex.I * (θ : ℂ)))).im) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((Complex.log (R (Complex.exp (Complex.I * (θ : ℂ))))).im + c_n) :=
        intervalIntegral.integral_congr fun θ _ ↦ hcn_eq _ (exp_I_mul_mem_sphere_kw θ)
      rw [intervalIntegral.integral_sub (hLnn_cont.intervalIntegrable _ _)
            (hLn0_cont.intervalIntegrable _ _),
          intervalIntegral.integral_add (hlogR_cont.intervalIntegrable _ _)
            intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_eq
      have hLHS0 :
          (∫ θ in (0 : ℝ)..(2 * Real.pi), (Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im) -
          (∫ θ in (0 : ℝ)..(2 * Real.pi), (Ln N₀ (Complex.exp (Complex.I * (θ : ℂ)))).im) = 0 := by
        have h1 := hmean_im n; have h2 := hmean_im N₀
        have h3 : (2 * Real.pi)⁻¹ *
            ((∫ θ in (0 : ℝ)..(2 * Real.pi), (Ln n (Complex.exp (Complex.I * (θ : ℂ)))).im) -
             (∫ θ in (0 : ℝ)..(2 * Real.pi),
               (Ln N₀ (Complex.exp (Complex.I * (θ : ℂ)))).im)) = 0 := by
          rw [mul_sub, h1, h2, sub_self]
        exact (mul_eq_zero.mp h3).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
      have hlogR_bnd : |∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.log (R (Complex.exp (Complex.I * (θ : ℂ))))).im| ≤ 2 * Real.pi := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
          (b := 2 * Real.pi) (C := 1)
          (f := fun θ ↦ (Complex.log (R (Complex.exp (Complex.I * (θ : ℂ))))).im) fun θ _ ↦ by
            rw [Real.norm_eq_abs]
            have hle1 := (Complex.abs_im_le_norm _).trans
              (norm_log_le_two_mul_norm_sub_one (hR_close _ (exp_I_mul_mem_sphere_kw θ)).le).2
            linarith [hR_close _ (exp_I_mul_mem_sphere_kw θ)]
        simpa [Real.norm_eq_abs, abs_of_pos Real.two_pi_pos] using h1
      have hcn_abs : |c_n| ≤ 1 := by
        have hmul_abs : 2 * Real.pi * |c_n| ≤ 2 * Real.pi := by
          have : 2 * Real.pi * c_n = -(∫ θ in (0 : ℝ)..(2 * Real.pi),
              (Complex.log (R (Complex.exp (Complex.I * (θ : ℂ))))).im) := by
            linarith [hint_eq, hLHS0]
          have hab : |2 * Real.pi * c_n| ≤ 2 * Real.pi := by rw [this, abs_neg]; exact hlogR_bnd
          rwa [abs_mul, abs_of_pos Real.two_pi_pos] at hab
        nlinarith [Real.two_pi_pos]
      obtain ⟨k, hk⟩ := hcn_int
      have hk0 : k = 0 := by
        by_contra hnz
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
        rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hcn_abs
        nlinarith [Real.pi_gt_three]
      rw [hk, hk0, Int.cast_zero, zero_mul]
    -- Now `(Ln n ζ).im - v ζ = (Complex.log (R ζ)).im - (Complex.log (U ζ / U0 ζ)).im`!
    have hdiff_v : (Ln n ζ).im - v ζ =
        (Complex.log (R ζ)).im - (Complex.log (U ζ / U0 ζ)).im := by
      dsimp [v]; linarith [hcn_eq ζ hζ, hcn_zero]
    -- Notice `exp (I * ((Ln n ζ).im - v ζ)) = (Φ (hseq n) ζ / ‖Φ (hseq n) ζ‖) / U ζ` AND
    -- `|(Ln n ζ).im - v ζ| ≤ 2 * (1/2) + 2 * (1/4) = 3/2 < π`, so
    -- `(Ln n ζ).im - v ζ = (Complex.log ((Φ (hseq n) ζ / ‖Φ (hseq n) ζ‖) / U ζ)).im`!
    set Q : ℂ := (Φ (hseq n) ζ / (‖Φ (hseq n) ζ‖ : ℂ)) / U ζ
    have hQ_close : ‖Q - 1‖ < min (δ / 2) (1 / 4) := by
      have hUne : U ζ ≠ 0 := norm_pos_iff.mp (by rw [hU_norm ζ hζ]; exact one_pos)
      rw [show Q - 1 = (Φ (hseq n) ζ / (‖Φ (hseq n) ζ‖ : ℂ) - U ζ) / U ζ by
        dsimp [Q]; field_simp [hUne], norm_div, hU_norm ζ hζ, div_one]
      exact hN₁ n hn1 ζ hζ
    have hQ_half : ‖Q - 1‖ ≤ 1 / 2 := (hQ_close.le.trans (min_le_right _ _)).trans (by norm_num)
    have hQ_norm : ‖Q‖ = 1 := by
      dsimp [Q]; rw [norm_div, ← hUn_eq n ζ hζ, norm_exp_I_mul_kw, hU_norm ζ hζ, div_one]
    have hQ_ne : Q ≠ 0 := norm_pos_iff.mp (by rw [hQ_norm]; exact one_pos)
    have hQ_re0 : (Complex.log Q).re = 0 := by rw [Complex.log_re, hQ_norm, Real.log_one]
    have hQ_log : Complex.I * ((Complex.log Q).im : ℂ) = Complex.log Q := by
      apply Complex.ext <;> simp [hQ_re0]
    have hexp_eq : Complex.exp (Complex.I *
        (((Ln n ζ).im - v ζ - (Complex.log Q).im : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (((Ln n ζ).im - v ζ - (Complex.log Q).im : ℝ) : ℂ) =
        (Complex.I * ((Ln n ζ).im : ℂ) - Complex.I * (v ζ : ℂ)) -
          Complex.I * ((Complex.log Q).im : ℂ) by push_cast; ring,
        Complex.exp_sub, Complex.exp_sub, hUn_eq n ζ hζ, hv_exp ζ hζ, hQ_log,
        Complex.exp_log hQ_ne, div_self hQ_ne]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_eq
    have hm_eq : (Ln n ζ).im - v ζ - (Complex.log Q).im = m * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (by rw [hm]; push_cast; ring))
    have hsmall_diff : |(Ln n ζ).im - v ζ - (Complex.log Q).im| < 2 * Real.pi := by
      have h1 : |(Complex.log (R ζ)).im| ≤ 1 := by
        have := (Complex.abs_im_le_norm _).trans
          (norm_log_le_two_mul_norm_sub_one (hR_close ζ hζ).le).2
        linarith [hR_close ζ hζ]
      have h2 : |(Complex.log (U ζ / U0 ζ)).im| ≤ 1 / 2 := by
        have := (Complex.abs_im_le_norm _).trans
          (norm_log_le_two_mul_norm_sub_one ((hU_close_U0 ζ hζ).le.trans (by norm_num))).2
        linarith [hU_close_U0 ζ hζ]
      have h3 : |(Complex.log Q).im| ≤ 1 / 2 := by
        have := (Complex.abs_im_le_norm _).trans (norm_log_le_two_mul_norm_sub_one hQ_half).2
        linarith [hQ_close.le.trans (min_le_right _ _)]
      rw [hdiff_v]
      have h4 := abs_sub ((Complex.log (R ζ)).im - (Complex.log (U ζ / U0 ζ)).im) (Complex.log Q).im
      have h5 := abs_sub (Complex.log (R ζ)).im (Complex.log (U ζ / U0 ζ)).im
      linarith [Real.pi_gt_three]
    have hm0 : m = 0 := by
      by_contra hnz
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
      rw [hm_eq, abs_mul, abs_of_pos Real.two_pi_pos] at hsmall_diff
      nlinarith [Real.two_pi_pos]
    have heq_Q : (Ln n ζ).im - v ζ = (Complex.log Q).im := by
      rw [hm0, Int.cast_zero, zero_mul] at hm_eq; linarith
    rw [heq_Q]
    calc |(Complex.log Q).im| ≤ ‖Complex.log Q‖ := Complex.abs_im_le_norm _
      _ ≤ 2 * ‖Q - 1‖ := (norm_log_le_two_mul_norm_sub_one hQ_half).2
      _ < 2 * min (δ / 2) (1 / 4) := mul_lt_mul_of_pos_left hQ_close zero_lt_two
      _ ≤ 2 * (δ / 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two
      _ = δ := by ring
  -- Step 7: Show `v` is `α`-Hölder on `sphere 0 1`!
  have hv_holder : ∃ Hv ≥ 0, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      |v ζ - v η| ≤ Hv * ‖ζ - η‖ ^ α := by
    -- First show `U` is `α`-Hölder on `sphere 0 1`!
    have hU_holder : ∃ HU ≥ 0, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
        ‖U ζ - U η‖ ≤ HU * ‖ζ - η‖ ^ α := by
      let HU : ℝ := (2 * Hγ * Cs ^ α / mγ) * (Real.pi / 2) ^ α + (2 : ℝ) ^ (1 - α)
      refine ⟨HU, by positivity, fun ζ hζ η hη ↦ ?_⟩
      obtain ⟨θ₁, rfl⟩ := exists_exp_I_eq_kw hζ
      obtain ⟨θ₂, rfl⟩ := exists_exp_I_eq_kw hη
      obtain ⟨m, hm⟩ := exists_shift_abs_le_pi θ₁ θ₂
      set θ₂' := θ₂ + m * (2 * Real.pi)
      have hexp2 : Complex.exp (Complex.I * (θ₂ : ℂ)) = Complex.exp (Complex.I * (θ₂' : ℂ)) :=
        (exp_I_mul_add_int_two_pi θ₂ m).symm
      rw [hexp2, hU_exp θ₁, hU_exp θ₂']
      have hθ_dist : |θ₁ - θ₂'| ≤ (Real.pi / 2) *
          ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂' : ℂ))‖ := by
        have h1 := two_div_pi_mul_abs_le_norm_exp_sub_kw hm
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
        rwa [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'],
          one_mul] at h2
      have hunit_diff : ∀ (a b : ℂ), a ≠ 0 → b ≠ 0 →
          ‖a / (‖a‖ : ℂ) - b / (‖b‖ : ℂ)‖ ≤ 2 * ‖a - b‖ / ‖b‖ := fun a b ha hb ↦ by
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
        have heq : a / (‖a‖ : ℂ) - b / (‖b‖ : ℂ) =
            (a - b) / (‖b‖ : ℂ) + a * (((‖b‖ - ‖a‖ : ℝ) : ℂ) / ((‖a‖ : ℂ) * (‖b‖ : ℂ))) := by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha_pos.ne',
            Complex.ofReal_ne_zero.mpr hb_pos.ne']; ring
        rw [heq]
        have h1 : ‖(a - b) / (‖b‖ : ℂ)‖ = ‖a - b‖ / ‖b‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb_pos.le]
        have h2 : ‖a * (((‖b‖ - ‖a‖ : ℝ) : ℂ) / ((‖a‖ : ℂ) * (‖b‖ : ℂ)))‖ ≤ ‖a - b‖ / ‖b‖ := by
          rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg hb_pos.le,
            mul_div_assoc', mul_div_mul_left _ _ ha_pos.ne']
          exact div_le_div_of_nonneg_right
            (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b) hb_pos.le
        calc ‖(a - b) / (‖b‖ : ℂ) + a * (((‖b‖ - ‖a‖ : ℝ) : ℂ) / ((‖a‖ : ℂ) * (‖b‖ : ℂ)))‖
            ≤ ‖(a - b) / (‖b‖ : ℂ)‖ + ‖a * (((‖b‖ - ‖a‖ : ℝ) : ℂ) / ((‖a‖ : ℂ) * (‖b‖ : ℂ)))‖ :=
              norm_add_le _ _
          _ ≤ ‖a - b‖ / ‖b‖ + ‖a - b‖ / ‖b‖ := by linarith
          _ = 2 * ‖a - b‖ / ‖b‖ := by ring
      set e1 := Complex.exp (Complex.I * (θ₁ : ℂ))
      set e2 := Complex.exp (Complex.I * (θ₂' : ℂ))
      set d1 := deriv γ (s θ₁) / (‖deriv γ (s θ₁)‖ : ℂ)
      set d2 := deriv γ (s θ₂') / (‖deriv γ (s θ₂')‖ : ℂ)
      have hd1_norm : ‖d1‖ = 1 := by
        dsimp [d1]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_pos_iff.mpr (hreg (s θ₁))).ne']
      have he1_norm : ‖e1‖ = 1 := norm_exp_I_mul_kw θ₁
      have he2_norm : ‖e2‖ = 1 := norm_exp_I_mul_kw θ₂'
      have hre : ((ε : ℂ) * deriv γ (s θ₁) / (Complex.I * e1)) / (‖deriv γ (s θ₁)‖ : ℂ) -
          ((ε : ℂ) * deriv γ (s θ₂') / (Complex.I * e2)) / (‖deriv γ (s θ₂')‖ : ℂ) =
          ((ε : ℂ) / (Complex.I * e2)) * (d1 - d2) +
          ((ε : ℂ) / Complex.I) * d1 * ((e2 - e1) / (e1 * e2)) := by
        have he1_ne : e1 ≠ 0 := Complex.exp_ne_zero _
        have he2_ne : e2 ≠ 0 := Complex.exp_ne_zero _
        have hn1 : (‖deriv γ (s θ₁)‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hreg (s θ₁))).ne'
        have hn2 : (‖deriv γ (s θ₂')‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hreg (s θ₂'))).ne'
        dsimp [d1, d2]
        field_simp [Complex.I_ne_zero, he1_ne, he2_ne, hn1, hn2]
        ring
      rw [hre]
      have htri := norm_add_le (((ε : ℂ) / (Complex.I * e2)) * (d1 - d2))
        (((ε : ℂ) / Complex.I) * d1 * ((e2 - e1) / (e1 * e2)))
      have h1 : ‖((ε : ℂ) / (Complex.I * e2)) * (d1 - d2)‖ = ‖d1 - d2‖ := by
        rw [norm_mul, norm_div, norm_mul, hε_norm, Complex.norm_I, he2_norm, mul_one, div_one,
          one_mul]
      have h2 : ‖((ε : ℂ) / Complex.I) * d1 * ((e2 - e1) / (e1 * e2))‖ = ‖e1 - e2‖ := by
        rw [norm_mul, norm_mul, hd1_norm, norm_div, norm_div, norm_mul, hε_norm, Complex.norm_I,
          he1_norm, he2_norm, div_one, one_mul, one_mul, div_one, norm_sub_rev]
      have hd12 : ‖d1 - d2‖ ≤ (2 * Hγ * Cs ^ α / mγ) * (Real.pi / 2) ^ α * ‖e1 - e2‖ ^ α := by
        calc ‖d1 - d2‖ ≤ 2 * ‖deriv γ (s θ₁) - deriv γ (s θ₂')‖ / ‖deriv γ (s θ₂')‖ :=
              hunit_diff (deriv γ (s θ₁)) (deriv γ (s θ₂')) (hreg (s θ₁)) (hreg (s θ₂'))
          _ ≤ 2 * (Hγ * |s θ₁ - s θ₂'| ^ α) / mγ :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hHγ_bnd _ _) zero_le_two)
                hmγ_pos (hmγ_le (s θ₂'))
          _ ≤ 2 * (Hγ * (Cs * |θ₁ - θ₂'|) ^ α) / mγ := by
              gcongr; exact (hs_bl θ₁ θ₂').2
          _ ≤ 2 * (Hγ * (Cs * ((Real.pi / 2) * ‖e1 - e2‖)) ^ α) / mγ := by
              gcongr
          _ = (2 * Hγ * Cs ^ α / mγ) * (Real.pi / 2) ^ α * ‖e1 - e2‖ ^ α := by
              rw [Real.mul_rpow hCs_pos.le (by positivity),
                Real.mul_rpow (by positivity) (norm_nonneg _)]; ring
      have he12 : ‖e1 - e2‖ ≤ (2 : ℝ) ^ (1 - α) * ‖e1 - e2‖ ^ α := by
        rcases eq_or_ne e1 e2 with h | hne
        · rw [h, sub_self, norm_zero, Real.zero_rpow hα0.ne', mul_zero]
        · have hpos : 0 < ‖e1 - e2‖ := norm_sub_pos_iff.mpr hne
          have hle2 : ‖e1 - e2‖ ≤ 2 :=
            (norm_sub_le e1 e2).trans (by rw [he1_norm, he2_norm]; norm_num)
          calc ‖e1 - e2‖ = ‖e1 - e2‖ ^ (1 - α) * ‖e1 - e2‖ ^ α := by
                rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
            _ ≤ (2 : ℝ) ^ (1 - α) * ‖e1 - e2‖ ^ α :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hle2 (by linarith))
                  (Real.rpow_nonneg hpos.le _)
      rw [h1, h2] at htri
      calc ‖((ε : ℂ) / (Complex.I * e2)) * (d1 - d2) +
            ((ε : ℂ) / Complex.I) * d1 * ((e2 - e1) / (e1 * e2))‖
          ≤ (2 * Hγ * Cs ^ α / mγ) * (Real.pi / 2) ^ α * ‖e1 - e2‖ ^ α +
              (2 : ℝ) ^ (1 - α) * ‖e1 - e2‖ ^ α := htri.trans (add_le_add hd12 he12)
        _ = HU * ‖e1 - e2‖ ^ α := by dsimp [HU]; ring
    -- `v` is continuous on `sphere 0 1` (uniform limit of continuous `(Ln n).im`)!
    have hv_cont : ContinuousOn v (sphere (0 : ℂ) 1) := by
      rw [Metric.continuousOn_iff]
      intro ζ hζ δ hδ
      obtain ⟨N, hN⟩ := hv_unif (δ / 3) (by positivity)
      have hLN_c :=
        Complex.continuous_im.comp_continuousOn ((hLn_c N).mono sphere_subset_closedBall)
      rw [Metric.continuousOn_iff] at hLN_c
      obtain ⟨r, hr, hr_bnd⟩ := hLN_c ζ hζ (δ / 3) (by positivity)
      refine ⟨r, hr, fun η hη hdist ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 := hN N le_rfl η hη
      have h2 := hN N le_rfl ζ hζ
      have h3 : |(Ln N η).im - (Ln N ζ).im| < δ / 3 := by
        simpa [Real.dist_eq] using hr_bnd η hη hdist
      have htri : |v η - v ζ| ≤ |v η - (Ln N η).im| + |(Ln N η).im - (Ln N ζ).im| +
          |(Ln N ζ).im - v ζ| := by
        have a := abs_add_le (v η - (Ln N η).im) ((Ln N η).im - (Ln N ζ).im + ((Ln N ζ).im - v ζ))
        have b := abs_add_le ((Ln N η).im - (Ln N ζ).im) ((Ln N ζ).im - v ζ)
        rw [show v η - (Ln N η).im + ((Ln N η).im - (Ln N ζ).im + ((Ln N ζ).im - v ζ)) =
          v η - v ζ by ring] at a
        linarith
      rw [abs_sub_comm (v η) (Ln N η).im] at htri
      linarith
    exact holder_real_lift_of_unit_holder hα0 hU_norm hv_exp hv_cont hU_holder
  -- Step 8: Pass to the limit `n → ∞` in `hHerglotz_n` to obtain the Herglotz formula.
  have hv_cont : ContinuousOn v (sphere (0 : ℂ) 1) := by
    obtain ⟨Hv, _, hHv⟩ := hv_holder
    rw [Metric.continuousOn_iff]
    intro ζ hζ ε' hε'
    refine ⟨(ε' / (Hv + 1)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _,
      fun η hη hdist ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hdist
    have h1 : ‖η - ζ‖ ^ α < ε' / (Hv + 1) := by
      calc ‖η - ζ‖ ^ α < ((ε' / (Hv + 1)) ^ (1 / α)) ^ α :=
            Real.rpow_lt_rpow (norm_nonneg _) hdist hα0
        _ = ε' / (Hv + 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
    have h2 : |v η - v ζ| ≤ (Hv + 1) * ‖η - ζ‖ ^ α :=
      (hHv η hη ζ hζ).trans (mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (norm_nonneg _) _))
    have h3 : (Hv + 1) * ‖η - ζ‖ ^ α < (Hv + 1) * (ε' / (Hv + 1)) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h3; linarith
  refine ⟨L, v, hLd, fun z hz ↦ hLexp z hz,
    fun θ ↦ by rw [hv_exp _ (exp_I_mul_mem_sphere_kw θ), hU_exp], hv_holder, fun z hz ↦ ?_⟩
  have hRHS_tendsto :=
    interiorHerglotz_tendsto_of_unif_im (c0 := ((L 0).re : ℂ)) hLn_c hv_cont hv_unif hz
  have hLHS_tendsto := hLn_tendsto_ball z hz
  have hRHS_eq : (fun n ↦ Complex.I * interiorHerglotz (fun ζ ↦ ((Ln n ζ).im : ℂ)) z +
      ((L 0).re : ℂ)) = fun n ↦ Ln n z := funext fun n ↦ (hHerglotz_n n z hz).symm
  rw [hRHS_eq] at hRHS_tendsto
  exact tendsto_nhds_unique hLHS_tendsto hRHS_tendsto

end Complex

