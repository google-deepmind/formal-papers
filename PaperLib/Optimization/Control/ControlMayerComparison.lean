/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.ControlMayerValue
public import PaperLib.Optimization.Control.ControlOptimalExistence

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Backward HJB Viscosity Comparison, Value Uniqueness, and Reachable Level Sets

This module establishes the Crandall–Lions comparison principle
`Dynamics.controlMayer_hjb_comparison` for continuous viscosity subsolutions and supersolutions
of the backward Hamilton–Jacobi–Bellman equation associated with `Dynamics.mayerHamiltonian`
over finite-dimensional real Hilbert spaces without a priori global growth restrictions,
together with uniqueness of viscosity solutions
`Dynamics.eq_controlMayerValue_of_isBackwardHJBViscositySolOn`, optimal value attainment
`Dynamics.controlMayerValue_eq_of_isOptimal`, exact sublevel-set characterization of backward
reachable sets `Dynamics.backwardReachableSet_eq_sublevel_controlMayerValue`, and concrete
uniqueness and terminal-inequality sharpness witnesses.

## Main declarations

- **Sec. 1**: `Dynamics.controlMayer_hjb_comparison`.
- **Sec. 2**: `Dynamics.eq_controlMayerValue_of_isBackwardHJBViscositySolOn`,
  `Dynamics.controlMayerValue_eq_of_isOptimal`,
  `Dynamics.backwardReachableSet_eq_sublevel_controlMayerValue`.
- **Sec. 3**: `Dynamics.eq_controlMayerValue_scalarIntegrator_witness`,
  `Dynamics.not_le_of_terminal_violated_witness`.

## References

* Vincent Liu, Chris Manzie, Peter M. Dower, *A Hamilton-Jacobi-Bellman Approach to Ellipsoidal
  Approximations of Reachable Sets for Linear Time-Varying Systems*, arXiv:2401.06352 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Topology InnerProductSpace

namespace Dynamics

/-! ### 1. Crandall–Lions Viscosity Comparison Principle -/

section ComparisonHelpers

private noncomputable def radialWeight {H : Type*} [NormedAddCommGroup H] (x : H) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

private lemma one_le_radialWeight {H : Type*} [NormedAddCommGroup H] (x : H) :
    1 ≤ radialWeight x := by
  simpa only [radialWeight, Real.sqrt_one] using
    Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖] : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2)

private lemma radialWeight_pos {H : Type*} [NormedAddCommGroup H] (x : H) :
    0 < radialWeight x :=
  zero_lt_one.trans_le (one_le_radialWeight x)

private lemma norm_le_radialWeight {H : Type*} [NormedAddCommGroup H] (x : H) :
    ‖x‖ ≤ radialWeight x := by
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)

private lemma contDiff_one_add_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    ContDiff ℝ 1 (fun x : H ↦ 1 + ‖x‖ ^ 2) := by
  have hsq : (fun x : H ↦ 1 + ‖x‖ ^ 2) = fun x : H ↦ 1 + ⟪x, x⟫_ℝ := by
    ext x; rw [real_inner_self_eq_norm_sq]
  rw [hsq]
  exact contDiff_const.add (contDiff_id.inner ℝ contDiff_id)

private lemma contDiff_radialWeight {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    ContDiff ℝ 1 (radialWeight (H := H)) :=
  contDiff_one_add_norm_sq.sqrt fun x ↦ by positivity

private lemma hasGradientAt_radialWeight {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) :
    HasGradientAt (radialWeight (H := H)) ((radialWeight x)⁻¹ • x) x := by
  have h1 : HasGradientAt (fun y : H ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    have heq : (fun y : H ↦ 1 + ‖y‖ ^ 2) = fun y : H ↦ (2 / 2 : ℝ) * ‖y‖ ^ 2 + 1 := by
      ext y; ring
    rw [heq]
    exact TauCeti.hasGradientAt_mul_norm_sq_add 2 1 x
  have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 + ‖x‖ ^ 2))) (1 + ‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (by positivity)
  have hcomp := HasDerivAt.comp_hasGradientAt (g := fun y : H ↦ 1 + ‖y‖ ^ 2) h2 h1
  have hgrad_eq : (1 / (2 * Real.sqrt (1 + ‖x‖ ^ 2))) • (2 : ℝ) • x = (radialWeight x)⁻¹ • x := by
    rw [smul_smul, show 1 / (2 * Real.sqrt (1 + ‖x‖ ^ 2)) * 2 = (radialWeight x)⁻¹ by
      have hpos : radialWeight x ≠ 0 := (radialWeight_pos x).ne'
      change 1 / (2 * radialWeight x) * 2 = (radialWeight x)⁻¹
      field_simp [hpos]]
  rw [← hgrad_eq]
  exact hcomp

private lemma norm_gradient_radialWeight_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) :
    ‖gradient (radialWeight (H := H)) x‖ ≤ 1 := by
  rw [(hasGradientAt_radialWeight x).gradient, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (radialWeight_pos x)]
  calc (radialWeight x)⁻¹ * ‖x‖
    _ ≤ (radialWeight x)⁻¹ * radialWeight x :=
        mul_le_mul_of_nonneg_left (norm_le_radialWeight x) (inv_nonneg.mpr (radialWeight_pos x).le)
    _ = 1 := inv_mul_cancel₀ (radialWeight_pos x).ne'

private noncomputable def barrierTheta (C R₁ r : ℝ) : ℝ :=
  C * (max 0 (r - R₁)) ^ 2

private lemma barrierTheta_nonneg {C : ℝ} (hC : 0 ≤ C) (R₁ r : ℝ) :
    0 ≤ barrierTheta C R₁ r :=
  mul_nonneg hC (sq_nonneg _)

private lemma barrierTheta_eq_zero_of_le (C : ℝ) {R₁ r : ℝ} (hr : r ≤ R₁) :
    barrierTheta C R₁ r = 0 := by
  simp [barrierTheta, sub_nonpos.mpr hr]

private lemma barrierTheta_ge_of_add_one_le {C : ℝ} (hC : 0 ≤ C) {R₁ r : ℝ}
    (hr : R₁ + 1 ≤ r) :
    C ≤ barrierTheta C R₁ r := by
  have h1 : 1 ≤ max 0 (r - R₁) := le_max_of_le_right (by linarith)
  have h2 : 1 ≤ (max 0 (r - R₁)) ^ 2 := by nlinarith
  calc C = C * 1 := (mul_one C).symm
    _ ≤ C * (max 0 (r - R₁)) ^ 2 := mul_le_mul_of_nonneg_left h2 hC

private lemma hasDerivAt_barrierTheta (C R₁ r : ℝ) :
    HasDerivAt (barrierTheta C R₁) (2 * C * max 0 (r - R₁)) r := by
  rcases lt_trichotomy r R₁ with hlt | heq | hgt
  · have hev : barrierTheta C R₁ =ᶠ[𝓝 r] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact barrierTheta_eq_zero_of_le C hs.le
    have h0 : 2 * C * max 0 (r - R₁) = 0 := by simp [max_eq_left (sub_nonpos.mpr hlt.le)]
    rw [h0]
    exact (hasDerivAt_const r 0).congr_of_eventuallyEq hev
  · rw [heq, sub_self, max_self, mul_zero, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hδ : 0 < c / (|C| + 1) := div_pos hc (by positivity)
    filter_upwards [Metric.ball_mem_nhds R₁ hδ] with s hs
    have hs_dist : |s - R₁| < c / (|C| + 1) := by simpa [Real.dist_eq] using hs
    have hmax_le : |max 0 (s - R₁)| ≤ |s - R₁| := by
      rcases le_total 0 (s - R₁) with h | h
      · rw [max_eq_right h, abs_of_nonneg h]
      · rw [max_eq_left h, abs_zero]; exact abs_nonneg _
    rw [barrierTheta_eq_zero_of_le C le_rfl, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, barrierTheta, abs_mul, abs_pow]
    calc |C| * |max 0 (s - R₁)| ^ 2
      _ ≤ |C| * |s - R₁| ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) hmax_le 2) (abs_nonneg C)
      _ = (|C| * |s - R₁|) * |s - R₁| := by ring
      _ ≤ (|C| * (c / (|C| + 1))) * |s - R₁| := by gcongr
      _ ≤ c * |s - R₁| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h1 : |C| / (|C| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          calc |C| * (c / (|C| + 1)) = (|C| / (|C| + 1)) * c := by ring
            _ ≤ 1 * c := mul_le_mul_of_nonneg_right h1 hc.le
            _ = c := one_mul c
  · have hev : barrierTheta C R₁ =ᶠ[𝓝 r] fun s ↦ C * (s - R₁) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      simp [barrierTheta, max_eq_right (sub_nonneg.mpr hs.le)]
    have hd : HasDerivAt (fun s : ℝ ↦ C * (s - R₁) ^ 2) (2 * C * (r - R₁)) r := by
      have hsub : HasDerivAt (fun s : ℝ ↦ s - R₁) 1 r := (hasDerivAt_id r).sub_const R₁
      have hsq : HasDerivAt (fun s : ℝ ↦ (s - R₁) ^ 2) (2 * (r - R₁) ^ 1 * 1) r := hsub.pow 2
      convert hsq.const_mul C using 1
      ring
    have hmax : max 0 (r - R₁) = r - R₁ := max_eq_right (sub_nonneg.mpr hgt.le)
    rw [hmax]
    exact hd.congr_of_eventuallyEq hev

private lemma deriv_barrierTheta (C R₁ r : ℝ) :
    deriv (barrierTheta C R₁) r = 2 * C * max 0 (r - R₁) :=
  (hasDerivAt_barrierTheta C R₁ r).deriv

private lemma contDiff_barrierTheta (C R₁ : ℝ) :
    ContDiff ℝ 1 (barrierTheta C R₁) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_barrierTheta C R₁ r).differentiableAt, ?_⟩
  have hderiv : deriv (barrierTheta C R₁) = fun r ↦ 2 * C * max 0 (r - R₁) := by
    ext r; exact deriv_barrierTheta C R₁ r
  rw [hderiv]
  exact continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))

private noncomputable def barrierPhi {H : Type*} [NormedAddCommGroup H]
    (a KL Mv R₀ γ : ℝ) (t : ℝ) (x : H) : ℝ :=
  barrierTheta (Mv + 2) (R₀ + 1) (radialWeight x * Real.exp (-KL * (t - a))) + γ / (t - a)

private lemma barrierPhi_nonneg {H : Type*} [NormedAddCommGroup H]
    (a KL Mv R₀ γ : ℝ) (hMv : 0 ≤ Mv) (hγ : 0 ≤ γ) {t : ℝ} (ht : a < t) (x : H) :
    0 ≤ barrierPhi a KL Mv R₀ γ t x :=
  add_nonneg (barrierTheta_nonneg (by linarith) _ _) (div_nonneg hγ (sub_pos.mpr ht).le)

private lemma contDiffOn_barrierPhi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a KL Mv R₀ γ : ℝ) :
    ContDiffOn ℝ 1 (fun q : ℝ × H ↦ barrierPhi a KL Mv R₀ γ q.1 q.2) (Ioi a ×ˢ Set.univ) := by
  have hr : ContDiff ℝ 1 (fun q : ℝ × H ↦ radialWeight q.2 * Real.exp (-KL * (q.1 - a))) :=
    (contDiff_radialWeight.comp contDiff_snd).mul
      ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).exp)
  have hθ : ContDiff ℝ 1
      (fun q : ℝ × H ↦ barrierTheta (Mv + 2) (R₀ + 1)
        (radialWeight q.2 * Real.exp (-KL * (q.1 - a)))) :=
    (contDiff_barrierTheta (Mv + 2) (R₀ + 1)).comp hr
  have hinv : ContDiffOn ℝ 1 (fun q : ℝ × H ↦ γ / (q.1 - a)) (Ioi a ×ˢ Set.univ) :=
    contDiffOn_const.div (contDiff_fst.sub contDiff_const).contDiffOn
      fun q hq ↦ (sub_pos.mpr hq.1).ne'
  exact hθ.contDiffOn.add hinv

private lemma hasDerivAt_barrierPhi_time {H : Type*} [NormedAddCommGroup H]
    (a KL Mv R₀ γ : ℝ) {t : ℝ} (ht : a < t) (x : H) :
    HasDerivAt (fun τ ↦ barrierPhi a KL Mv R₀ γ τ x)
      (deriv (barrierTheta (Mv + 2) (R₀ + 1)) (radialWeight x * Real.exp (-KL * (t - a))) *
        (-KL * (radialWeight x * Real.exp (-KL * (t - a)))) - γ / (t - a) ^ 2) t := by
  have hexp : HasDerivAt (fun τ ↦ radialWeight x * Real.exp (-KL * (τ - a)))
      (-KL * (radialWeight x * Real.exp (-KL * (t - a)))) t := by
    have hlin : HasDerivAt (fun τ ↦ -KL * (τ - a)) (-KL) t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul (-KL)
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hlin.exp).const_mul (radialWeight x)
  have hθ : HasDerivAt
      (fun τ ↦ barrierTheta (Mv + 2) (R₀ + 1) (radialWeight x * Real.exp (-KL * (τ - a))))
      (deriv (barrierTheta (Mv + 2) (R₀ + 1)) (radialWeight x * Real.exp (-KL * (t - a))) *
        (-KL * (radialWeight x * Real.exp (-KL * (t - a))))) t := by
    have hd := hasDerivAt_barrierTheta (Mv + 2) (R₀ + 1)
      (radialWeight x * Real.exp (-KL * (t - a)))
    rw [← deriv_barrierTheta] at hd
    exact HasDerivAt.comp (h₂ := barrierTheta (Mv + 2) (R₀ + 1))
      (h := fun τ ↦ radialWeight x * Real.exp (-KL * (τ - a))) t hd hexp
  have hdiv : HasDerivAt (fun τ ↦ γ / (τ - a)) (-(γ / (t - a) ^ 2)) t := by
    have hsub : HasDerivAt (fun τ ↦ τ - a) 1 t := (hasDerivAt_id t).sub_const a
    have hinv := hsub.inv (sub_pos.mpr ht).ne'
    have hmul_val : γ * (-1 / (t - a) ^ 2) = -(γ / (t - a) ^ 2) := by ring
    have hmul : HasDerivAt (fun τ ↦ γ * (τ - a)⁻¹) (-(γ / (t - a) ^ 2)) t := by
      rw [← hmul_val]
      exact hinv.const_mul γ
    simpa only [div_eq_mul_inv] using hmul
  have hval : deriv (barrierTheta (Mv + 2) (R₀ + 1))
      (radialWeight x * Real.exp (-KL * (t - a))) *
        (-KL * (radialWeight x * Real.exp (-KL * (t - a)))) + -(γ / (t - a) ^ 2) =
      deriv (barrierTheta (Mv + 2) (R₀ + 1))
        (radialWeight x * Real.exp (-KL * (t - a))) *
        (-KL * (radialWeight x * Real.exp (-KL * (t - a)))) - γ / (t - a) ^ 2 := by ring
  rw [← hval]
  exact hθ.add hdiv

private lemma hasGradientAt_barrierPhi_space {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (a KL Mv R₀ γ t : ℝ) (x : H) :
    HasGradientAt (fun y ↦ barrierPhi a KL Mv R₀ γ t y)
      ((deriv (barrierTheta (Mv + 2) (R₀ + 1)) (radialWeight x * Real.exp (-KL * (t - a))) *
        Real.exp (-KL * (t - a))) • gradient (radialWeight (H := H)) x) x := by
  have hr : HasGradientAt (fun y : H ↦ radialWeight y * Real.exp (-KL * (t - a)))
      (Real.exp (-KL * (t - a)) • gradient (radialWeight (H := H)) x) x := by
    have hg := hasGradientAt_radialWeight x
    rw [← hg.gradient] at hg
    have hmul : HasDerivAt (fun r : ℝ ↦ r * Real.exp (-KL * (t - a)))
        (Real.exp (-KL * (t - a))) (radialWeight x) := by
      simpa using (hasDerivAt_id (radialWeight x)).mul_const (Real.exp (-KL * (t - a)))
    exact HasDerivAt.comp_hasGradientAt (g := fun y : H ↦ radialWeight y) hmul hg
  have hθ := hasDerivAt_barrierTheta (Mv + 2) (R₀ + 1)
    (radialWeight x * Real.exp (-KL * (t - a)))
  rw [← deriv_barrierTheta] at hθ
  have hcomp := HasDerivAt.comp_hasGradientAt
    (g := fun y : H ↦ radialWeight y * Real.exp (-KL * (t - a))) hθ hr
  have hsum := hcomp.add (hasGradientAt_const x (γ / (t - a)))
  rw [map_zero, add_zero, smul_smul] at hsum
  exact hsum

private lemma barrierPhi_pde_ineq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {a T M₀ Lf Mv R₀ γ : ℝ} (hM₀ : 0 ≤ M₀) (hLf : 0 ≤ Lf)
    (hMv : 0 ≤ Mv) (hγ : 0 < γ) {t : ℝ} (ht : t ∈ Ioo a T) (x : H) :
    γ / (T - a) ^ 2 ≤
      -deriv (fun τ ↦ barrierPhi a (M₀ + Lf) Mv R₀ γ τ x) t -
        (M₀ + Lf * ‖x‖) * ‖gradient (fun y ↦ barrierPhi a (M₀ + Lf) Mv R₀ γ t y) x‖ := by
  set KL : ℝ := M₀ + Lf
  set Et : ℝ := Real.exp (-KL * (t - a))
  set θ' : ℝ := deriv (barrierTheta (Mv + 2) (R₀ + 1)) (radialWeight x * Et)
  have hθ'_nn : 0 ≤ θ' := by
    dsimp only [θ']
    rw [deriv_barrierTheta]
    exact mul_nonneg (by linarith) (le_max_left _ _)
  have hdt : deriv (fun τ ↦ barrierPhi a KL Mv R₀ γ τ x) t =
      θ' * (-KL * (radialWeight x * Et)) - γ / (t - a) ^ 2 :=
    (hasDerivAt_barrierPhi_time a KL Mv R₀ γ ht.1 x).deriv
  have hgrad : gradient (fun y ↦ barrierPhi a KL Mv R₀ γ t y) x =
      (θ' * Et) • gradient (radialWeight (H := H)) x :=
    (hasGradientAt_barrierPhi_space a KL Mv R₀ γ t x).gradient
  have hgrad_norm : ‖gradient (fun y ↦ barrierPhi a KL Mv R₀ γ t y) x‖ ≤ θ' * Et := by
    rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ'_nn (Real.exp_pos _).le)]
    calc θ' * Et * ‖gradient (radialWeight (H := H)) x‖
      _ ≤ θ' * Et * 1 := mul_le_mul_of_nonneg_left (norm_gradient_radialWeight_le_one x)
          (mul_nonneg hθ'_nn (Real.exp_pos _).le)
      _ = θ' * Et := mul_one _
  have hgrow : M₀ + Lf * ‖x‖ ≤ KL * radialWeight x := by
    nlinarith [one_le_radialWeight x, norm_le_radialWeight x]
  have hterm2 : (M₀ + Lf * ‖x‖) * ‖gradient (fun y ↦ barrierPhi a KL Mv R₀ γ t y) x‖ ≤
      θ' * (KL * (radialWeight x * Et)) := by
    calc (M₀ + Lf * ‖x‖) * ‖gradient (fun y ↦ barrierPhi a KL Mv R₀ γ t y) x‖
      _ ≤ (KL * radialWeight x) * (θ' * Et) :=
          mul_le_mul hgrow hgrad_norm (norm_nonneg _)
            (mul_nonneg (add_nonneg hM₀ hLf) (radialWeight_pos x).le)
      _ = θ' * (KL * (radialWeight x * Et)) := by ring
  have htime_sq : γ / (T - a) ^ 2 ≤ γ / (t - a) ^ 2 := by
    have hlt : 0 < t - a := sub_pos.mpr ht.1
    have hle : t - a ≤ T - a := sub_le_sub_right ht.2.le a
    exact div_le_div_of_nonneg_left hγ.le (sq_pos_of_pos hlt) (sq_le_sq' (by linarith) hle)
  rw [hdt]
  linarith

private noncomputable def xiUpper {H : Type*} [NormedAddCommGroup H]
    (a KL Mv R₀ γ ε δ s₀ : ℝ) (y₀ : H) (q : ℝ × H) : ℝ :=
  ‖q.2 - y₀‖ ^ 2 / (2 * ε) + (q.1 - s₀) ^ 2 / (2 * δ) + barrierPhi a KL Mv R₀ γ q.1 q.2

private noncomputable def xiLower {H : Type*} [NormedAddCommGroup H]
    (a KL Mv R₀ γ ε δ t₀ : ℝ) (x₀ : H) (q : ℝ × H) : ℝ :=
  -(‖x₀ - q.2‖ ^ 2 / (2 * ε)) - (t₀ - q.1) ^ 2 / (2 * δ) - barrierPhi a KL Mv R₀ γ q.1 q.2

private lemma contDiff_norm_sub_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (z : H) :
    ContDiff ℝ 1 (fun y : H ↦ ‖y - z‖ ^ 2) := by
  have heq : (fun y : H ↦ ‖y - z‖ ^ 2) = fun y : H ↦ ⟪y - z, y - z⟫_ℝ := by
    ext y; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)

private lemma contDiffOn_xiUpper {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a T KL Mv R₀ γ ε δ s₀ : ℝ) (y₀ : H) :
    ContDiffOn ℝ 1 (xiUpper a KL Mv R₀ γ ε δ s₀ y₀) (Ioo a T ×ˢ Set.univ) := by
  have h1 : ContDiff ℝ 1 (fun q : ℝ × H ↦ ‖q.2 - y₀‖ ^ 2 / (2 * ε)) :=
    ((contDiff_norm_sub_sq y₀).comp contDiff_snd).div_const (2 * ε)
  have h2 : ContDiff ℝ 1 (fun q : ℝ × H ↦ (q.1 - s₀) ^ 2 / (2 * δ)) :=
    ((contDiff_fst.sub contDiff_const).pow 2).div_const (2 * δ)
  have hφ : ContDiffOn ℝ 1 (fun q : ℝ × H ↦ barrierPhi a KL Mv R₀ γ q.1 q.2)
      (Ioo a T ×ˢ Set.univ) :=
    (contDiffOn_barrierPhi a KL Mv R₀ γ).mono (prod_mono Ioo_subset_Ioi_self Subset.rfl)
  exact (h1.contDiffOn.add h2.contDiffOn).add hφ

private lemma contDiffOn_xiLower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a T KL Mv R₀ γ ε δ t₀ : ℝ) (x₀ : H) :
    ContDiffOn ℝ 1 (xiLower a KL Mv R₀ γ ε δ t₀ x₀) (Ioo a T ×ˢ Set.univ) := by
  have h1 : ContDiff ℝ 1 (fun q : ℝ × H ↦ -(‖x₀ - q.2‖ ^ 2 / (2 * ε))) := by
    rw [show (fun q : ℝ × H ↦ -(‖x₀ - q.2‖ ^ 2 / (2 * ε))) =
      fun q : ℝ × H ↦ -(‖q.2 - x₀‖ ^ 2 / (2 * ε)) by ext q; rw [norm_sub_rev]]
    exact (((contDiff_norm_sub_sq x₀).comp contDiff_snd).div_const (2 * ε)).neg
  have h2 : ContDiff ℝ 1 (fun q : ℝ × H ↦ (t₀ - q.1) ^ 2 / (2 * δ)) :=
    ((contDiff_const.sub contDiff_fst).pow 2).div_const (2 * δ)
  have hφ : ContDiffOn ℝ 1 (fun q : ℝ × H ↦ barrierPhi a KL Mv R₀ γ q.1 q.2)
      (Ioo a T ×ˢ Set.univ) :=
    (contDiffOn_barrierPhi a KL Mv R₀ γ).mono (prod_mono Ioo_subset_Ioi_self Subset.rfl)
  exact (h1.contDiffOn.sub h2.contDiffOn).sub hφ

private lemma deriv_xiUpper {H : Type*} [NormedAddCommGroup H]
    (a KL Mv R₀ γ ε δ s₀ : ℝ) (y₀ : H) {t : ℝ} (ht : a < t) (x : H) (hδ : δ ≠ 0) :
    deriv (fun τ ↦ xiUpper a KL Mv R₀ γ ε δ s₀ y₀ (τ, x)) t =
      (t - s₀) / δ + deriv (fun τ ↦ barrierPhi a KL Mv R₀ γ τ x) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ ‖x - y₀‖ ^ 2 / (2 * ε) + (τ - s₀) ^ 2 / (2 * δ))
      ((t - s₀) / δ) t := by
    have hsq : HasDerivAt (fun τ : ℝ ↦ (τ - s₀) ^ 2) (2 * (t - s₀) ^ 1 * 1) t :=
      ((hasDerivAt_id t).sub_const s₀).pow 2
    have hdiv : HasDerivAt (fun τ : ℝ ↦ (τ - s₀) ^ 2 / (2 * δ)) ((t - s₀) / δ) t := by
      convert hsq.div_const (2 * δ) using 1
      field_simp [hδ]
    simpa using hdiv.const_add (‖x - y₀‖ ^ 2 / (2 * ε))
  have h2 : DifferentiableAt ℝ (fun τ ↦ barrierPhi a KL Mv R₀ γ τ x) t :=
    (hasDerivAt_barrierPhi_time a KL Mv R₀ γ ht x).differentiableAt
  have hadd : deriv (fun τ ↦ xiUpper a KL Mv R₀ γ ε δ s₀ y₀ (τ, x)) t =
      deriv (fun τ ↦ ‖x - y₀‖ ^ 2 / (2 * ε) + (τ - s₀) ^ 2 / (2 * δ)) t +
        deriv (fun τ ↦ barrierPhi a KL Mv R₀ γ τ x) t :=
    deriv_add h1.differentiableAt h2
  rw [hadd, h1.deriv]

private lemma deriv_xiLower {H : Type*} [NormedAddCommGroup H]
    (a KL Mv R₀ γ ε δ t₀ : ℝ) (x₀ : H) {s : ℝ} (hs : a < s) (y : H) (hδ : δ ≠ 0) :
    deriv (fun τ ↦ xiLower a KL Mv R₀ γ ε δ t₀ x₀ (τ, y)) s =
      (t₀ - s) / δ - deriv (fun τ ↦ barrierPhi a KL Mv R₀ γ τ y) s := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ -(‖x₀ - y‖ ^ 2 / (2 * ε)) - (t₀ - τ) ^ 2 / (2 * δ))
      ((t₀ - s) / δ) s := by
    have hsub : HasDerivAt (fun τ : ℝ ↦ t₀ - τ) (-1) s := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id s).neg.const_add t₀
    have hsq : HasDerivAt (fun τ : ℝ ↦ (t₀ - τ) ^ 2) (2 * (t₀ - s) ^ 1 * (-1)) s := hsub.pow 2
    have hdiv : HasDerivAt (fun τ : ℝ ↦ (t₀ - τ) ^ 2 / (2 * δ)) (-((t₀ - s) / δ)) s := by
      convert hsq.div_const (2 * δ) using 1
      field_simp [hδ]
    convert (hasDerivAt_const s (-(‖x₀ - y‖ ^ 2 / (2 * ε)))).sub hdiv using 1
    ring
  have h2 : DifferentiableAt ℝ (fun τ ↦ barrierPhi a KL Mv R₀ γ τ y) s :=
    (hasDerivAt_barrierPhi_time a KL Mv R₀ γ hs y).differentiableAt
  have hsub : deriv (fun τ ↦ xiLower a KL Mv R₀ γ ε δ t₀ x₀ (τ, y)) s =
      deriv (fun τ ↦ -(‖x₀ - y‖ ^ 2 / (2 * ε)) - (t₀ - τ) ^ 2 / (2 * δ)) s -
        deriv (fun τ ↦ barrierPhi a KL Mv R₀ γ τ y) s :=
    deriv_sub h1.differentiableAt h2
  rw [hsub, h1.deriv]

private lemma gradient_xiUpper {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (a KL Mv R₀ γ ε δ s₀ : ℝ) (y₀ : H) (t : ℝ) (x : H) (hε : ε ≠ 0) :
    gradient (fun z ↦ xiUpper a KL Mv R₀ γ ε δ s₀ y₀ (t, z)) x =
      ε⁻¹ • (x - y₀) + gradient (fun z ↦ barrierPhi a KL Mv R₀ γ t z) x := by
  have hg1 : HasGradientAt (fun z : H ↦ ‖z - y₀‖ ^ 2 / (2 * ε) + (t - s₀) ^ 2 / (2 * δ))
      (ε⁻¹ • (x - y₀)) x := by
    have hd : HasDerivAt (fun r : ℝ ↦ r / (2 * ε) + (t - s₀) ^ 2 / (2 * δ))
        (1 / (2 * ε)) (‖x - y₀‖ ^ 2) :=
      ((hasDerivAt_id (‖x - y₀‖ ^ 2)).div_const (2 * ε)).add_const ((t - s₀) ^ 2 / (2 * δ))
    have hcomp := HasDerivAt.comp_hasGradientAt (g := fun z : H ↦ ‖z - y₀‖ ^ 2) hd
      (TauCeti.hasGradientAt_norm_sq_sub y₀ x)
    have hgrad_eq : (1 / (2 * ε)) • (2 : ℝ) • (x - y₀) = ε⁻¹ • (x - y₀) := by
      rw [smul_smul, show 1 / (2 * ε) * 2 = ε⁻¹ by field_simp [hε]]
    rw [← hgrad_eq]
    exact hcomp
  have hg2 := hasGradientAt_barrierPhi_space a KL Mv R₀ γ t x
  rw [← hg2.gradient] at hg2
  change gradient ((fun z : H ↦ ‖z - y₀‖ ^ 2 / (2 * ε) + (t - s₀) ^ 2 / (2 * δ)) +
      fun z : H ↦ barrierPhi a KL Mv R₀ γ t z) x =
    ε⁻¹ • (x - y₀) + gradient (fun z ↦ barrierPhi a KL Mv R₀ γ t z) x
  rw [TauCeti.gradient_add hg1.differentiableAt hg2.differentiableAt, hg1.gradient]

private lemma gradient_xiLower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (a KL Mv R₀ γ ε δ t₀ : ℝ) (x₀ : H) (s : ℝ) (y : H) (hε : ε ≠ 0) :
    gradient (fun z ↦ xiLower a KL Mv R₀ γ ε δ t₀ x₀ (s, z)) y =
      ε⁻¹ • (x₀ - y) - gradient (fun z ↦ barrierPhi a KL Mv R₀ γ s z) y := by
  have hg1 : HasGradientAt (fun z : H ↦ -(‖x₀ - z‖ ^ 2 / (2 * ε)) - (t₀ - s) ^ 2 / (2 * δ))
      (ε⁻¹ • (x₀ - y)) y := by
    have hsq : HasGradientAt (fun z : H ↦ ‖x₀ - z‖ ^ 2) ((2 : ℝ) • (y - x₀)) y := by
      simpa only [norm_sub_rev] using TauCeti.hasGradientAt_norm_sq_sub x₀ y
    have hd : HasDerivAt (fun r : ℝ ↦ -(r / (2 * ε)) - (t₀ - s) ^ 2 / (2 * δ))
        (-(1 / (2 * ε))) (‖x₀ - y‖ ^ 2) :=
      (((hasDerivAt_id (‖x₀ - y‖ ^ 2)).div_const (2 * ε)).neg).sub_const ((t₀ - s) ^ 2 / (2 * δ))
    have hcomp := HasDerivAt.comp_hasGradientAt (g := fun z : H ↦ ‖x₀ - z‖ ^ 2) hd hsq
    have hgrad_eq : (-(1 / (2 * ε))) • (2 : ℝ) • (y - x₀) = ε⁻¹ • (x₀ - y) := by
      rw [smul_smul, show -(1 / (2 * ε)) * 2 = -ε⁻¹ by field_simp [hε], neg_smul, ← smul_neg,
        neg_sub]
    rw [← hgrad_eq]
    exact hcomp
  have hg2 := hasGradientAt_barrierPhi_space a KL Mv R₀ γ s y
  rw [← hg2.gradient] at hg2
  change gradient ((fun z : H ↦ -(‖x₀ - z‖ ^ 2 / (2 * ε)) - (t₀ - s) ^ 2 / (2 * δ)) -
      fun z : H ↦ barrierPhi a KL Mv R₀ γ s z) y =
    ε⁻¹ • (x₀ - y) - gradient (fun z ↦ barrierPhi a KL Mv R₀ γ s z) y
  rw [TauCeti.gradient_sub hg1.differentiableAt hg2.differentiableAt, hg1.gradient]

private lemma exists_delta_time_uniform_norm_sub_lt_on_compact {H U₀ : Type*}
    [NormedAddCommGroup H] [TopologicalSpace U₀] {f : ℝ → H → U₀ → H} {U : Set U₀}
    {a T Lf : ℝ} (hf : IsControlFlowFieldOn f U a T Lf) (hU : IsCompact U)
    (hUne : U.Nonempty) {K : Set H} (hK : IsCompact K) (hKne : K.Nonempty)
    {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ t ∈ Icc a T, ∀ s ∈ Icc a T, |s - t| < δ → ∀ x ∈ K, ∀ u ∈ U,
      ‖f s x u - f t x u‖ < α := by
  let S : Set ((ℝ × H) × U₀) := (Icc a T ×ˢ K) ×ˢ U
  have hS_comp : IsCompact S := (isCompact_Icc.prod hK).prod hU
  have hS_ne : S.Nonempty := Set.Nonempty.prod
    (Set.Nonempty.prod ⟨a, left_mem_Icc.mpr hf.le⟩ hKne) hUne
  have hloc : ∀ q : S, ∃ (δq : ℝ) (Wq : Set U₀), 0 < δq ∧ IsOpen Wq ∧ q.val.2 ∈ Wq ∧
      ∀ r ∈ Icc a T, ∀ z : H, |r - q.val.1.1| < δq → ‖z - q.val.1.2‖ < δq → ∀ v ∈ Wq ∩ U,
        ‖f r z v - f q.val.1.1 q.val.1.2 q.val.2‖ < α / 2 := by
    rintro ⟨⟨⟨t₀, x₀⟩, u₀⟩, ⟨⟨ht₀, _⟩, hu₀⟩⟩
    have hc := (hf.continuousOn ((t₀, x₀), u₀) ⟨⟨ht₀, mem_univ x₀⟩, hu₀⟩).eventually
      (Metric.ball_mem_nhds (f t₀ x₀ u₀) (half_pos hα))
    rw [nhdsWithin_prod_eq] at hc
    obtain ⟨TXset, hTXset, Uset, hUset, hprod⟩ := Filter.mem_prod_iff.mp hc
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hTXset
    obtain ⟨Iset, hIset, Xset, hXset, hIprod⟩ := Filter.mem_prod_iff.mp hTXset
    obtain ⟨δt, hδt, hIball⟩ := Metric.mem_nhdsWithin_iff.mp hIset
    obtain ⟨δx, hδx, hXball⟩ := Metric.mem_nhds_iff.mp hXset
    obtain ⟨Wq, hWq_open, hu₀Wq, hWq_sub⟩ := mem_nhdsWithin.mp hUset
    refine ⟨min δt δx, Wq, lt_min hδt hδx, hWq_open, hu₀Wq, fun r hr z hrt hzx v hv ↦ ?_⟩
    have hr_mem : r ∈ Iset :=
      hIball ⟨by simpa [Real.dist_eq] using hrt.trans_le (min_le_left _ _), hr⟩
    have hz_mem : z ∈ Xset :=
      hXball (by simpa [dist_eq_norm] using hzx.trans_le (min_le_right _ _))
    have hv_mem : v ∈ Uset := hWq_sub ⟨hv.1, hv.2⟩
    have hmem := hprod (Set.mk_mem_prod (hIprod (Set.mk_mem_prod hr_mem hz_mem)) hv_mem)
    simpa only [mem_ofPred_eq, dist_eq_norm] using hmem
  choose δq Wq hδq_pos hWq_open hqWq hbound using hloc
  let V : S → Set ((ℝ × H) × U₀) := fun q ↦
    (Metric.ball q.val.1.1 (δq q / 2) ×ˢ Metric.ball q.val.1.2 (δq q)) ×ˢ Wq q
  have hV_open : ∀ q : S, IsOpen (V q) := fun q ↦
    (Metric.isOpen_ball.prod Metric.isOpen_ball).prod (hWq_open q)
  have hV_cov : S ⊆ ⋃ q : S, V q := fun q hq ↦
    mem_iUnion.mpr ⟨⟨q, hq⟩, ⟨⟨Metric.mem_ball_self (half_pos (hδq_pos _)),
      Metric.mem_ball_self (hδq_pos _)⟩, hqWq _⟩⟩
  obtain ⟨F, hF⟩ := hS_comp.elim_finite_subcover V hV_open hV_cov
  have hF_ne : F.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := hS_ne
    obtain ⟨q, hqF, _⟩ := mem_iUnion₂.mp (hF hq₀)
    exact ⟨q, hqF⟩
  refine ⟨F.inf' hF_ne (fun q ↦ δq q / 2),
    (Finset.lt_inf'_iff hF_ne).mpr fun q _ ↦ half_pos (hδq_pos q), ?_⟩
  intro t ht s hs hst x hx u hu
  obtain ⟨q, hqF, hqV⟩ := mem_iUnion₂.mp (hF (show ((t, x), u) ∈ S from ⟨⟨ht, hx⟩, hu⟩))
  have hδ_le : F.inf' hF_ne (fun q ↦ δq q / 2) ≤ δq q / 2 := Finset.inf'_le _ hqF
  have ht_ball : |t - q.val.1.1| < δq q / 2 := by
    simpa [V, Metric.mem_ball, Real.dist_eq] using hqV.1.1
  have hx_ball : ‖x - q.val.1.2‖ < δq q := by
    simpa [V, Metric.mem_ball, dist_eq_norm] using hqV.1.2
  have hu_Wq : u ∈ Wq q := hqV.2
  have hs_ball : |s - q.val.1.1| < δq q := by
    have htri : |s - q.val.1.1| ≤ |s - t| + |t - q.val.1.1| := by
      simpa [sub_add_sub_cancel] using abs_add_le (s - t) (t - q.val.1.1)
    linarith [hst.trans_le hδ_le]
  have h1 := hbound q s hs x hs_ball hx_ball u ⟨hu_Wq, hu⟩
  have h2 := hbound q t ht x (ht_ball.trans (half_lt_self (hδq_pos q))) hx_ball u ⟨hu_Wq, hu⟩
  calc ‖f s x u - f t x u‖
    _ = ‖(f s x u - f q.val.1.1 q.val.1.2 q.val.2) - (f t x u -
        f q.val.1.1 q.val.1.2 q.val.2)‖ := by
        abel_nf
    _ ≤ ‖f s x u - f q.val.1.1 q.val.1.2 q.val.2‖ + ‖f t x u - f q.val.1.1 q.val.1.2 q.val.2‖ :=
        norm_sub_le _ _
    _ < α / 2 + α / 2 := add_lt_add h1 h2
    _ = α := add_halves α

private lemma exists_interior_time_pos {H : Type*} [NormedAddCommGroup H]
    {v₁ v₂ : ℝ → H → ℝ} {a T : ℝ} (haT : a < T)
    (hv₁_cont : ContinuousOn (Function.uncurry v₁) (Icc a T ×ˢ Set.univ))
    (hv₂_cont : ContinuousOn (Function.uncurry v₂) (Icc a T ×ˢ Set.univ))
    (hterm : ∀ x : H, v₂ T x ≤ v₁ T x)
    (hcontra : ∃ t₀ ∈ Icc a T, ∃ x₀ : H, v₁ t₀ x₀ < v₂ t₀ x₀) :
    ∃ tStar ∈ Ioo a T, ∃ x₀ : H, 0 < v₂ tStar x₀ - v₁ tStar x₀ := by
  obtain ⟨t₀, ht₀, x₀, hlt⟩ := hcontra
  have ht₀_lt : t₀ < T := by
    rcases ht₀.2.eq_or_lt with rfl | hltT
    · exact absurd hlt (not_lt.mpr (hterm x₀))
    · exact hltT
  rcases ht₀.1.eq_or_lt with rfl | ha_lt
  · have hcont_t : ContinuousOn (fun t ↦ v₂ t x₀ - v₁ t x₀) (Icc a T) := by
      have hmap : MapsTo (fun t : ℝ ↦ (t, x₀)) (Icc a T) (Icc a T ×ˢ Set.univ) :=
        fun t ht ↦ ⟨ht, mem_univ _⟩
      exact (hv₂_cont.comp (continuousOn_id.prodMk continuousOn_const) hmap).sub
        (hv₁_cont.comp (continuousOn_id.prodMk continuousOn_const) hmap)
    have hpos : 0 < v₂ a x₀ - v₁ a x₀ := sub_pos.mpr hlt
    have hmem := (hcont_t a (left_mem_Icc.mpr haT.le)).eventually (Ioi_mem_nhds hpos)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    let tStar : ℝ := a + min ((T - a) / 2) (δ / 2)
    have hmin_pos : 0 < min ((T - a) / 2) (δ / 2) :=
      lt_min (half_pos (sub_pos.mpr haT)) (half_pos hδ_pos)
    have htStar_Ioo : tStar ∈ Ioo a T := ⟨by dsimp only [tStar]; linarith,
      by dsimp only [tStar]; linarith [min_le_left ((T - a) / 2) (δ / 2)]⟩
    have htStar_ball : tStar ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have h1 : 0 < tStar - a := sub_pos.mpr htStar_Ioo.1
      rw [abs_of_pos h1]
      dsimp only [tStar]
      linarith [min_le_right ((T - a) / 2) (δ / 2)]
    exact ⟨tStar, htStar_Ioo, x₀, hδ ⟨htStar_ball, Ioo_subset_Icc_self htStar_Ioo⟩⟩
  · exact ⟨t₀, ⟨ha_lt, ht₀_lt⟩, x₀, sub_pos.mpr hlt⟩

private noncomputable def doublingPsi {H : Type*} [NormedAddCommGroup H]
    (v₁ v₂ : ℝ → H → ℝ) (a KL Mv R₀ γ ε : ℝ) (p : ℝ × H × H) : ℝ :=
  v₂ p.1 p.2.1 - v₁ p.1 p.2.2 - ‖p.2.1 - p.2.2‖ ^ 2 / (2 * ε) -
    barrierPhi a KL Mv R₀ γ p.1 p.2.1 - barrierPhi a KL Mv R₀ γ p.1 p.2.2

private noncomputable def doublingPhi {H : Type*} [NormedAddCommGroup H]
    (v₁ v₂ : ℝ → H → ℝ) (a KL Mv R₀ γ ε δ : ℝ) (q : (ℝ × H) × (ℝ × H)) : ℝ :=
  v₂ q.1.1 q.1.2 - v₁ q.2.1 q.2.2 - ‖q.1.2 - q.2.2‖ ^ 2 / (2 * ε) -
    (q.1.1 - q.2.1) ^ 2 / (2 * δ) -
    barrierPhi a KL Mv R₀ γ q.1.1 q.1.2 - barrierPhi a KL Mv R₀ γ q.2.1 q.2.2

private lemma continuousOn_doublingPhi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v₁ v₂ : ℝ → H → ℝ} {a T KL Mv R₀ γ t_lo : ℝ} {K_box : Set H}
    (ht_lo : a < t_lo)
    (hv₁_cont : ContinuousOn (Function.uncurry v₁) (Icc a T ×ˢ Set.univ))
    (hv₂_cont : ContinuousOn (Function.uncurry v₂) (Icc a T ×ˢ Set.univ))
    (ε δ : ℝ) :
    ContinuousOn (doublingPhi v₁ v₂ a KL Mv R₀ γ ε δ)
      ((Icc t_lo T ×ˢ K_box) ×ˢ (Icc t_lo T ×ˢ K_box)) := by
  let S : Set (ℝ × H) := Icc t_lo T ×ˢ K_box
  have hφ : ContinuousOn (fun q : ℝ × H ↦ barrierPhi a KL Mv R₀ γ q.1 q.2)
      (Icc t_lo T ×ˢ Set.univ) :=
    ((contDiffOn_barrierPhi a KL Mv R₀ γ).continuousOn).mono
      (prod_mono (fun t ht ↦ ht_lo.trans_le ht.1) Subset.rfl)
  have hv2 : ContinuousOn (fun q : (ℝ × H) × (ℝ × H) ↦ v₂ q.1.1 q.1.2) (S ×ˢ S) :=
    hv₂_cont.comp continuous_fst.continuousOn
      fun q hq ↦ ⟨⟨ht_lo.le.trans hq.1.1.1, hq.1.1.2⟩, mem_univ _⟩
  have hv1 : ContinuousOn (fun q : (ℝ × H) × (ℝ × H) ↦ v₁ q.2.1 q.2.2) (S ×ˢ S) :=
    hv₁_cont.comp continuous_snd.continuousOn
      fun q hq ↦ ⟨⟨ht_lo.le.trans hq.2.1.1, hq.2.1.2⟩, mem_univ _⟩
  have hx_diff : ContinuousOn (fun q : (ℝ × H) × (ℝ × H) ↦ ‖q.1.2 - q.2.2‖ ^ 2 / (2 * ε))
      (S ×ˢ S) :=
    (((((continuous_snd.comp continuous_fst).sub
      (continuous_snd.comp continuous_snd)).norm).pow 2).div_const (2 * ε)).continuousOn
  have ht_diff : ContinuousOn (fun q : (ℝ × H) × (ℝ × H) ↦ (q.1.1 - q.2.1) ^ 2 / (2 * δ))
      (S ×ˢ S) :=
    ((((continuous_fst.comp continuous_fst).sub
      (continuous_fst.comp continuous_snd)).pow 2).div_const (2 * δ)).continuousOn
  have hφ1 : ContinuousOn (fun q : (ℝ × H) × (ℝ × H) ↦ barrierPhi a KL Mv R₀ γ q.1.1 q.1.2)
      (S ×ˢ S) :=
    hφ.comp continuous_fst.continuousOn fun q hq ↦ ⟨hq.1.1, mem_univ _⟩
  have hφ2 : ContinuousOn (fun q : (ℝ × H) × (ℝ × H) ↦ barrierPhi a KL Mv R₀ γ q.2.1 q.2.2)
      (S ×ˢ S) :=
    hφ.comp continuous_snd.continuousOn fun q hq ↦ ⟨hq.2.1, mem_univ _⟩
  unfold doublingPhi
  exact ((((hv2.sub hv1).sub hx_diff).sub ht_diff).sub hφ1).sub hφ2

private lemma continuousOn_doublingPsi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v₁ v₂ : ℝ → H → ℝ} {a T KL Mv R₀ γ t_lo : ℝ} {K_box : Set H}
    (ht_lo : a < t_lo)
    (hv₁_cont : ContinuousOn (Function.uncurry v₁) (Icc a T ×ˢ Set.univ))
    (hv₂_cont : ContinuousOn (Function.uncurry v₂) (Icc a T ×ˢ Set.univ))
    (ε : ℝ) :
    ContinuousOn (doublingPsi v₁ v₂ a KL Mv R₀ γ ε) (Icc t_lo T ×ˢ (K_box ×ˢ K_box)) := by
  have hmap : Continuous (fun p : ℝ × H × H ↦ ((p.1, p.2.1), (p.1, p.2.2))) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hcomp :
      ContinuousOn
        (fun p : ℝ × H × H ↦ doublingPhi v₁ v₂ a KL Mv R₀ γ ε 1 ((p.1, p.2.1), (p.1, p.2.2)))
        (Icc t_lo T ×ˢ (K_box ×ˢ K_box)) :=
    (continuousOn_doublingPhi ht_lo hv₁_cont hv₂_cont ε 1).comp hmap.continuousOn
      fun p hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.1, hp.2.2⟩⟩
  refine hcomp.congr fun p _ ↦ ?_
  dsimp only [doublingPsi, doublingPhi]
  simp

private lemma viscosity_comparison_step {H U₀ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace U₀]
    {f : ℝ → H → U₀ → H} {U : Set U₀} {a T Lf M₀ Mv R₀ γ ε δ B : ℝ}
    (hf : IsControlFlowFieldOn f U a T Lf) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hM₀_nn : 0 ≤ M₀) (hM₀ : ∀ s ∈ Icc a T, ∀ u ∈ U, ‖f s 0 u‖ ≤ M₀)
    (hMv_nn : 0 ≤ Mv) (hγ : 0 < γ) (hε : 0 < ε) (hδ : 0 < δ) (haT : a < T)
    {v₁ v₂ : ℝ → H → ℝ}
    (hv₁_super :
      IsBackwardHJBViscositySupersolOn (mayerHamiltonian f U) (Ioo a T ×ˢ Set.univ) v₁)
    (hv₂_sub :
      IsBackwardHJBViscositySubsolOn (mayerHamiltonian f U) (Ioo a T ×ˢ Set.univ) v₂)
    {t s : ℝ} {x y : H} (ht_Ioo : t ∈ Ioo a T) (hs_Ioo : s ∈ Ioo a T)
    (hx_norm : ‖x‖ ≤ B) (hy_norm : ‖y‖ ≤ B)
    (hmax : IsLocalMaxOn
      (fun q : ℝ × H ↦ v₂ q.1 q.2 - xiUpper a (M₀ + Lf) Mv R₀ γ ε δ s y q)
      (Ioo a T ×ˢ Set.univ) (t, x))
    (hmin : IsLocalMinOn
      (fun q : ℝ × H ↦ v₁ q.1 q.2 - xiLower a (M₀ + Lf) Mv R₀ γ ε δ t x q)
      (Ioo a T ×ˢ Set.univ) (s, y))
    (hquad : Lf * ‖x - y‖ ^ 2 / ε < γ / (2 * (T - a) ^ 2))
    (htime_f : ∃ C : ℝ, C * ((2 * B + 1) / ε + 1) ≤ γ / (2 * (T - a) ^ 2) ∧
      ∀ u ∈ U, ‖f s x u - f t x u‖ ≤ C) :
    False := by
  let KL : ℝ := M₀ + Lf
  have htx_Icc : t ∈ Icc a T := Ioo_subset_Icc_self ht_Ioo
  have hsy_Icc : s ∈ Icc a T := Ioo_subset_Icc_self hs_Ioo
  have hsub_pde := (isBackwardHJBViscositySubsolOn_iff.mp hv₂_sub) (xiUpper a KL Mv R₀ γ ε δ s y)
    (contDiffOn_xiUpper a T KL Mv R₀ γ ε δ s y) (t, x) ⟨ht_Ioo, mem_univ _⟩ hmax
  have hsup_pde := (isBackwardHJBViscositySupersolOn_iff.mp hv₁_super)
    (xiLower a KL Mv R₀ γ ε δ t x)
    (contDiffOn_xiLower a T KL Mv R₀ γ ε δ t x) (s, y) ⟨hs_Ioo, mem_univ _⟩ hmin
  dsimp only at hsub_pde hsup_pde
  rw [deriv_xiUpper a KL Mv R₀ γ ε δ s y ht_Ioo.1 x hδ.ne',
    gradient_xiUpper a KL Mv R₀ γ ε δ s y t x hε.ne'] at hsub_pde
  rw [deriv_xiLower a KL Mv R₀ γ ε δ t x hs_Ioo.1 y hδ.ne',
    gradient_xiLower a KL Mv R₀ γ ε δ t x s y hε.ne'] at hsup_pde
  let p : H := ε⁻¹ • (x - y)
  let q₂ : H := gradient (fun z ↦ barrierPhi a KL Mv R₀ γ t z) x
  let q₁ : H := gradient (fun z ↦ barrierPhi a KL Mv R₀ γ s z) y
  have hH_sub_q2 : mayerHamiltonian f U t x p - mayerHamiltonian f U t x (p + q₂) ≤
      (M₀ + Lf * ‖x‖) * ‖q₂‖ := by
    have habs := abs_mayerHamiltonian_sub_costate_le hU_ne hf hU_comp hM₀ htx_Icc x p (p + q₂)
    rw [sub_add_cancel_left, norm_neg] at habs
    exact (abs_le.mp habs).2
  have hH_sub_q1 : mayerHamiltonian f U s y (p - q₁) - mayerHamiltonian f U s y p ≤
      (M₀ + Lf * ‖y‖) * ‖q₁‖ := by
    have habs := abs_mayerHamiltonian_sub_costate_le hU_ne hf hU_comp hM₀ hsy_Icc y (p - q₁) p
    rw [sub_sub_cancel_left, norm_neg] at habs
    exact (abs_le.mp habs).2
  have hH_state : mayerHamiltonian f U s y p - mayerHamiltonian f U s x p ≤
      Lf * ‖x - y‖ ^ 2 / ε := by
    have habs := abs_mayerHamiltonian_sub_state_le hU_ne hf hU_comp hsy_Icc y x p
    have hnorm : Lf * ‖p‖ * ‖y - x‖ = Lf * ‖x - y‖ ^ 2 / ε := by
      dsimp only [p]
      rw [norm_sub_rev, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
      field_simp
    rw [hnorm] at habs
    exact (abs_le.mp habs).2
  obtain ⟨C, hC_bd, hC_f⟩ := htime_f
  have hC_nn : 0 ≤ C := by
    obtain ⟨u₀, hu₀⟩ := hU_ne
    exact (norm_nonneg _).trans (hC_f u₀ hu₀)
  have hH_time : mayerHamiltonian f U s x p - mayerHamiltonian f U t x p ≤
      γ / (2 * (T - a) ^ 2) := by
    have habs := abs_mayerHamiltonian_sub_time_le hU_ne
      (bddAbove_image_inner_neg hf hU_comp hsy_Icc x p)
      (bddAbove_image_inner_neg hf hU_comp htx_Icc x p) hC_f
    have hp_norm : ‖p‖ ≤ (2 * B + 1) / ε + 1 := by
      have hxy : ‖x - y‖ ≤ 2 * B := (norm_sub_le x y).trans (by linarith)
      dsimp only [p]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
      have h1 : ε⁻¹ * ‖x - y‖ ≤ (2 * B) / ε := by
        calc ε⁻¹ * ‖x - y‖ ≤ ε⁻¹ * (2 * B) := mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hε.le)
          _ = (2 * B) / ε := by ring
      have h2 : (2 * B) / ε ≤ (2 * B + 1) / ε := div_le_div_of_nonneg_right (by linarith) hε.le
      linarith
    have hCp : C * ‖p‖ ≤ γ / (2 * (T - a) ^ 2) :=
      (mul_le_mul_of_nonneg_left hp_norm hC_nn).trans hC_bd
    exact (abs_le.mp habs).2.trans hCp
  have hφ_t := barrierPhi_pde_ineq (R₀ := R₀) hM₀_nn hf.lip_nonneg hMv_nn hγ ht_Ioo x
  have hφ_s := barrierPhi_pde_ineq (R₀ := R₀) hM₀_nn hf.lip_nonneg hMv_nn hγ hs_Ioo y
  change -((t - s) / δ + deriv (fun τ ↦ barrierPhi a KL Mv R₀ γ τ x) t) +
    mayerHamiltonian f U t x (p + q₂) ≤ 0 at hsub_pde
  change 0 ≤ -((t - s) / δ - deriv (fun τ ↦ barrierPhi a KL Mv R₀ γ τ y) s) +
    mayerHamiltonian f U s y (p - q₁) at hsup_pde
  change γ / (T - a) ^ 2 ≤
    -deriv (fun τ ↦ barrierPhi a KL Mv R₀ γ τ x) t - (M₀ + Lf * ‖x‖) * ‖q₂‖ at hφ_t
  change γ / (T - a) ^ 2 ≤
    -deriv (fun τ ↦ barrierPhi a KL Mv R₀ γ τ y) s - (M₀ + Lf * ‖y‖) * ‖q₁‖ at hφ_s
  have hγ_half : γ / (2 * (T - a) ^ 2) = (γ / (T - a) ^ 2) / 2 := by
    rw [mul_comm 2 ((T - a) ^ 2), ← div_div]
  rw [hγ_half] at hquad hH_time
  have hG_pos : 0 < γ / (T - a) ^ 2 := div_pos hγ (sq_pos_of_pos (sub_pos.mpr haT))
  linarith

end ComparisonHelpers

/-- **Crandall–Lions Backward HJB Viscosity Comparison Principle**: over a finite-dimensional real
Hilbert space `H` and compact nonempty control set `U ⊆ U₀` with regular flow field `f` on
`[a, T]`, any continuous viscosity subsolution `v₂` and continuous viscosity supersolution `v₁` on
`(a, T) × H` for `mayerHamiltonian f U` satisfying `v₂ T x ≤ v₁ T x` for all `x : H` satisfy
`v₂ t x ≤ v₁ t x` everywhere on `[a, T] × H`. -/
theorem controlMayer_hjb_comparison
    {H U₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [TopologicalSpace U₀] {f : ℝ → H → U₀ → H} {U : Set U₀} {a T Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a T Lf) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {v₁ v₂ : ℝ → H → ℝ}
    (hv₁_cont : ContinuousOn (Function.uncurry v₁) (Icc a T ×ˢ Set.univ))
    (hv₂_cont : ContinuousOn (Function.uncurry v₂) (Icc a T ×ˢ Set.univ))
    (hv₁_super :
      IsBackwardHJBViscositySupersolOn (mayerHamiltonian f U) (Ioo a T ×ˢ Set.univ) v₁)
    (hv₂_sub :
      IsBackwardHJBViscositySubsolOn (mayerHamiltonian f U) (Ioo a T ×ˢ Set.univ) v₂)
    (hterm : ∀ x : H, v₂ T x ≤ v₁ T x) :
    ∀ t ∈ Icc a T, ∀ x : H, v₂ t x ≤ v₁ t x := by
  rcases hf.le.eq_or_lt with rfl | haT
  · intro t ht x
    rw [le_antisymm ht.2 ht.1]
    exact hterm x
  by_contra hnot
  push Not at hnot
  obtain ⟨tStar, htStar, x₀, hpos⟩ :=
    exists_interior_time_pos haT hv₁_cont hv₂_cont hterm hnot
  let η : ℝ := (v₂ tStar x₀ - v₁ tStar x₀) / 2
  have hη_pos : 0 < η := half_pos hpos
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hf.exists_bound_zero hU_comp
  let KL : ℝ := M₀ + Lf
  have hKL_nn : 0 ≤ KL := add_nonneg hM₀_nn hf.lip_nonneg
  let R₀ : ℝ := radialWeight x₀ * Real.exp (-KL * (tStar - a))
  let B : ℝ := (R₀ + 2) * Real.exp (KL * (T - a))
  have hR₀_pos : 0 < R₀ := mul_pos (radialWeight_pos x₀) (Real.exp_pos _)
  have hB_pos : 0 < B := mul_pos (by linarith) (Real.exp_pos _)
  let K_box : Set H := Metric.closedBall (0 : H) B
  have hx₀_K : x₀ ∈ K_box := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx₀_le : ‖x₀‖ ≤ R₀ * Real.exp (KL * (tStar - a)) := by
      calc ‖x₀‖ ≤ radialWeight x₀ := norm_le_radialWeight x₀
        _ = R₀ * Real.exp (KL * (tStar - a)) := by
            dsimp only [R₀]
            rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have hexp_le : Real.exp (KL * (tStar - a)) ≤ Real.exp (KL * (T - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right htStar.2.le a) hKL_nn)
    calc ‖x₀‖ ≤ R₀ * Real.exp (KL * (tStar - a)) := hx₀_le
      _ ≤ (R₀ + 2) * Real.exp (KL * (tStar - a)) := by gcongr; linarith
      _ ≤ B := by dsimp only [B]; gcongr
  have hK_comp : IsCompact K_box := isCompact_closedBall (0 : H) B
  have hK_ne : K_box.Nonempty := ⟨x₀, hx₀_K⟩
  have hSK_comp : IsCompact (Icc a T ×ˢ K_box) := isCompact_Icc.prod hK_comp
  have hSK_ne : (Icc a T ×ˢ K_box).Nonempty := ⟨(tStar, x₀), Ioo_subset_Icc_self htStar, hx₀_K⟩
  have hv_bdd : ∃ Mv : ℝ, 0 ≤ Mv ∧
      ∀ t ∈ Icc a T, ∀ x ∈ K_box, ∀ s ∈ Icc a T, ∀ y ∈ K_box, v₂ t x - v₁ s y ≤ Mv := by
    let P : Set ((ℝ × H) × (ℝ × H)) := (Icc a T ×ˢ K_box) ×ˢ (Icc a T ×ˢ K_box)
    have hcont_diff : ContinuousOn (fun q : (ℝ × H) × (ℝ × H) ↦ v₂ q.1.1 q.1.2 - v₁ q.2.1 q.2.2)
        P := by
      have hsub1 : MapsTo Prod.fst P (Icc a T ×ˢ Set.univ) := fun q hq ↦ ⟨hq.1.1, mem_univ _⟩
      have hsub2 : MapsTo Prod.snd P (Icc a T ×ˢ Set.univ) := fun q hq ↦ ⟨hq.2.1, mem_univ _⟩
      exact (hv₂_cont.comp continuous_fst.continuousOn hsub1).sub
        (hv₁_cont.comp continuous_snd.continuousOn hsub2)
    obtain ⟨qmax, _, hmax⟩ :=
      (hSK_comp.prod hSK_comp).exists_isMaxOn (hSK_ne.prod hSK_ne) hcont_diff
    refine ⟨max 0 (v₂ qmax.1.1 qmax.1.2 - v₁ qmax.2.1 qmax.2.2), le_max_left _ _, ?_⟩
    intro t ht x hx s hs y hy
    exact (hmax (show ((t, x), (s, y)) ∈ P from ⟨⟨ht, hx⟩, ⟨hs, hy⟩⟩)).trans (le_max_right _ _)
  obtain ⟨Mv, hMv_nn, hMv⟩ := hv_bdd
  let γ : ℝ := η * (tStar - a) / 4
  have hγ_pos : 0 < γ := by
    have : 0 < tStar - a := sub_pos.mpr htStar.1
    positivity
  have h2γ_lt : 2 * γ / (tStar - a) < η := by
    have ht_ne : tStar - a ≠ 0 := (sub_pos.mpr htStar.1).ne'
    dsimp only [γ]
    rw [show 2 * (η * (tStar - a) / 4) / (tStar - a) = η / 2 by field_simp [ht_ne]; norm_num]
    linarith
  let t_lo : ℝ := a + min ((tStar - a) / 2) (γ / (Mv + 3))
  have ht_lo_Ioo : t_lo ∈ Ioo a tStar := by
    have h1 : 0 < min ((tStar - a) / 2) (γ / (Mv + 3)) :=
      lt_min (half_pos (sub_pos.mpr htStar.1)) (div_pos hγ_pos (by linarith))
    have h2 : min ((tStar - a) / 2) (γ / (Mv + 3)) ≤ (tStar - a) / 2 := min_le_left _ _
    exact ⟨by dsimp only [t_lo]; linarith, by dsimp only [t_lo]; linarith [htStar.1]⟩
  have ht_lo_bound : Mv + 2 < γ / (t_lo - a) := by
    have hpos_t : 0 < t_lo - a := sub_pos.mpr ht_lo_Ioo.1
    have hle_t : t_lo - a ≤ γ / (Mv + 3) := by
      dsimp only [t_lo]; linarith [min_le_right ((tStar - a) / 2) (γ / (Mv + 3))]
    have hge : Mv + 3 ≤ γ / (t_lo - a) := (le_div_iff₀ hpos_t).mpr (by
      calc (Mv + 3) * (t_lo - a) ≤ (Mv + 3) * (γ / (Mv + 3)) :=
            mul_le_mul_of_nonneg_left hle_t (by linarith)
        _ = γ := mul_div_cancel₀ _ (by linarith))
    linarith
  have hφ_bdry_norm : ∀ t ∈ Icc t_lo T, ∀ x : H, B ≤ ‖x‖ →
      Mv + 2 ≤ barrierPhi a KL Mv R₀ γ t x := by
    intro t ht x hxB
    have h_exp : Real.exp (-KL * (T - a)) ≤ Real.exp (-KL * (t - a)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have hr_ge : R₀ + 2 ≤ radialWeight x * Real.exp (-KL * (t - a)) := by
      calc R₀ + 2 = B * Real.exp (-KL * (T - a)) := by
            dsimp only [B]
            rw [mul_assoc, ← Real.exp_add, show KL * (T - a) + -KL * (T - a) = 0 by ring,
              Real.exp_zero, mul_one]
        _ ≤ radialWeight x * Real.exp (-KL * (T - a)) :=
            mul_le_mul_of_nonneg_right (hxB.trans (norm_le_radialWeight x)) (Real.exp_pos _).le
        _ ≤ radialWeight x * Real.exp (-KL * (t - a)) :=
            mul_le_mul_of_nonneg_left h_exp (radialWeight_pos x).le
    have hθ_ge := barrierTheta_ge_of_add_one_le (by linarith : 0 ≤ Mv + 2)
      (by linarith : R₀ + 1 + 1 ≤ radialWeight x * Real.exp (-KL * (t - a)))
    have hdiv_nn : 0 ≤ γ / (t - a) :=
      div_nonneg hγ_pos.le (sub_pos.mpr (ht_lo_Ioo.1.trans_le ht.1)).le
    dsimp only [barrierPhi]
    linarith
  let S_box : Set (ℝ × H) := Icc t_lo T ×ˢ K_box
  have hS_box_comp : IsCompact S_box := isCompact_Icc.prod hK_comp
  have hS_box_ne : S_box.Nonempty := ⟨(tStar, x₀), ⟨ht_lo_Ioo.2.le, htStar.2.le⟩, hx₀_K⟩
  let D_box : Set (ℝ × H × H) := Icc t_lo T ×ˢ (K_box ×ˢ K_box)
  have hD_box_comp : IsCompact D_box := isCompact_Icc.prod (hK_comp.prod hK_comp)
  have hD_box_ne : D_box.Nonempty :=
    ⟨(tStar, x₀, x₀), ⟨ht_lo_Ioo.2.le, htStar.2.le⟩, hx₀_K, hx₀_K⟩
  let M_eps : ℝ → ℝ := fun ε ↦ sSup (doublingPsi v₁ v₂ a KL Mv R₀ γ ε '' D_box)
  have hPsi_cont : ∀ ε : ℝ, ContinuousOn (doublingPsi v₁ v₂ a KL Mv R₀ γ ε) D_box := fun ε ↦
    continuousOn_doublingPsi ht_lo_Ioo.1 hv₁_cont hv₂_cont ε
  have hM_att : ∀ ε : ℝ, ∃ p ∈ D_box,
      IsMaxOn (doublingPsi v₁ v₂ a KL Mv R₀ γ ε) D_box p ∧
        doublingPsi v₁ v₂ a KL Mv R₀ γ ε p = M_eps ε := fun ε ↦ by
    obtain ⟨p, hp, hmax⟩ := hD_box_comp.exists_isMaxOn hD_box_ne (hPsi_cont ε)
    refine ⟨p, hp, hmax, le_antisymm ?_ ?_⟩
    · exact le_csSup (hD_box_comp.image_of_continuousOn (hPsi_cont ε)).bddAbove ⟨p, hp, rfl⟩
    · refine csSup_le (hD_box_ne.image _) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hmax hq
  have hM_gt_eta : ∀ ε : ℝ, η < M_eps ε := fun ε ↦ by
    have hθ0 : barrierTheta (Mv + 2) (R₀ + 1) (radialWeight x₀ * Real.exp (-KL * (tStar - a))) =
        0 :=
      barrierTheta_eq_zero_of_le (Mv + 2) (by dsimp only [R₀]; linarith)
    have hφ0 : barrierPhi a KL Mv R₀ γ tStar x₀ = γ / (tStar - a) := by
      dsimp only [barrierPhi]; rw [hθ0, zero_add]
    have hval : doublingPsi v₁ v₂ a KL Mv R₀ γ ε (tStar, x₀, x₀) = 2 * η - 2 * γ / (tStar - a) := by
      dsimp only [doublingPsi, η]
      rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, hφ0]
      ring
    have hle : doublingPsi v₁ v₂ a KL Mv R₀ γ ε (tStar, x₀, x₀) ≤ M_eps ε :=
      le_csSup (hD_box_comp.image_of_continuousOn (hPsi_cont ε)).bddAbove
        ⟨(tStar, x₀, x₀), ⟨⟨ht_lo_Ioo.2.le, htStar.2.le⟩, hx₀_K, hx₀_K⟩, rfl⟩
    linarith [h2γ_lt]
  have hM_le_Mv : ∀ {ε : ℝ}, 0 < ε → M_eps ε ≤ Mv := fun {ε} hε ↦ by
    refine csSup_le (hD_box_ne.image _) ?_
    rintro _ ⟨⟨t, x, y⟩, hmem, rfl⟩
    have hv_le := hMv t ⟨ht_lo_Ioo.1.le.trans hmem.1.1, hmem.1.2⟩ x hmem.2.1
      t ⟨ht_lo_Ioo.1.le.trans hmem.1.1, hmem.1.2⟩ y hmem.2.2
    have hsq_nn : 0 ≤ ‖x - y‖ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
    have hφx := barrierPhi_nonneg a KL Mv R₀ γ hMv_nn hγ_pos.le (ht_lo_Ioo.1.trans_le hmem.1.1) x
    have hφy := barrierPhi_nonneg a KL Mv R₀ γ hMv_nn hγ_pos.le (ht_lo_Ioo.1.trans_le hmem.1.1) y
    dsimp only [doublingPsi]
    linarith
  have hv1_uc : UniformContinuousOn (fun y : H ↦ v₁ T y) K_box := by
    have hcont : ContinuousOn (fun y : H ↦ v₁ T y) K_box :=
      hv₁_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun y _ ↦ ⟨right_mem_Icc.mpr haT.le, mem_univ _⟩
    exact hK_comp.uniformContinuousOn_of_continuous hcont
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp hv1_uc (η / 2) (half_pos hη_pos)
  let ε₀ : ℝ := δ_uc ^ 2 / (2 * (Mv + 1))
  have hε₀_pos : 0 < ε₀ := by positivity
  let μ : ℝ := γ / (16 * (Lf + 1) * (T - a) ^ 2)
  have hμ_pos : 0 < μ := by
    have hTa : 0 < T - a := sub_pos.mpr haT
    have hLf : 0 ≤ Lf := hf.lip_nonneg
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (Mv / μ)
  have hNMv : Mv < (N : ℝ) * μ := by
    calc Mv = (Mv / μ) * μ := (div_mul_cancel₀ Mv hμ_pos.ne').symm
      _ < (N : ℝ) * μ := mul_lt_mul_of_pos_right hN hμ_pos
  let a_seq : ℕ → ℝ := fun k ↦ M_eps (ε₀ / (2 : ℝ) ^ k)
  have hk_exists : ∃ k < N, a_seq k - a_seq (k + 1) < μ := by
    by_contra hnone
    push Not at hnone
    have hsum_ge : (N : ℝ) * μ ≤ ∑ k ∈ Finset.range N, (a_seq k - a_seq (k + 1)) := by
      calc (N : ℝ) * μ = ∑ _k ∈ Finset.range N, μ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range N, (a_seq k - a_seq (k + 1)) :=
            Finset.sum_le_sum fun k hk ↦ hnone k (Finset.mem_range.mp hk)
    have htele : ∑ k ∈ Finset.range N, (a_seq k - a_seq (k + 1)) = a_seq 0 - a_seq N := by
      simpa using Finset.sum_range_sub' a_seq N
    have ha0_le : a_seq 0 ≤ Mv := hM_le_Mv (by simpa using hε₀_pos)
    have haN_nn : 0 ≤ a_seq N := hη_pos.le.trans (hM_gt_eta _).le
    linarith
  obtain ⟨k₀, _, hk₀⟩ := hk_exists
  let ε : ℝ := ε₀ / (2 : ℝ) ^ (k₀ + 1)
  have hε_pos : 0 < ε := by positivity
  have h2ε_eq : 2 * ε = ε₀ / (2 : ℝ) ^ k₀ := by
    dsimp only [ε]; rw [pow_succ]; field_simp
  have hdiff_ε : M_eps (2 * ε) - M_eps ε < μ := by rwa [h2ε_eq]
  have hε_le : 2 * ε * (Mv + 1) < δ_uc ^ 2 := by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k₀ + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (k₀ + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le k₀))
    have hε_half : ε ≤ ε₀ / 2 := by
      dsimp only [ε]
      exact div_le_div_of_nonneg_left hε₀_pos.le (by norm_num) hpow
    calc 2 * ε * (Mv + 1) ≤ 2 * (ε₀ / 2) * (Mv + 1) := by gcongr
      _ = ε₀ * (Mv + 1) := by ring
      _ = δ_uc ^ 2 / 2 := by dsimp only [ε₀]; field_simp
      _ < δ_uc ^ 2 := by linarith [sq_pos_of_pos hδ_uc_pos]
  have h_eps_props : ∀ t x y, (t, x, y) ∈ D_box → doublingPsi v₁ v₂ a KL Mv R₀ γ ε (t, x, y) =
      M_eps ε → t < T ∧ Lf * ‖x - y‖ ^ 2 / ε < γ / (2 * (T - a) ^ 2) := by
    intro t x y hmem hpeq
    have hη_le : η ≤ doublingPsi v₁ v₂ a KL Mv R₀ γ ε (t, x, y) := hpeq.symm ▸ (hM_gt_eta ε).le
    have hxy_sq : ‖x - y‖ ^ 2 ≤ 2 * ε * (Mv + 1) := by
      have hv_le := hMv t ⟨ht_lo_Ioo.1.le.trans hmem.1.1, hmem.1.2⟩ x hmem.2.1
        t ⟨ht_lo_Ioo.1.le.trans hmem.1.1, hmem.1.2⟩ y hmem.2.2
      have hφx := barrierPhi_nonneg a KL Mv R₀ γ hMv_nn hγ_pos.le (ht_lo_Ioo.1.trans_le hmem.1.1) x
      have hφy := barrierPhi_nonneg a KL Mv R₀ γ hMv_nn hγ_pos.le (ht_lo_Ioo.1.trans_le hmem.1.1) y
      have hdiv_le : ‖x - y‖ ^ 2 / (2 * ε) ≤ Mv := by
        dsimp only [doublingPsi] at hη_le; linarith
      have hmul := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp hdiv_le
      linarith [hmul, show Mv * (2 * ε) = 2 * ε * Mv by ring]
    have hlt_T : t < T := by
      rcases (show t ≤ T from hmem.1.2).eq_or_lt with htT | hlt
      · exfalso
        have hxy_dist : dist x y < δ_uc := by
          rw [dist_eq_norm]
          exact lt_of_pow_lt_pow_left₀ 2 hδ_uc_pos.le (hxy_sq.trans_lt hε_le)
        have hv1_diff : |v₁ T x - v₁ T y| < η / 2 := by
          simpa [Real.dist_eq] using hδ_uc x hmem.2.1 y hmem.2.2 hxy_dist
        have hv21 : v₂ T x - v₁ T y < η / 2 := by
          linarith [hterm x, (abs_lt.mp hv1_diff).2]
        have hφx := barrierPhi_nonneg a KL Mv R₀ γ hMv_nn hγ_pos.le
          (ht_lo_Ioo.1.trans_le (show t_lo ≤ t from hmem.1.1)) x
        have hφy := barrierPhi_nonneg a KL Mv R₀ γ hMv_nn hγ_pos.le
          (ht_lo_Ioo.1.trans_le (show t_lo ≤ t from hmem.1.1)) y
        have hsq_nn : 0 ≤ ‖x - y‖ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
        have hbad : doublingPsi v₁ v₂ a KL Mv R₀ γ ε (T, x, y) < η / 2 := by
          dsimp only [doublingPsi]
          rw [htT] at hφx hφy
          linarith
        rw [htT] at hη_le
        linarith
      · exact hlt
    have hquad : Lf * ‖x - y‖ ^ 2 / ε < γ / (2 * (T - a) ^ 2) := by
      have h2ε_ge : doublingPsi v₁ v₂ a KL Mv R₀ γ (2 * ε) (t, x, y) ≤ M_eps (2 * ε) :=
        le_csSup (hD_box_comp.image_of_continuousOn (hPsi_cont (2 * ε))).bddAbove
          ⟨(t, x, y), hmem, rfl⟩
      have hstep : ‖x - y‖ ^ 2 / (4 * ε) ≤ M_eps (2 * ε) - M_eps ε := by
        have hsub : doublingPsi v₁ v₂ a KL Mv R₀ γ (2 * ε) (t, x, y) -
            doublingPsi v₁ v₂ a KL Mv R₀ γ ε (t, x, y) = ‖x - y‖ ^ 2 / (4 * ε) := by
          dsimp only [doublingPsi]; ring
        linarith
      have hLf_nn : 0 ≤ Lf := hf.lip_nonneg
      have h1 : Lf * ‖x - y‖ ^ 2 / ε ≤ 4 * (Lf + 1) * (M_eps (2 * ε) - M_eps ε) := by
        calc Lf * ‖x - y‖ ^ 2 / ε = 4 * Lf * (‖x - y‖ ^ 2 / (4 * ε)) := by field_simp
          _ ≤ 4 * (Lf + 1) * (M_eps (2 * ε) - M_eps ε) := by
              nlinarith [div_nonneg (sq_nonneg ‖x - y‖) (by positivity : 0 ≤ 4 * ε)]
      have h2 : 4 * (Lf + 1) * μ = γ / (4 * (T - a) ^ 2) := by
        dsimp only [μ]
        have hTa : T - a ≠ 0 := (sub_pos.mpr haT).ne'
        have hLf1 : Lf + 1 ≠ 0 := by linarith
        field_simp [hTa, hLf1]; ring
      have h3 : 4 * (Lf + 1) * (M_eps (2 * ε) - M_eps ε) < γ / (4 * (T - a) ^ 2) := by
        rw [← h2]; exact mul_lt_mul_of_pos_left hdiff_ε (by linarith)
      have h4 : γ / (4 * (T - a) ^ 2) < γ / (2 * (T - a) ^ 2) := by
        have hTa2 : 0 < (T - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr haT)
        exact div_lt_div_of_pos_left hγ_pos (by positivity) (by linarith)
      linarith
    exact ⟨hlt_T, hquad⟩
  let δ_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ_seq k := fun k ↦ by positivity
  have hPhi_att : ∀ k : ℕ, ∃ q ∈ S_box ×ˢ S_box,
      IsMaxOn (doublingPhi v₁ v₂ a KL Mv R₀ γ ε (δ_seq k)) (S_box ×ˢ S_box) q := fun k ↦
    (hS_box_comp.prod hS_box_comp).exists_isMaxOn (hS_box_ne.prod hS_box_ne)
      (continuousOn_doublingPhi ht_lo_Ioo.1 hv₁_cont hv₂_cont ε (δ_seq k))
  choose z_seq hz_mem hz_max using hPhi_att
  obtain ⟨⟨t_m, x_m, y_m⟩, hm_mem, _, hm_eq⟩ := hM_att ε
  have hz_ge_M : ∀ k : ℕ, M_eps ε ≤ doublingPhi v₁ v₂ a KL Mv R₀ γ ε (δ_seq k) (z_seq k) :=
    fun k ↦ by
      have hdiag : ((t_m, x_m), (t_m, y_m)) ∈ S_box ×ˢ S_box :=
        ⟨⟨hm_mem.1, hm_mem.2.1⟩, ⟨hm_mem.1, hm_mem.2.2⟩⟩
      have hval :
          doublingPhi v₁ v₂ a KL Mv R₀ γ ε (δ_seq k) ((t_m, x_m), (t_m, y_m)) = M_eps ε := by
        rw [← hm_eq]
        dsimp only [doublingPhi, doublingPsi]
        simp
      rw [← hval]
      exact hz_max k hdiag
  have hz_time_sq : ∀ k : ℕ, ((z_seq k).1.1 - (z_seq k).2.1) ^ 2 ≤ 2 * Mv * δ_seq k := fun k ↦ by
    have hη_le : η ≤ doublingPhi v₁ v₂ a KL Mv R₀ γ ε (δ_seq k) (z_seq k) :=
      (hM_gt_eta ε).le.trans (hz_ge_M k)
    have hmem := hz_mem k
    have hv_le := hMv (z_seq k).1.1 ⟨ht_lo_Ioo.1.le.trans hmem.1.1.1, hmem.1.1.2⟩ (z_seq k).1.2
      hmem.1.2 (z_seq k).2.1 ⟨ht_lo_Ioo.1.le.trans hmem.2.1.1, hmem.2.1.2⟩ (z_seq k).2.2 hmem.2.2
    have hsq_x : 0 ≤ ‖(z_seq k).1.2 - (z_seq k).2.2‖ ^ 2 / (2 * ε) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hφ1 := barrierPhi_nonneg a KL Mv R₀ γ hMv_nn hγ_pos.le
      (ht_lo_Ioo.1.trans_le hmem.1.1.1) (z_seq k).1.2
    have hφ2 := barrierPhi_nonneg a KL Mv R₀ γ hMv_nn hγ_pos.le
      (ht_lo_Ioo.1.trans_le hmem.2.1.1) (z_seq k).2.2
    have hdiv_le : ((z_seq k).1.1 - (z_seq k).2.1) ^ 2 / (2 * δ_seq k) ≤ Mv := by
      dsimp only [doublingPhi] at hη_le; linarith
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * δ_seq k)).mp hdiv_le
    linarith [hmul, show Mv * (2 * δ_seq k) = 2 * Mv * δ_seq k by ring]
  have hz_interior_lo : ∀ k : ℕ, t_lo < (z_seq k).1.1 ∧ t_lo < (z_seq k).2.1 ∧
      (z_seq k).1.2 ∈ Metric.ball (0 : H) B ∧ (z_seq k).2.2 ∈ Metric.ball (0 : H) B := fun k ↦ by
    have hη_le : η ≤ doublingPhi v₁ v₂ a KL Mv R₀ γ ε (δ_seq k) (z_seq k) :=
      (hM_gt_eta ε).le.trans (hz_ge_M k)
    have hmem := hz_mem k
    have hv_le := hMv (z_seq k).1.1 ⟨ht_lo_Ioo.1.le.trans hmem.1.1.1, hmem.1.1.2⟩ (z_seq k).1.2
      hmem.1.2 (z_seq k).2.1 ⟨ht_lo_Ioo.1.le.trans hmem.2.1.1, hmem.2.1.2⟩ (z_seq k).2.2 hmem.2.2
    have hsq_x : 0 ≤ ‖(z_seq k).1.2 - (z_seq k).2.2‖ ^ 2 / (2 * ε) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hsq_t : 0 ≤ ((z_seq k).1.1 - (z_seq k).2.1) ^ 2 / (2 * δ_seq k) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hφ1 := barrierPhi_nonneg a KL Mv R₀ γ hMv_nn hγ_pos.le
      (ht_lo_Ioo.1.trans_le hmem.1.1.1) (z_seq k).1.2
    have hφ2 := barrierPhi_nonneg a KL Mv R₀ γ hMv_nn hγ_pos.le
      (ht_lo_Ioo.1.trans_le hmem.2.1.1) (z_seq k).2.2
    have hφ1_lt : barrierPhi a KL Mv R₀ γ (z_seq k).1.1 (z_seq k).1.2 < Mv + 2 := by
      dsimp only [doublingPhi] at hη_le; linarith
    have hφ2_lt : barrierPhi a KL Mv R₀ γ (z_seq k).2.1 (z_seq k).2.2 < Mv + 2 := by
      dsimp only [doublingPhi] at hη_le; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hmem.1.1.1.eq_or_lt with heq | hlt
      · exfalso
        have hle1 : Mv + 2 < barrierPhi a KL Mv R₀ γ (z_seq k).1.1 (z_seq k).1.2 := by
          rw [← heq]
          have hθ_nn := barrierTheta_nonneg (by linarith : 0 ≤ Mv + 2) (R₀ + 1)
            (radialWeight (z_seq k).1.2 * Real.exp (-KL * (t_lo - a)))
          dsimp only [barrierPhi]; linarith [ht_lo_bound]
        linarith
      · exact hlt
    · rcases hmem.2.1.1.eq_or_lt with heq | hlt
      · exfalso
        have hle2 : Mv + 2 < barrierPhi a KL Mv R₀ γ (z_seq k).2.1 (z_seq k).2.2 := by
          rw [← heq]
          have hθ_nn := barrierTheta_nonneg (by linarith : 0 ≤ Mv + 2) (R₀ + 1)
            (radialWeight (z_seq k).2.2 * Real.exp (-KL * (t_lo - a)))
          dsimp only [barrierPhi]; linarith [ht_lo_bound]
        linarith
      · exact hlt
    · rw [Metric.mem_ball, dist_zero_right]
      by_contra hnot_ball
      have hbad := hφ_bdry_norm (z_seq k).1.1 hmem.1.1 (z_seq k).1.2 (not_lt.mp hnot_ball)
      linarith
    · rw [Metric.mem_ball, dist_zero_right]
      by_contra hnot_ball
      have hbad := hφ_bdry_norm (z_seq k).2.1 hmem.2.1 (z_seq k).2.2 (not_lt.mp hnot_ball)
      linarith
  obtain ⟨z_lim, hz_lim_mem, ψ, hψ_mono, hz_tend⟩ :=
    (hS_box_comp.prod hS_box_comp).isSeqCompact hz_mem
  have hs_eq_t : z_lim.2.1 = z_lim.1.1 := by
    have hdiff_tend : Tendsto (fun k ↦ ((z_seq (ψ k)).1.1 - (z_seq (ψ k)).2.1) ^ 2) atTop
        (𝓝 ((z_lim.1.1 - z_lim.2.1) ^ 2)) :=
      (((continuous_fst.comp continuous_fst).sub
        (continuous_fst.comp continuous_snd)).pow 2).continuousAt.tendsto.comp hz_tend
    have hδ_tend : Tendsto (fun k ↦ 2 * Mv * δ_seq (ψ k)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp : Tendsto (fun k ↦ δ_seq (ψ k)) atTop (𝓝 0) :=
        hinv.comp hψ_mono.tendsto_atTop
      simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * Mv)).mul hcomp
    have hsq_le0 : (z_lim.1.1 - z_lim.2.1) ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto hdiff_tend hδ_tend (Eventually.of_forall fun k ↦ hz_time_sq (ψ k))
    linarith [sq_eq_zero_iff.mp (le_antisymm hsq_le0 (sq_nonneg _))]
  let t_ε : ℝ := z_lim.1.1
  let x_ε : H := z_lim.1.2
  let y_ε : H := z_lim.2.2
  have hD_lim : (t_ε, x_ε, y_ε) ∈ D_box := ⟨hz_lim_mem.1.1, hz_lim_mem.1.2, hz_lim_mem.2.2⟩
  have hPsi_lim : doublingPsi v₁ v₂ a KL Mv R₀ γ ε (t_ε, x_ε, y_ε) = M_eps ε := by
    refine le_antisymm ?_ ?_
    · exact le_csSup (hD_box_comp.image_of_continuousOn (hPsi_cont ε)).bddAbove
        ⟨(t_ε, x_ε, y_ε), hD_lim, rfl⟩
    · let F_diag : ((ℝ × H) × (ℝ × H)) → ℝ := fun q ↦
        v₂ q.1.1 q.1.2 - v₁ q.2.1 q.2.2 - ‖q.1.2 - q.2.2‖ ^ 2 / (2 * ε) -
          barrierPhi a KL Mv R₀ γ q.1.1 q.1.2 - barrierPhi a KL Mv R₀ γ q.2.1 q.2.2
      have hF_cont : ContinuousOn F_diag (S_box ×ˢ S_box) := by
        have h_eq : F_diag = fun q ↦ doublingPhi v₁ v₂ a KL Mv R₀ γ ε (1 / 2) q +
            (q.1.1 - q.2.1) ^ 2 / (2 * (1 / 2)) := by
          ext q; dsimp only [F_diag, doublingPhi]; ring
        rw [h_eq]
        exact (continuousOn_doublingPhi ht_lo_Ioo.1 hv₁_cont hv₂_cont ε (1 / 2)).add
          (((((continuous_fst.comp continuous_fst).sub
            (continuous_fst.comp continuous_snd)).pow 2).div_const (2 * (1 / 2)))).continuousOn
      have hF_tend : Tendsto (fun k ↦ F_diag (z_seq (ψ k))) atTop (𝓝 (F_diag z_lim)) :=
        (hF_cont.continuousWithinAt hz_lim_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend
            (Eventually.of_forall fun k ↦ hz_mem (ψ k)))
      have hF_eq : F_diag z_lim = doublingPsi v₁ v₂ a KL Mv R₀ γ ε (t_ε, x_ε, y_ε) := by
        dsimp only [F_diag, doublingPsi, t_ε, x_ε, y_ε]; rw [hs_eq_t]
      rw [← hF_eq]
      exact ge_of_tendsto hF_tend (Eventually.of_forall fun k ↦ by
        have h1 := hz_ge_M (ψ k)
        have hsq_nn : 0 ≤ ((z_seq (ψ k)).1.1 - (z_seq (ψ k)).2.1) ^ 2 / (2 * δ_seq (ψ k)) :=
          div_nonneg (sq_nonneg _) (by positivity)
        dsimp only [doublingPhi] at h1
        dsimp only [F_diag]
        linarith)
  obtain ⟨ht_ε_lt, hquad_ε⟩ := h_eps_props t_ε x_ε y_ε hD_lim hPsi_lim
  let α : ℝ := (γ / (2 * (T - a) ^ 2)) / ((2 * B + 1) / ε + 1)
  have hα_pos : 0 < α := by
    have hTa : 0 < T - a := sub_pos.mpr haT
    positivity
  obtain ⟨δ_f, hδ_f_pos, hδ_f⟩ := exists_delta_time_uniform_norm_sub_lt_on_compact hf hU_comp hU_ne
    hK_comp hK_ne hα_pos
  have ht_ev : ∀ᶠ k in atTop, (z_seq (ψ k)).1.1 < T :=
    ((continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hz_tend).eventually
      (Iio_mem_nhds ht_ε_lt)
  have hs_ev : ∀ᶠ k in atTop, (z_seq (ψ k)).2.1 < T := by
    have htend_s : Tendsto (fun k ↦ (z_seq (ψ k)).2.1) atTop (𝓝 t_ε) := by
      have h1 : Tendsto (fun k ↦ (z_seq (ψ k)).2.1) atTop (𝓝 z_lim.2.1) :=
        (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hz_tend
      rwa [hs_eq_t] at h1
    exact htend_s.eventually (Iio_mem_nhds ht_ε_lt)
  have hst_ev : ∀ᶠ k in atTop, |(z_seq (ψ k)).2.1 - (z_seq (ψ k)).1.1| < δ_f := by
    have hdiff : Tendsto (fun k ↦ (z_seq (ψ k)).2.1 - (z_seq (ψ k)).1.1) atTop (𝓝 0) := by
      have h0 : z_lim.2.1 - z_lim.1.1 = 0 := sub_eq_zero.mpr hs_eq_t
      rw [← h0]
      exact (((continuous_fst.comp continuous_snd).sub
        (continuous_fst.comp continuous_fst)).continuousAt.tendsto.comp hz_tend)
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hdiff δ_f hδ_f_pos
  have hquad_ev : ∀ᶠ k in atTop,
      Lf * ‖(z_seq (ψ k)).1.2 - (z_seq (ψ k)).2.2‖ ^ 2 / ε < γ / (2 * (T - a) ^ 2) := by
    have hq_tend : Tendsto (fun k ↦ Lf * ‖(z_seq (ψ k)).1.2 - (z_seq (ψ k)).2.2‖ ^ 2 / ε) atTop
        (𝓝 (Lf * ‖x_ε - y_ε‖ ^ 2 / ε)) :=
      ((continuous_const.mul ((((continuous_snd.comp continuous_fst).sub
        (continuous_snd.comp continuous_snd)).norm).pow 2)).div_const ε).continuousAt.tendsto.comp
          hz_tend
    exact hq_tend.eventually (Iio_mem_nhds hquad_ε)
  obtain ⟨k, htk_lt, hsk_lt, hstk_lt, hquad_k⟩ :=
    (ht_ev.and (hs_ev.and (hst_ev.and hquad_ev))).exists
  let t : ℝ := (z_seq (ψ k)).1.1
  let x : H := (z_seq (ψ k)).1.2
  let s : ℝ := (z_seq (ψ k)).2.1
  let y : H := (z_seq (ψ k)).2.2
  let δ : ℝ := δ_seq (ψ k)
  obtain ⟨ht_lo_t, ht_lo_s, hx_ball, hy_ball⟩ := hz_interior_lo (ψ k)
  have hmem_k := hz_mem (ψ k)
  have hO_open : IsOpen (Ioo t_lo T ×ˢ Metric.ball (0 : H) B) :=
    isOpen_Ioo.prod Metric.isOpen_ball
  have hO_S : Ioo t_lo T ×ˢ Metric.ball (0 : H) B ⊆ S_box :=
    prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall
  have htx_Ioo : t ∈ Ioo a T := ⟨ht_lo_Ioo.1.trans ht_lo_t, htk_lt⟩
  have hsy_Ioo : s ∈ Ioo a T := ⟨ht_lo_Ioo.1.trans ht_lo_s, hsk_lt⟩
  have hmax_v2 : IsLocalMaxOn (fun q : ℝ × H ↦ v₂ q.1 q.2 - xiUpper a KL Mv R₀ γ ε δ s y q)
      (Ioo a T ×ˢ Set.univ) (t, x) := by
    have hO_nhds : Ioo t_lo T ×ˢ Metric.ball (0 : H) B ∈ 𝓝[Ioo a T ×ˢ Set.univ] (t, x) :=
      nhdsWithin_le_nhds (hO_open.mem_nhds ⟨⟨ht_lo_t, htk_lt⟩, hx_ball⟩)
    refine eventually_of_mem hO_nhds fun q hq ↦ ?_
    have hle : doublingPhi v₁ v₂ a KL Mv R₀ γ ε δ (q, (s, y)) ≤
        doublingPhi v₁ v₂ a KL Mv R₀ γ ε δ ((t, x), (s, y)) :=
      hz_max (ψ k) (show (q, (s, y)) ∈ S_box ×ˢ S_box from ⟨hO_S hq, hmem_k.2⟩)
    dsimp only [doublingPhi, xiUpper] at hle ⊢
    linarith
  have hmin_v1 : IsLocalMinOn (fun q : ℝ × H ↦ v₁ q.1 q.2 - xiLower a KL Mv R₀ γ ε δ t x q)
      (Ioo a T ×ˢ Set.univ) (s, y) := by
    have hO_nhds : Ioo t_lo T ×ˢ Metric.ball (0 : H) B ∈ 𝓝[Ioo a T ×ˢ Set.univ] (s, y) :=
      nhdsWithin_le_nhds (hO_open.mem_nhds ⟨⟨ht_lo_s, hsk_lt⟩, hy_ball⟩)
    refine eventually_of_mem hO_nhds fun q hq ↦ ?_
    have hle : doublingPhi v₁ v₂ a KL Mv R₀ γ ε δ ((t, x), q) ≤
        doublingPhi v₁ v₂ a KL Mv R₀ γ ε δ ((t, x), (s, y)) :=
      hz_max (ψ k) (show ((t, x), q) ∈ S_box ×ˢ S_box from ⟨hmem_k.1, hO_S hq⟩)
    dsimp only [doublingPhi, xiLower] at hle ⊢
    linarith
  have hx_norm : ‖x‖ ≤ B := by
    simpa [K_box, Metric.mem_closedBall, dist_zero_right] using hmem_k.1.2
  have hy_norm : ‖y‖ ≤ B := by
    simpa [K_box, Metric.mem_closedBall, dist_zero_right] using hmem_k.2.2
  refine viscosity_comparison_step hf hU_comp hU_ne hM₀_nn hM₀ hMv_nn hγ_pos hε_pos (hδ_pos (ψ k))
    haT hv₁_super hv₂_sub htx_Ioo hsy_Ioo hx_norm hy_norm hmax_v2 hmin_v1 hquad_k
    ⟨α, le_of_eq (by
      have hden : (2 * B + 1) / ε + 1 ≠ 0 := by positivity
      dsimp only [α]; field_simp [hden]),
      fun u hu ↦ (hδ_f t (Ioo_subset_Icc_self htx_Ioo) s (Ioo_subset_Icc_self hsy_Ioo)
        hstk_lt x hmem_k.1.2 u hu).le⟩

/-! ### 2. Uniqueness of Viscosity Solutions and Exact Reachable Level Sets -/

section UniquenessAndReachability

/-- **Uniqueness of Backward HJB Viscosity Solutions**: over a finite-dimensional real Hilbert
space `H` and pseudometrizable control space `U₀` with nonempty compact `U ⊆ U₀`, regular
controlled vector field `f` on `[a, T]`, and continuous terminal cost `g : H → ℝ`, any continuous
function `v` on `[a, T] × H` that is a backward HJB viscosity solution on `(a, T) × H` with
terminal condition `v T x = g x` coincides with `controlMayerValue f U T g` on `[a, T] × H`. -/
theorem eq_controlMayerValue_of_isBackwardHJBViscositySolOn
    {H U₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → H → U₀ → H} {U : Set U₀} {a T Lf : ℝ} {g : H → ℝ} {v : ℝ → H → ℝ}
    (hf : IsControlFlowFieldOn f U a T Lf) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hg : Continuous g)
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc a T ×ˢ Set.univ))
    (hv_sol : IsBackwardHJBViscositySolOn (mayerHamiltonian f U) (Ioo a T ×ˢ Set.univ) v)
    (hv_term : ∀ x : H, v T x = g x) :
    ∀ t ∈ Icc a T, ∀ x : H, v t x = controlMayerValue f U T g t x := by
  have hV_cont : ContinuousOn (Function.uncurry (controlMayerValue f U T g))
      (Icc a T ×ˢ Set.univ) :=
    continuousOn_controlMayerValue hf hU_comp hU_ne hg
  have hV_sol := (isBackwardHJBViscositySolOn_iff).mp
    (isBackwardHJBViscositySolOn_controlMayerValue hf hU_comp hU_ne hg)
  have hv_sol' := (isBackwardHJBViscositySolOn_iff).mp hv_sol
  have hV_term : ∀ x : H, controlMayerValue f U T g T x = g x :=
    controlMayerValue_terminal f hU_ne T g
  have hle : ∀ t ∈ Icc a T, ∀ x : H, v t x ≤ controlMayerValue f U T g t x :=
    controlMayer_hjb_comparison hf hU_comp hU_ne hV_cont hv_cont hV_sol.1 hv_sol'.2
      fun x ↦ by rw [hv_term x, hV_term x]
  have hge : ∀ t ∈ Icc a T, ∀ x : H, controlMayerValue f U T g t x ≤ v t x :=
    controlMayer_hjb_comparison hf hU_comp hU_ne hv_cont hV_cont hv_sol'.1 hV_sol.2
      fun x ↦ by rw [hv_term x, hV_term x]
  intro t ht x
  exact le_antisymm (hle t ht x) (hge t ht x)

/-- **Optimal Value Attainment for Mayer Control**: under regular flow regularity, compact nonempty
pseudometrizable control set `U`, convex velocity sets on `[t, T]`, and continuous terminal cost
`g : E → ℝ`, there exists an admissible control `u_star` on `[t, T]` achieving
`controlMayerValue f U T g t x = g (controlFlow f T t x u_star)`. -/
theorem controlMayerValue_eq_of_isOptimal
    {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {t T Lf : ℝ}
    (hf : IsControlFlowFieldOn f U t T Lf) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hconv : HasConvexVelocitySetOn f U t T) (x : E) {g : E → ℝ} (hg : Continuous g) :
    ∃ u_star : ℝ → U₀, IsAdmissibleControlOn U t T u_star ∧
      controlMayerValue f U T g t x = g (controlFlow f T t x u_star) := by
  obtain ⟨u_star, hu_star, hopt⟩ := exists_optimalControl_mayer hf hU_comp hU_ne hconv x hg
  have hbdd := bddBelow_image_controlMayer hf hU_comp hg (left_mem_Icc.mpr hf.le) x
  refine ⟨u_star, hu_star, le_antisymm ?_ ?_⟩
  · exact controlMayerValue_le hbdd hu_star
  · exact (le_controlMayerValue_iff hU_ne hbdd).mpr hopt

/-- **Exact Sublevel Characterization of Backward Reachable Sets**: under regular flow regularity,
compact nonempty pseudometrizable control set `U`, convex velocity sets on `[t, T]`, and
continuous target function `g : E → ℝ`, the backward reachable set of `{y | g y ≤ 0}` coincides
with the zero sublevel set `{x | controlMayerValue f U T g t x ≤ 0}`. -/
theorem backwardReachableSet_eq_sublevel_controlMayerValue
    {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {t T Lf : ℝ}
    (hf : IsControlFlowFieldOn f U t T Lf) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hconv : HasConvexVelocitySetOn f U t T) {g : E → ℝ} (hg : Continuous g) :
    backwardReachableSet f U t T {y | g y ≤ 0} = {x | controlMayerValue f U T g t x ≤ 0} := by
  ext x
  simp only [mem_backwardReachableSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, hgu⟩
    have hbdd := bddBelow_image_controlMayer hf hU_comp hg (left_mem_Icc.mpr hf.le) x
    exact (controlMayerValue_le hbdd hu).trans hgu
  · intro hV
    obtain ⟨u_star, hu_star, heq⟩ :=
      controlMayerValue_eq_of_isOptimal hf hU_comp hU_ne hconv x hg
    exact ⟨u_star, hu_star, by rw [← heq]; exact hV⟩

end UniquenessAndReachability

/-! ### 3. Concrete Comparison and Sharpness Witnesses -/

section Witnesses

private lemma isControlFlowFieldOn_scalarIntegrator_cmc :
    IsControlFlowFieldOn (fun (_ : ℝ) (_ u : ℝ) ↦ u) (Icc (-1 : ℝ) 1) 0 1 0 := by
  rw [isControlFlowFieldOn_iff]
  refine ⟨zero_le_one, le_rfl, continuous_snd.continuousOn, fun _ _ _ _ _ _ ↦ ?_⟩
  simp

private lemma mayerHamiltonian_scalarIntegrator_cmc (t x p : ℝ) :
    mayerHamiltonian (fun (_ : ℝ) (_ u : ℝ) ↦ u) (Icc (-1 : ℝ) 1) t x p = |p| := by
  rw [mayerHamiltonian_apply]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨⟪-p, (0 : ℝ)⟫_ℝ, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu.1, hu.2⟩
    calc ⟪-p, u⟫_ℝ
      _ = (-p) * u := Real.inner_apply _ _
      _ ≤ |(-p) * u| := le_abs_self _
      _ = |p| * |u| := by rw [abs_mul, abs_neg]
      _ ≤ |p| * 1 := mul_le_mul_of_nonneg_left hu_abs (abs_nonneg p)
      _ = |p| := mul_one _
  · have hbdd := bddAbove_image_inner_neg isControlFlowFieldOn_scalarIntegrator_cmc
      isCompact_Icc (left_mem_Icc.mpr zero_le_one) x p
    by_cases hp : 0 ≤ p
    · exact le_csSup hbdd ⟨-1, ⟨by norm_num, by norm_num⟩, by simp [abs_of_nonneg hp]⟩
    · push Not at hp
      exact le_csSup hbdd ⟨1, ⟨by norm_num, by norm_num⟩, by simp [abs_of_neg hp]⟩

/-- Concrete HJB uniqueness witness on the scalar integrator `ẋ = u`, `u ∈ [-1, 1]`, horizon
`T = 1`, and terminal cost `g x = x`: `v(t, x) = x + t - 1` is a backward HJB viscosity solution
with `v(1, x) = x`, hence uniquely equals `controlMayerValue`, and any other continuous backward
HJB viscosity solution with terminal cost `g` equals `x + t - 1` on `[0, 1] × ℝ`. -/
theorem eq_controlMayerValue_scalarIntegrator_witness :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ u
    let U : Set ℝ := Icc (-1 : ℝ) 1
    let v : ℝ → ℝ → ℝ := fun t x ↦ x + t - 1
    IsBackwardHJBViscositySolOn (mayerHamiltonian f U) (Ioo (0 : ℝ) 1 ×ˢ Set.univ) v ∧
      (∀ x : ℝ, v 1 x = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
        v t x = controlMayerValue f U 1 (fun y : ℝ ↦ y) t x) ∧
      (∀ w : ℝ → ℝ → ℝ,
        ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) 1 ×ˢ Set.univ) →
        IsBackwardHJBViscositySolOn (mayerHamiltonian f U) (Ioo (0 : ℝ) 1 ×ˢ Set.univ) w →
        (∀ x : ℝ, w 1 x = x) →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, w t x = x + t - 1) := by
  intro f U v
  let Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Set.univ
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  have hv_c1 : ContDiff ℝ 1 (Function.uncurry v) :=
    ((contDiff_snd.add contDiff_fst).sub contDiff_const)
  have hres : ∀ p ∈ Ω, hjbResidual (mayerHamiltonian f U) v p.1 p.2 = 0 := by
    rintro ⟨t, x⟩ _
    rw [hjbResidual_apply]
    have hdt : deriv (fun τ : ℝ ↦ x + τ - 1) t = 1 := by
      have hd : HasDerivAt (fun τ : ℝ ↦ x + τ - 1) 1 t := by
        simpa using ((hasDerivAt_id t).const_add x).sub_const 1
      exact hd.deriv
    have hgrad : gradient (fun y : ℝ ↦ y + t - 1) x = 1 := by
      have hg : HasGradientAt (fun y : ℝ ↦ y + t - 1) (1 : ℝ) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have heq : InnerProductSpace.toDual ℝ ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
          ext; simp [InnerProductSpace.toDual_apply_apply]
        rw [heq]
        exact ((hasFDerivAt_id x).add_const t).sub_const 1
      exact hg.gradient
    rw [hdt, hgrad, mayerHamiltonian_scalarIntegrator_cmc]
    norm_num
  have hv_sol : IsBackwardHJBViscositySolOn (mayerHamiltonian f U) Ω v :=
    (isBackwardHJBViscositySolOn_iff_hjbResidual_eq_zero hΩ hv_c1.contDiffOn).mpr hres
  have hv_term : ∀ x : ℝ, v 1 x = x := fun x ↦ by dsimp only [v]; ring
  have hU_ne : U.Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hv_eq := eq_controlMayerValue_of_isBackwardHJBViscositySolOn
    isControlFlowFieldOn_scalarIntegrator_cmc isCompact_Icc hU_ne continuous_id
    hv_c1.continuous.continuousOn hv_sol hv_term
  refine ⟨hv_sol, hv_term, hv_eq, fun w hw_cont hw_sol hw_term t ht x ↦ ?_⟩
  have hw_eq := eq_controlMayerValue_of_isBackwardHJBViscositySolOn
    isControlFlowFieldOn_scalarIntegrator_cmc isCompact_Icc hU_ne continuous_id
    hw_cont hw_sol hw_term t ht x
  exact hw_eq.trans (hv_eq t ht x).symm

/-- Sharpness witness for the terminal inequality hypothesis in `controlMayer_hjb_comparison`:
for the zero vector field `f ≡ 0` on `[0, 1] × ℝ` with `U = {0}`, both constant functions
`v₁(t, x) = 0` and `v₂(t, x) = 1` are continuous backward HJB viscosity solutions on `(0, 1) × ℝ`,
yet the terminal inequality `v₂ 1 x ≤ v₁ 1 x` fails and interior comparison fails. -/
theorem not_le_of_terminal_violated_witness :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let U : Set ℝ := {(0 : ℝ)}
    let v₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let v₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    IsControlFlowFieldOn f U 0 1 0 ∧ IsCompact U ∧ U.Nonempty ∧
      ContinuousOn (Function.uncurry v₁) (Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
      ContinuousOn (Function.uncurry v₂) (Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
      IsBackwardHJBViscositySolOn (mayerHamiltonian f U) (Ioo (0 : ℝ) 1 ×ˢ Set.univ) v₁ ∧
      IsBackwardHJBViscositySolOn (mayerHamiltonian f U) (Ioo (0 : ℝ) 1 ×ˢ Set.univ) v₂ ∧
      ¬ (∀ x : ℝ, v₂ 1 x ≤ v₁ 1 x) ∧
      ¬ (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ, v₂ t x ≤ v₁ t x) := by
  intro f U v₁ v₂
  let Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Set.univ
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  have hf : IsControlFlowFieldOn f U 0 1 0 := by
    rw [isControlFlowFieldOn_iff]
    refine ⟨zero_le_one, le_rfl, continuousOn_const, fun _ _ _ _ _ _ ↦ by simp [f]⟩
  have hU_comp : IsCompact U := isCompact_singleton
  have hU_ne : U.Nonempty := singleton_nonempty 0
  have hH0 : ∀ t x p : ℝ, mayerHamiltonian f U t x p = 0 := fun t x p ↦ by
    rw [mayerHamiltonian_apply]
    have himg : ((fun u ↦ ⟪-p, f t x u⟫_ℝ) '' U) = {0} := by
      ext y; simp [U, f]
    rw [himg, csSup_singleton]
  have hgrad0 : ∀ c x : ℝ, gradient (fun _ : ℝ ↦ c) x = 0 := fun c x ↦
    (hasGradientAt_const x c).gradient
  have hv₁_sol : IsBackwardHJBViscositySolOn (mayerHamiltonian f U) Ω v₁ := by
    refine (isBackwardHJBViscositySolOn_iff_hjbResidual_eq_zero hΩ contDiffOn_const).mpr ?_
    rintro ⟨t, x⟩ _
    rw [hjbResidual_apply, deriv_const']
    dsimp only [v₁]
    rw [hgrad0, hH0]
    norm_num
  have hv₂_sol : IsBackwardHJBViscositySolOn (mayerHamiltonian f U) Ω v₂ := by
    refine (isBackwardHJBViscositySolOn_iff_hjbResidual_eq_zero hΩ contDiffOn_const).mpr ?_
    rintro ⟨t, x⟩ _
    rw [hjbResidual_apply, deriv_const']
    dsimp only [v₂]
    rw [hgrad0, hH0]
    norm_num
  refine ⟨hf, hU_comp, hU_ne, continuousOn_const, continuousOn_const, hv₁_sol, hv₂_sol, ?_, ?_⟩
  · intro h
    have h0 := h 0
    dsimp only [v₁, v₂] at h0
    norm_num at h0
  · intro h
    have h0 := h (1 / 2) ⟨by norm_num, by norm_num⟩ 0
    dsimp only [v₁, v₂] at h0
    norm_num at h0

end Witnesses

end Dynamics
