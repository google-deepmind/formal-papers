/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TangentialMultiplier
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# 2D Poisson Kernel, Heat Subordination, and Derivative Kernels

This module develops the 2D Poisson kernel $P_t(y') = (2\pi)^{-1} t (t^2 + \|y'\|^2)^{-3/2}$
and its three first-order spatial derivatives (`poissonDerivKernel`) on `Euclid2`:

1. **Heat-kernel subordination and Fourier transform**:
   $P_t(y') = \int_0^\infty w(t, s) K_s(y')\,ds$ and
   $\mathcal{F}_2(P_t)(\xi') = e^{-2\pi t \|\xi'\|}$ via an elementary Gamma-free
   Cauchy–Schlömilch change of variables.
2. **Poisson derivative kernels**: `poissonDerivKernel a t y'` ($a \in \mathrm{Fin}\,3$),
   the scale-invariant kernel `poissonDerivScaled a t y' = t * poissonDerivKernel a t y'`,
   exact $L^1$-norm invariance, and exact Fourier transforms via differentiation under the
   integral sign.
-/

public section

noncomputable section

open ContinuousLinearMap Filter _root_.MeasureTheory Metric Module Real Set TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

namespace TauCeti.PDE

/-! ### Section 1: 2D Poisson Kernel, Heat Subordination, and Fourier Transform -/

section Poisson2D

/-- The 2D Poisson kernel on `Euclid2`:
$P_t(y') = (2\pi)^{-1} t (t^2 + \|y'\|^2)^{-3/2}$ for $t > 0$. -/
def poisson2D (t : ℝ) (y' : Euclid2) : ℝ :=
  (2 * π)⁻¹ * t * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2)

@[simp]
theorem poisson2D_apply (t : ℝ) (y' : Euclid2) :
    poisson2D t y' = (2 * π)⁻¹ * t * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2) := by rfl

/-- Subordination weight $w(t, s) = \frac{t}{2\sqrt{\pi} s^{3/2}} e^{-t^2 / (4s)}$ for $s > 0$. -/
private def subWeight (t s : ℝ) : ℝ :=
  t / (2 * √π) * s ^ (-(3 : ℝ) / 2) * Real.exp (-(t ^ 2) / (4 * s))

private lemma integral_Ioi_sq_mul_exp_neg_sq :
    ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-u ^ 2) = √π / 4 := by
  have hint_g : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Ioi 0) volume := by
    have h := integrableOn_Ioi_exp_neg_mul_sq_iff (b := (1 : ℝ)) |>.2 zero_lt_one
    simpa only [neg_one_mul] using h
  have hint_u2 : IntegrableOn (fun u : ℝ ↦ u ^ 2 * Real.exp (-u ^ 2)) (Ioi 0) volume := by
    have h := integrableOn_Ioi_exp_neg_mul_sq_iff (b := (1 / 2 : ℝ)) |>.2 (by norm_num)
    refine (h.const_mul (4 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    rw [Real.norm_of_nonneg (by positivity)]
    have hstep : u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (u ^ 2 / 2)]
    have hmul : u ^ 2 * Real.exp (-u ^ 2) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
      have hexp : Real.exp (u ^ 2 / 2) * Real.exp (-u ^ 2) =
          Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (-u ^ 2),
        mul_le_mul_of_nonneg_right hstep (Real.exp_pos (-u ^ 2)).le]
    linarith [Real.exp_pos (-(1 / 2 : ℝ) * u ^ 2)]
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x * Real.exp (-x ^ 2))
        ((u ^ 2 - 1 / 2) * Real.exp (-u ^ 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x) (-(1 / 2 : ℝ)) u := by
      simpa using (hasDerivAt_id u).const_mul (-(1 / 2 : ℝ))
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2))
        (Real.exp (-u ^ 2) * (-(2 * u))) u := by
      simpa [mul_comm] using (((hasDerivAt_pow 2 u).neg).exp)
    refine (h1.mul h2).congr_deriv ?_
    ring
  have htend : Tendsto (fun x : ℝ ↦ -(1 / 2 : ℝ) * x * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ ↦ x * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : x ^ 2 ≤ Real.exp (x ^ 2) := by linarith [Real.add_one_le_exp (x ^ 2)]
      have h2 : Real.exp (-x ^ 2) = (Real.exp (x ^ 2))⁻¹ := Real.exp_neg (x ^ 2)
      rw [h2]
      calc x * (Real.exp (x ^ 2))⁻¹ ≤ x * (x ^ 2)⁻¹ := by gcongr
        _ = x⁻¹ := by field_simp
    simpa [mul_assoc] using hsq.const_mul (-(1 / 2 : ℝ))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (by
      have heq : (fun u : ℝ ↦ (u ^ 2 - 1 / 2) * Real.exp (-u ^ 2)) =
          fun u ↦ u ^ 2 * Real.exp (-u ^ 2) - (1 / 2 : ℝ) * Real.exp (-u ^ 2) := by
        ext u; ring
      rw [heq]; exact hint_u2.sub (hint_g.const_mul (1 / 2)))
    htend
  have hzero : ∫ u in Ioi (0 : ℝ), (u ^ 2 - 1 / 2) * Real.exp (-u ^ 2) = 0 := by
    simpa using hftc
  have hsplit : ∫ u in Ioi (0 : ℝ), (u ^ 2 - 1 / 2) * Real.exp (-u ^ 2) =
      (∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-u ^ 2)) -
        (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) := by
    have heq : (fun u : ℝ ↦ (u ^ 2 - 1 / 2) * Real.exp (-u ^ 2)) =
        fun u ↦ u ^ 2 * Real.exp (-u ^ 2) - (1 / 2 : ℝ) * Real.exp (-u ^ 2) := by
      ext u; ring
    rw [heq, integral_sub hint_u2 (hint_g.const_mul _), integral_const_mul]
  have hg_val : ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  linarith

private lemma integral_Ioi_rpow_neg_five_halves_exp {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), s ^ (-(5 : ℝ) / 2) * Real.exp (-a / s) =
      √π / 2 * a ^ (-(3 : ℝ) / 2) := by
  let f : ℝ → ℝ := fun u ↦ a / u ^ 2
  have himg : f '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s; simp only [mem_image, mem_Ioi, f]
    constructor
    · rintro ⟨u, hu, rfl⟩; positivity
    · intro hs
      refine ⟨√(a / s), by positivity, ?_⟩
      rw [Real.sq_sqrt (by positivity)]
      field_simp
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f (-(2 * a) / u ^ 3) (Ioi 0) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hf_eq : f = fun x : ℝ ↦ a * (x ^ 2)⁻¹ := by
      ext x; simp [f, div_eq_mul_inv]
    rw [hf_eq]
    have hd := ((hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu0)).const_mul a
    exact (hd.congr_deriv (by field_simp; ring)).hasDerivWithinAt
  have hinj : InjOn f (Ioi 0) := by
    intro u hu v hv huv
    simp only [mem_Ioi, f] at hu hv huv
    have hsq : u ^ 2 = v ^ 2 := by
      field_simp at huv
      exact huv.symm
    nlinarith
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hcongr : EqOn
      (fun u : ℝ ↦ |-(2 * a) / u ^ 3| • ((f u) ^ (-(5 : ℝ) / 2) * Real.exp (-a / f u)))
      (fun u : ℝ ↦ (2 * a ^ (-(3 : ℝ) / 2)) * (u ^ 2 * Real.exp (-u ^ 2)))
      (Ioi 0) := by
    intro u hu
    have hu0 : 0 < u := hu
    simp only [smul_eq_mul, f]
    rw [abs_of_neg (by
      have : 0 < 2 * a / u ^ 3 := by positivity
      linarith [show -(2 * a) / u ^ 3 = -(2 * a / u ^ 3) by ring]),
      show -(-(2 * a) / u ^ 3) = 2 * a / u ^ 3 by ring,
      Real.div_rpow ha.le (by positivity),
      show -a / (a / u ^ 2) = -u ^ 2 by field_simp,
      show (u ^ 2) ^ (-(5 : ℝ) / 2) = u ^ (-(5 : ℝ)) by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le]; norm_num,
      Real.rpow_neg hu0.le, div_inv_eq_mul]
    have ha_pow : a * a ^ (-(5 : ℝ) / 2) = a ^ (-(3 : ℝ) / 2) := by
      conv_lhs => lhs; rw [← Real.rpow_one a]
      rw [← Real.rpow_add ha]; norm_num
    have hu_pow : (u ^ 3)⁻¹ * u ^ (5 : ℝ) = u ^ 2 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    calc (2 * a / u ^ 3) * (a ^ (-(5 : ℝ) / 2) * u ^ (5 : ℝ) * Real.exp (-u ^ 2))
        = 2 * (a * a ^ (-(5 : ℝ) / 2)) *
            (((u ^ 3)⁻¹ * u ^ (5 : ℝ)) * Real.exp (-u ^ 2)) := by ring
      _ = 2 * a ^ (-(3 : ℝ) / 2) * (u ^ 2 * Real.exp (-u ^ 2)) := by rw [ha_pow, hu_pow]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_sq_mul_exp_neg_sq]
  ring

/-- **Heat-kernel subordination for the 2D Poisson kernel**:
$P_t(y') = \int_0^\infty w(t, s) K_s(y')\,ds$. -/
theorem poisson2D_eq_integral_heatKernel {t : ℝ} (ht : 0 < t) (y' : Euclid2) :
    poisson2D t y' =
      ∫ s in Ioi (0 : ℝ),
        t / (2 * √π) * s ^ (-(3 : ℝ) / 2) * Real.exp (-(t ^ 2) / (4 * s)) *
          TauCeti.heatKernel s y' := by
  have hfin : (Module.finrank ℝ Euclid2 : ℝ) = 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hcongr : EqOn
      (fun s : ℝ ↦
        t / (2 * √π) * s ^ (-(3 : ℝ) / 2) * Real.exp (-(t ^ 2) / (4 * s)) *
          TauCeti.heatKernel s y')
      (fun s : ℝ ↦
        (t / (8 * π * √π)) * (s ^ (-(5 : ℝ) / 2) *
          Real.exp (-((t ^ 2 + ‖y'‖ ^ 2) / 4) / s)))
      (Ioi 0) := by
    intro s hs
    have hs0 : 0 < s := hs
    dsimp only
    rw [TauCeti.heatKernel_apply, hfin, show -(2 : ℝ) / 2 = (-1 : ℝ) by norm_num,
      Real.rpow_neg_one, mul_inv, mul_inv]
    have hs_pow : s ^ (-(3 : ℝ) / 2) * s⁻¹ = s ^ (-(5 : ℝ) / 2) := by
      rw [← Real.rpow_neg_one s, ← Real.rpow_add hs0]; norm_num
    have hexp : Real.exp (-(t ^ 2) / (4 * s)) * Real.exp (-‖y'‖ ^ 2 / (4 * s)) =
        Real.exp (-((t ^ 2 + ‖y'‖ ^ 2) / 4) / s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc t / (2 * √π) * s ^ (-(3 : ℝ) / 2) * Real.exp (-(t ^ 2) / (4 * s)) *
          ((4⁻¹ * π⁻¹ * s⁻¹) * Real.exp (-‖y'‖ ^ 2 / (4 * s)))
        = (t / (8 * π * √π)) * ((s ^ (-(3 : ℝ) / 2) * s⁻¹) *
            (Real.exp (-(t ^ 2) / (4 * s)) * Real.exp (-‖y'‖ ^ 2 / (4 * s)))) := by
          field_simp; ring
      _ = (t / (8 * π * √π)) * (s ^ (-(5 : ℝ) / 2) *
            Real.exp (-((t ^ 2 + ‖y'‖ ^ 2) / 4) / s)) := by
          rw [hs_pow, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have ha : 0 < (t ^ 2 + ‖y'‖ ^ 2) / 4 := by positivity
  rw [integral_Ioi_rpow_neg_five_halves_exp ha, poisson2D_apply]
  rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) ^ (-(3 : ℝ) / 2) = (8 : ℝ)⁻¹ by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num]
  have hsqrtπ : √π ≠ 0 := ne_of_gt (Real.sqrt_pos.2 pi_pos)
  field_simp

/-- Elementary Cauchy–Schlömilch integral:
$\int_0^\infty e^{-(v - c/v)^2}\,dv = \frac{\sqrt{\pi}}{2}$ for $c > 0$. -/
private lemma integral_Ioi_exp_neg_sub_div_sq {c : ℝ} (hc : 0 < c) :
    ∫ v in Ioi (0 : ℝ), Real.exp (-(v - c / v) ^ 2) = √π / 2 := by
  let g : ℝ → ℝ := fun v ↦ v - c / v
  let g' : ℝ → ℝ := fun v ↦ 1 + c / v ^ 2
  have hg_img : g '' Ioi (0 : ℝ) = Set.univ := by
    ext u; simp only [mem_image, mem_Ioi, mem_univ, iff_true, g]
    let v : ℝ := (u + √(u ^ 2 + 4 * c)) / 2
    have hdisc : 0 < u ^ 2 + 4 * c := by positivity
    have hlt : |u| < √(u ^ 2 + 4 * c) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
    have hv : 0 < v := by
      have : -u < √(u ^ 2 + 4 * c) := (neg_le_abs u).trans_lt hlt
      dsimp only [v]; linarith
    refine ⟨v, hv, ?_⟩
    have hv_ne : v ≠ 0 := ne_of_gt hv
    have hsq : (√(u ^ 2 + 4 * c)) ^ 2 = u ^ 2 + 4 * c := Real.sq_sqrt hdisc.le
    have hprod : v * (v - u) = c := by dsimp only [v]; nlinarith
    field_simp; linarith
  have hg_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt g (g' v) (Ioi 0) v := by
    intro v hv
    have hv0 : v ≠ 0 := ne_of_gt hv
    have hg_eq : g = fun x : ℝ ↦ x - c * x⁻¹ := by
      ext x; simp [g, div_eq_mul_inv]
    rw [hg_eq]
    have hd := (hasDerivAt_id v).sub ((hasDerivAt_inv hv0).const_mul c)
    exact (hd.congr_deriv (by dsimp [g']; ring)).hasDerivWithinAt
  have hg_inj : InjOn g (Ioi 0) := by
    intro u hu v hv huv
    simp only [mem_Ioi, g] at hu hv huv
    field_simp at huv
    have hdiff : (u - v) * (u * v + c) = 0 := by linarith
    have hpos : 0 < u * v + c := by positivity
    rcases mul_eq_zero.1 hdiff with h1 | h2 <;> linarith
  have hsum_int : ∫ v in Ioi (0 : ℝ), g' v * Real.exp (-(v - c / v) ^ 2) = √π := by
    have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj
      (fun u : ℝ ↦ Real.exp (-u ^ 2))
    rw [hg_img, Measure.restrict_univ] at hchg
    have hgauss : ∫ u : ℝ, Real.exp (-u ^ 2) = √π := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hgauss] at hchg
    symm
    rw [hchg]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := hv
    have hgp : 0 < g' v := by dsimp [g']; positivity
    simp only [smul_eq_mul, abs_of_pos hgp, g]
  let invC : ℝ → ℝ := fun v ↦ c / v
  have hinv_img : invC '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext w; simp only [mem_image, mem_Ioi, invC]
    constructor
    · rintro ⟨v, hv, rfl⟩; positivity
    · intro hw; exact ⟨c / w, by positivity, by field_simp⟩
  have hinv_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt invC (-c / v ^ 2) (Ioi 0) v := by
    intro v hv
    have hv0 : v ≠ 0 := ne_of_gt hv
    have hinv_eq : invC = fun x : ℝ ↦ c * x⁻¹ := by
      ext x; simp [invC, div_eq_mul_inv]
    rw [hinv_eq]
    have hd := (hasDerivAt_inv hv0).const_mul c
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt
  have hinv_inj : InjOn invC (Ioi 0) := by
    intro u hu v hv huv
    simp only [mem_Ioi, invC] at hu hv huv
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hv0 : v ≠ 0 := ne_of_gt hv
    field_simp at huv; nlinarith
  have heq_pieces : ∫ v in Ioi (0 : ℝ), (c / v ^ 2) * Real.exp (-(v - c / v) ^ 2) =
      ∫ v in Ioi (0 : ℝ), Real.exp (-(v - c / v) ^ 2) := by
    have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hinv_deriv hinv_inj
      (fun w : ℝ ↦ Real.exp (-(w - c / w) ^ 2))
    rw [hinv_img] at hchg
    rw [hchg]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := hv
    have hneg : -c / v ^ 2 < 0 := by
      have : 0 < c / v ^ 2 := by positivity
      linarith [show -c / v ^ 2 = -(c / v ^ 2) by ring]
    simp only [smul_eq_mul, abs_of_neg hneg, show -(-c / v ^ 2) = c / v ^ 2 by ring, invC]
    congr 2
    have : c / (c / v) = v := by field_simp
    rw [this]; ring
  have hint_sum : IntegrableOn
      (fun v : ℝ ↦ g' v * Real.exp (-(v - c / v) ^ 2)) (Ioi 0) volume := by
    have hgauss_int : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hg_deriv hg_inj (fun u : ℝ ↦ Real.exp (-u ^ 2))
    rw [hg_img, integrableOn_univ] at hiff
    refine (hiff.1 hgauss_int).congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
    have hv0 : 0 < v := hv
    have hgp : 0 < g' v := by dsimp [g']; positivity
    simp only [smul_eq_mul, abs_of_pos hgp, g]
  have hint1 : IntegrableOn (fun v : ℝ ↦ Real.exp (-(v - c / v) ^ 2)) (Ioi 0) volume := by
    refine hint_sum.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hge : 1 ≤ g' v := by dsimp [g']; linarith [show 0 ≤ c / v ^ 2 by positivity]
    nlinarith [Real.exp_pos (-(v - c / v) ^ 2)]
  have hint2 : IntegrableOn
      (fun v : ℝ ↦ (c / v ^ 2) * Real.exp (-(v - c / v) ^ 2)) (Ioi 0) volume := by
    refine hint_sum.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : c / v ^ 2 ≤ g' v := by dsimp [g']; linarith
    nlinarith [Real.exp_pos (-(v - c / v) ^ 2)]
  have hadd : ∫ v in Ioi (0 : ℝ), g' v * Real.exp (-(v - c / v) ^ 2) =
      (∫ v in Ioi (0 : ℝ), Real.exp (-(v - c / v) ^ 2)) +
        ∫ v in Ioi (0 : ℝ), (c / v ^ 2) * Real.exp (-(v - c / v) ^ 2) := by
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    dsimp [g']; ring
  linarith

/-- Laplace transform of the heat-subordination weight:
$\int_0^\infty w(t, s) e^{-b s}\,ds = e^{-t\sqrt{b}}$ for $t > 0$ and $b \ge 0$. -/
private lemma integral_subWeight_mul_exp {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) :
    ∫ s in Ioi (0 : ℝ), subWeight t s * Real.exp (-(b * s)) = Real.exp (-t * √b) := by
  let f : ℝ → ℝ := fun v ↦ t ^ 2 / (4 * v ^ 2)
  have himg : f '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s; simp only [mem_image, mem_Ioi, f]
    constructor
    · rintro ⟨v, hv, rfl⟩; positivity
    · intro hs
      refine ⟨t / (2 * √s), by positivity, ?_⟩
      rw [div_pow, mul_pow, Real.sq_sqrt hs.le]
      field_simp; norm_num
  have hderiv : ∀ v ∈ Ioi (0 : ℝ),
      HasDerivWithinAt f (-(t ^ 2) / (2 * v ^ 3)) (Ioi 0) v := by
    intro v hv
    have hv0 : v ≠ 0 := ne_of_gt hv
    have hf_eq : f = fun x : ℝ ↦ (t ^ 2 / 4) * (x ^ 2)⁻¹ := by
      ext x; simp [f]; ring
    rw [hf_eq]
    have hd := ((hasDerivAt_pow 2 v).inv (pow_ne_zero 2 hv0)).const_mul (t ^ 2 / 4)
    exact (hd.congr_deriv (by field_simp; ring)).hasDerivWithinAt
  have hinj : InjOn f (Ioi 0) := by
    intro u hu v hv huv
    simp only [mem_Ioi, f] at hu hv huv
    have hsq : u ^ 2 = v ^ 2 := by
      field_simp at huv
      exact huv.symm
    nlinarith
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hsimpl : EqOn
      (fun v : ℝ ↦ |-(t ^ 2) / (2 * v ^ 3)| • (subWeight t (f v) * Real.exp (-(b * f v))))
      (fun v : ℝ ↦ (2 / √π) * Real.exp (-v ^ 2 - b * t ^ 2 / (4 * v ^ 2)))
      (Ioi 0) := by
    intro v hv
    have hv0 : 0 < v := hv
    simp only [smul_eq_mul, subWeight, f]
    rw [abs_of_neg (by
      have : 0 < t ^ 2 / (2 * v ^ 3) := by positivity
      linarith [show -(t ^ 2) / (2 * v ^ 3) = -(t ^ 2 / (2 * v ^ 3)) by ring]),
      show -(-(t ^ 2) / (2 * v ^ 3)) = t ^ 2 / (2 * v ^ 3) by ring,
      Real.div_rpow (by positivity) (by positivity),
      show (t ^ 2) ^ (-(3 : ℝ) / 2) = t ^ (-(3 : ℝ)) by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; norm_num,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity),
      show (4 : ℝ) ^ (-(3 : ℝ) / 2) = (8 : ℝ)⁻¹ by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num,
      show (v ^ 2) ^ (-(3 : ℝ) / 2) = v ^ (-(3 : ℝ)) by
        rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv0.le]; norm_num,
      Real.rpow_neg ht.le, Real.rpow_neg hv0.le,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    have hexp : Real.exp (-(t ^ 2) / (4 * (t ^ 2 / (4 * v ^ 2)))) *
        Real.exp (-(b * (t ^ 2 / (4 * v ^ 2)))) =
        Real.exp (-v ^ 2 - b * t ^ 2 / (4 * v ^ 2)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have hcoeff :
        t ^ 2 / (2 * v ^ 3) * (t / (2 * √π) * ((t ^ 3)⁻¹ / (8⁻¹ * (v ^ 3)⁻¹))) =
          2 / √π := by
      have hsqrtπ : √π ≠ 0 := ne_of_gt (Real.sqrt_pos.2 pi_pos)
      field_simp; ring
    calc t ^ 2 / (2 * v ^ 3) *
          (t / (2 * √π) * ((t ^ 3)⁻¹ / (8⁻¹ * (v ^ 3)⁻¹)) *
            Real.exp (-(t ^ 2) / (4 * (t ^ 2 / (4 * v ^ 2)))) *
            Real.exp (-(b * (t ^ 2 / (4 * v ^ 2)))))
        = (t ^ 2 / (2 * v ^ 3) * (t / (2 * √π) * ((t ^ 3)⁻¹ / (8⁻¹ * (v ^ 3)⁻¹)))) *
            (Real.exp (-(t ^ 2) / (4 * (t ^ 2 / (4 * v ^ 2)))) *
              Real.exp (-(b * (t ^ 2 / (4 * v ^ 2))))) := by ring
      _ = 2 / √π * Real.exp (-v ^ 2 - b * t ^ 2 / (4 * v ^ 2)) := by rw [hcoeff, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hsimpl, integral_const_mul]
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp only [zero_mul, zero_div, sub_zero, Real.sqrt_zero, mul_zero, Real.exp_zero]
    have hg : ∫ v in Ioi (0 : ℝ), Real.exp (-v ^ 2) = √π / 2 := by
      simpa using integral_gaussian_Ioi 1
    rw [hg]
    have hsqrtπ : √π ≠ 0 := ne_of_gt (Real.sqrt_pos.2 pi_pos)
    field_simp
  · let c : ℝ := t * √b / 2
    have hc : 0 < c := by positivity
    have hcomp : EqOn
        (fun v : ℝ ↦ Real.exp (-v ^ 2 - b * t ^ 2 / (4 * v ^ 2)))
        (fun v : ℝ ↦ Real.exp (-2 * c) * Real.exp (-(v - c / v) ^ 2))
        (Ioi 0) := by
      intro v hv
      have hv0 : v ≠ 0 := ne_of_gt hv
      dsimp only
      rw [← Real.exp_add]
      congr 1
      have hc2 : c ^ 2 = b * t ^ 2 / 4 := by
        dsimp [c]; rw [div_pow, mul_pow, Real.sq_sqrt hb_pos.le]; ring
      have : -2 * c + -(v - c / v) ^ 2 = -v ^ 2 - c ^ 2 / v ^ 2 := by field_simp; ring
      rw [this, hc2]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcomp, integral_const_mul,
      integral_Ioi_exp_neg_sub_div_sq hc]
    have hsqrtπ : √π ≠ 0 := ne_of_gt (Real.sqrt_pos.2 pi_pos)
    have h2c : -2 * c = -t * √b := by dsimp [c]; ring
    rw [h2c]; field_simp

private lemma integrableOn_subWeight {t : ℝ} (ht : 0 < t) :
    IntegrableOn (subWeight t) (Ioi 0) volume := by
  have h1 := integral_subWeight_mul_exp ht le_rfl
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at h1
  exact Integrable.of_integral_ne_zero (by rw [h1]; norm_num)

/-- The 2D Poisson kernel is integrable on `Euclid2` for every $t > 0$. -/
theorem integrable_poisson2D {t : ℝ} (ht : 0 < t) :
    Integrable (poisson2D t) (volume : Measure Euclid2) := by
  have hfin : (Module.finrank ℝ Euclid2 : ℝ) < (3 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hjb : Integrable (fun y' : Euclid2 ↦ (1 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq hfin
  have hsc : Integrable
      (fun y' : Euclid2 ↦ (1 + ‖t⁻¹ • y'‖ ^ 2) ^ (-(3 : ℝ) / 2)) volume :=
    hjb.comp_smul (inv_ne_zero ht.ne')
  have heq : poisson2D t =
      fun y' : Euclid2 ↦ ((2 * π)⁻¹ * t * t ^ (-(3 : ℝ))) *
        (1 + ‖t⁻¹ • y'‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
    ext y'
    rw [poisson2D_apply]
    have h1 : t ^ 2 + ‖y'‖ ^ 2 = t ^ 2 * (1 + ‖t⁻¹ • y'‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, mul_pow, inv_pow]
      field_simp
    rw [h1, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    norm_num; ring
  rw [heq]
  exact hsc.const_mul _

/-- **Fourier transform of the 2D Poisson kernel**:
$\mathcal{F}_2(P_t)(\xi') = e^{-2\pi t \|\xi'\|}$ for every $t > 0$ and $\xi' \in \mathbb{R}^2$. -/
theorem fourier_poisson2D {t : ℝ} (ht : 0 < t) (ξ' : Euclid2) :
    𝓕 (fun y' : Euclid2 ↦ (poisson2D t y' : ℂ)) ξ' =
      (Real.exp (-(2 * π * t * ‖ξ'‖)) : ℂ) := by
  let F : ℝ × Euclid2 → ℂ := fun p ↦
    (Real.fourierChar (-(⟪p.2, ξ'⟫_ℝ : ℝ)) : ℂ) *
      ((subWeight t p.1 * TauCeti.heatKernel p.1 p.2 : ℝ) : ℂ)
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hc1 : Continuous
        (fun p : ℝ × Euclid2 ↦ (Real.fourierChar (-(⟪p.2, ξ'⟫_ℝ : ℝ)) : ℂ)) :=
      (continuous_subtypeVal.comp Real.continuous_fourierChar).comp
        (continuous_inner.comp (continuous_snd.prodMk continuous_const)).neg
    have hm2 : Measurable (fun p : ℝ × Euclid2 ↦
        ((subWeight t p.1 * TauCeti.heatKernel p.1 p.2 : ℝ) : ℂ)) := by
      have heq : (fun p : ℝ × Euclid2 ↦
          ((subWeight t p.1 * TauCeti.heatKernel p.1 p.2 : ℝ) : ℂ)) =
          fun p ↦ ((t / (2 * √π) * p.1 ^ (-(3 : ℝ) / 2) * Real.exp (-(t ^ 2) / (4 * p.1)) *
            ((4 * π * p.1) ^ (-(Module.finrank ℝ Euclid2 : ℝ) / 2) *
              Real.exp (-‖p.2‖ ^ 2 / (4 * p.1))) : ℝ) : ℂ) := by
        ext p; simp only [subWeight, TauCeti.heatKernel_apply]
      rw [heq]
      fun_prop
    exact hc1.aestronglyMeasurable.mul hm2.aestronglyMeasurable
  have hF_norm : ∀ s : ℝ, 0 < s → ∀ y' : Euclid2,
      ‖F (s, y')‖ = subWeight t s * TauCeti.heatKernel s y' := by
    intro s hs y'
    have hsub : 0 ≤ subWeight t s := by dsimp [subWeight]; positivity
    have hk : 0 < TauCeti.heatKernel s y' := TauCeti.heatKernel_pos hs y'
    dsimp only [F]
    rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hsub hk.le)]
  have hF_int : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff hF_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hk := (TauCeti.integrable_heatKernel (E := Euclid2) hs).const_mul (subWeight t s)
      have hc_y : Continuous (fun y' : Euclid2 ↦ F (s, y')) := by
        have hc1 : Continuous
            (fun y' : Euclid2 ↦ (Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) : ℂ)) :=
          (continuous_subtypeVal.comp Real.continuous_fourierChar).comp
            (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg
        have hc2 : Continuous
            (fun y' : Euclid2 ↦ ((subWeight t s * TauCeti.heatKernel s y' : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (continuous_const.mul (TauCeti.contDiff_heatKernel (k := ⊤) s).continuous)
        exact hc1.mul hc2
      exact hk.mono' hc_y.aestronglyMeasurable (Filter.Eventually.of_forall fun y' ↦
        (hF_norm s hs y').le)
    · refine (integrableOn_subWeight ht).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      simp_rw [hF_norm s hs]
      rw [integral_const_mul, TauCeti.integral_heatKernel hs, mul_one]
  have h1 : ∫ p, F p ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) =
      𝓕 (fun y' : Euclid2 ↦ (poisson2D t y' : ℂ)) ξ' := by
    rw [integral_prod_symm F hF_int, Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y' ↦ ?_)
    dsimp only [F]
    rw [integral_const_mul, integral_complex_ofReal, Circle.smul_def, smul_eq_mul,
      poisson2D_eq_integral_heatKernel ht y']
    rfl
  have h2 : ∫ p, F p ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) =
      (Real.exp (-(2 * π * t * ‖ξ'‖)) : ℂ) := by
    rw [integral_prod F hF_int]
    have hslice : EqOn (fun s : ℝ ↦ ∫ y' : Euclid2, F (s, y'))
        (fun s : ℝ ↦ ((subWeight t s *
          Real.exp (-((4 * π ^ 2 * ‖ξ'‖ ^ 2) * s)) : ℝ) : ℂ)) (Ioi 0) := by
      intro s hs
      dsimp only
      have hre : (fun y' : Euclid2 ↦ F (s, y')) = fun y' ↦
          (subWeight t s : ℂ) *
            (Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) •
              (TauCeti.heatKernel s y' : ℂ)) := by
        ext y'
        simp only [F, Complex.ofReal_mul, Circle.smul_def, smul_eq_mul]
        ring
      rw [hre, integral_const_mul, ← Real.fourier_eq, TauCeti.fourier_heatKernel hs ξ',
        ← Complex.ofReal_mul]
      congr 2; congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hslice, integral_complex_ofReal,
      integral_subWeight_mul_exp ht (by positivity)]
    congr 1
    have hsq : √(4 * π ^ 2 * ‖ξ'‖ ^ 2) = 2 * π * ‖ξ'‖ := by
      rw [show 4 * π ^ 2 * ‖ξ'‖ ^ 2 = (2 * π * ‖ξ'‖) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hsq]; congr 1; ring
  exact h1.symm.trans h2

end Poisson2D

/-! ### Section 2: Poisson Derivative Kernels, Scaling, and Fourier Transforms -/

section PoissonDerivKernel

/-- First-order derivatives of the 2D Poisson kernel $P_t(y')$:
- $a = 0$: $\partial_t P_t(y') = (2\pi)^{-1} (\|y'\|^2 - 2 t^2) (t^2 + \|y'\|^2)^{-5/2}$;
- $a = 1$: $\partial_{y'_0} P_t(y') = (2\pi)^{-1} (-3 t y'_0) (t^2 + \|y'\|^2)^{-5/2}$;
- $a = 2$: $\partial_{y'_1} P_t(y') = (2\pi)^{-1} (-3 t y'_1) (t^2 + \|y'\|^2)^{-5/2}$. -/
def poissonDerivKernel (a : Fin 3) (t : ℝ) (y' : Euclid2) : ℝ :=
  match a with
  | 0 => (2 * π)⁻¹ * (‖y'‖ ^ 2 - 2 * t ^ 2) * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2)
  | 1 => (2 * π)⁻¹ * (-3 * t * y' 0) * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2)
  | 2 => (2 * π)⁻¹ * (-3 * t * y' 1) * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2)

@[simp]
theorem poissonDerivKernel_zero (t : ℝ) (y' : Euclid2) :
    poissonDerivKernel 0 t y' =
      (2 * π)⁻¹ * (‖y'‖ ^ 2 - 2 * t ^ 2) * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2) := by
  rfl

@[simp]
theorem poissonDerivKernel_one (t : ℝ) (y' : Euclid2) :
    poissonDerivKernel 1 t y' =
      (2 * π)⁻¹ * (-3 * t * y' 0) * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2) := by rfl

@[simp]
theorem poissonDerivKernel_two (t : ℝ) (y' : Euclid2) :
    poissonDerivKernel 2 t y' =
      (2 * π)⁻¹ * (-3 * t * y' 1) * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2) := by rfl

/-- Scale-invariant $L^1$-normalized kernel
$k_a(t, y') = t \cdot \mathrm{poissonDerivKernel}(a, t, y')$. -/
def poissonDerivScaled (a : Fin 3) (t : ℝ) (y' : Euclid2) : ℝ :=
  t * poissonDerivKernel a t y'

@[simp]
theorem poissonDerivScaled_apply (a : Fin 3) (t : ℝ) (y' : Euclid2) :
    poissonDerivScaled a t y' = t * poissonDerivKernel a t y' := by rfl

/-- Uniform pointwise decay bound for all three Poisson derivative kernels. -/
theorem abs_poissonDerivKernel_le (a : Fin 3) {t : ℝ} (ht : 0 < t) (y' : Euclid2) :
    |poissonDerivKernel a t y'| ≤
      (2 * π)⁻¹ * 2 * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
  have hden : 0 < t ^ 2 + ‖y'‖ ^ 2 := by positivity
  have hpow : (t ^ 2 + ‖y'‖ ^ 2) * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2) =
      (t ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
    conv_lhs => lhs; rw [← Real.rpow_one (t ^ 2 + ‖y'‖ ^ 2)]
    rw [← Real.rpow_add hden]; norm_num
  have hcoord : ∀ j : Fin 2, |y' j| ≤ ‖y'‖ := fun j ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y' j
  match a with
  | 0 =>
    rw [poissonDerivKernel_zero, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
      abs_of_pos (Real.rpow_pos_of_pos hden _)]
    have hnum : |‖y'‖ ^ 2 - 2 * t ^ 2| ≤ 2 * (t ^ 2 + ‖y'‖ ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg t, sq_nonneg ‖y'‖]
    calc (2 * π)⁻¹ * |‖y'‖ ^ 2 - 2 * t ^ 2| * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2)
        ≤ (2 * π)⁻¹ * (2 * (t ^ 2 + ‖y'‖ ^ 2)) *
            (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2) := by gcongr
      _ = (2 * π)⁻¹ * 2 *
            ((t ^ 2 + ‖y'‖ ^ 2) * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2)) := by ring
      _ = (2 * π)⁻¹ * 2 * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2) := by rw [hpow]
  | 1 =>
    rw [poissonDerivKernel_one, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
      abs_of_pos (Real.rpow_pos_of_pos hden _)]
    have hnum : |-3 * t * y' 0| ≤ 2 * (t ^ 2 + ‖y'‖ ^ 2) := by
      rw [show -3 * t * y' 0 = -(3 * t * y' 0) by ring, abs_neg, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos ht]
      nlinarith [hcoord 0, sq_nonneg (t - ‖y'‖), norm_nonneg y']
    calc (2 * π)⁻¹ * |-3 * t * y' 0| * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2)
        ≤ (2 * π)⁻¹ * (2 * (t ^ 2 + ‖y'‖ ^ 2)) *
            (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2) := by gcongr
      _ = (2 * π)⁻¹ * 2 *
            ((t ^ 2 + ‖y'‖ ^ 2) * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2)) := by ring
      _ = (2 * π)⁻¹ * 2 * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2) := by rw [hpow]
  | 2 =>
    rw [poissonDerivKernel_two, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
      abs_of_pos (Real.rpow_pos_of_pos hden _)]
    have hnum : |-3 * t * y' 1| ≤ 2 * (t ^ 2 + ‖y'‖ ^ 2) := by
      rw [show -3 * t * y' 1 = -(3 * t * y' 1) by ring, abs_neg, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos ht]
      nlinarith [hcoord 1, sq_nonneg (t - ‖y'‖), norm_nonneg y']
    calc (2 * π)⁻¹ * |-3 * t * y' 1| * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2)
        ≤ (2 * π)⁻¹ * (2 * (t ^ 2 + ‖y'‖ ^ 2)) *
            (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2) := by gcongr
      _ = (2 * π)⁻¹ * 2 *
            ((t ^ 2 + ‖y'‖ ^ 2) * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2)) := by ring
      _ = (2 * π)⁻¹ * 2 * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2) := by rw [hpow]

theorem continuous_poissonDerivKernel (a : Fin 3) {t : ℝ} (ht : 0 < t) :
    Continuous (poissonDerivKernel a t) := by
  have hden : ∀ y' : Euclid2, t ^ 2 + ‖y'‖ ^ 2 ≠ 0 := fun y' ↦ by positivity
  have hpow : Continuous (fun y' : Euclid2 ↦ (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2)) :=
    Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
      (fun y' ↦ Or.inl (hden y'))
  match a with
  | 0 => exact (continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)).mul hpow
  | 1 => exact (continuous_const.mul (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).mul hpow
  | 2 => exact (continuous_const.mul (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).mul hpow

theorem integrable_poissonDerivKernel (a : Fin 3) {t : ℝ} (ht : 0 < t) :
    Integrable (poissonDerivKernel a t) (volume : Measure Euclid2) := by
  have hdom : Integrable (fun y' : Euclid2 ↦ (2 * t⁻¹) * poisson2D t y') volume :=
    (integrable_poisson2D ht).const_mul (2 * t⁻¹)
  refine hdom.mono' (continuous_poissonDerivKernel a ht).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y' ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |poissonDerivKernel a t y'|
      ≤ (2 * π)⁻¹ * 2 * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2) :=
        abs_poissonDerivKernel_le a ht y'
    _ = (2 * t⁻¹) * poisson2D t y' := by
        rw [poisson2D_apply]; field_simp

/-- Dilational scaling of `poissonDerivScaled`:
$k_a(t, y') = t^{-2} \mathrm{poissonDerivKernel}(a, 1, t^{-1} y')$ for $t > 0$. -/
theorem poissonDerivScaled_eq_scale (a : Fin 3) {t : ℝ} (ht : 0 < t) (y' : Euclid2) :
    poissonDerivScaled a t y' = t⁻¹ ^ 2 * poissonDerivKernel a 1 (t⁻¹ • y') := by
  have hnorm : ‖t⁻¹ • y'‖ ^ 2 = t⁻¹ ^ 2 * ‖y'‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, mul_pow]
  have hden : t ^ 2 + ‖y'‖ ^ 2 = t ^ 2 * (1 + ‖t⁻¹ • y'‖ ^ 2) := by
    rw [hnorm]; field_simp
  have hpow : (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2) =
      t ^ (-(5 : ℝ)) * (1 + ‖t⁻¹ • y'‖ ^ 2) ^ (-(5 : ℝ) / 2) := by
    rw [hden, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast t 2,
      ← Real.rpow_mul ht.le]
    norm_num
  have ht5 : t * t ^ 2 * t ^ (-(5 : ℝ)) = t⁻¹ ^ 2 := by
    rw [Real.rpow_neg ht.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  match a with
  | 0 =>
    simp only [poissonDerivScaled_apply, poissonDerivKernel_zero, one_pow, mul_one, hpow, hnorm]
    have hnum : ‖y'‖ ^ 2 - 2 * t ^ 2 = t ^ 2 * (t⁻¹ ^ 2 * ‖y'‖ ^ 2 - 2) := by field_simp
    rw [hnum]
    calc t * ((2 * π)⁻¹ * (t ^ 2 * (t⁻¹ ^ 2 * ‖y'‖ ^ 2 - 2)) *
            (t ^ (-(5 : ℝ)) * (1 + t⁻¹ ^ 2 * ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2)))
        = (t * t ^ 2 * t ^ (-(5 : ℝ))) * ((2 * π)⁻¹ * (t⁻¹ ^ 2 * ‖y'‖ ^ 2 - 2) *
            (1 + t⁻¹ ^ 2 * ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2)) := by ring
      _ = t⁻¹ ^ 2 * ((2 * π)⁻¹ * (t⁻¹ ^ 2 * ‖y'‖ ^ 2 - 2) *
            (1 + t⁻¹ ^ 2 * ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2)) := by rw [ht5]
  | 1 =>
    simp only [poissonDerivScaled_apply, poissonDerivKernel_one, one_pow, mul_one, hpow,
      PiLp.smul_apply, smul_eq_mul]
    calc t * ((2 * π)⁻¹ * (-3 * t * y' 0) *
            (t ^ (-(5 : ℝ)) * (1 + ‖t⁻¹ • y'‖ ^ 2) ^ (-(5 : ℝ) / 2)))
        = (t * t ^ 2 * t ^ (-(5 : ℝ))) * ((2 * π)⁻¹ * (-3 * (t⁻¹ * y' 0)) *
            (1 + ‖t⁻¹ • y'‖ ^ 2) ^ (-(5 : ℝ) / 2)) := by field_simp
      _ = t⁻¹ ^ 2 * ((2 * π)⁻¹ * (-3 * (t⁻¹ * y' 0)) *
            (1 + ‖t⁻¹ • y'‖ ^ 2) ^ (-(5 : ℝ) / 2)) := by rw [ht5]
  | 2 =>
    simp only [poissonDerivScaled_apply, poissonDerivKernel_two, one_pow, mul_one, hpow,
      PiLp.smul_apply, smul_eq_mul]
    calc t * ((2 * π)⁻¹ * (-3 * t * y' 1) *
            (t ^ (-(5 : ℝ)) * (1 + ‖t⁻¹ • y'‖ ^ 2) ^ (-(5 : ℝ) / 2)))
        = (t * t ^ 2 * t ^ (-(5 : ℝ))) * ((2 * π)⁻¹ * (-3 * (t⁻¹ * y' 1)) *
            (1 + ‖t⁻¹ • y'‖ ^ 2) ^ (-(5 : ℝ) / 2)) := by field_simp
      _ = t⁻¹ ^ 2 * ((2 * π)⁻¹ * (-3 * (t⁻¹ * y' 1)) *
            (1 + ‖t⁻¹ • y'‖ ^ 2) ^ (-(5 : ℝ) / 2)) := by rw [ht5]

/-- The scale-invariant $L^1$ norm constant of `poissonDerivScaled a t`. -/
def poissonDerivL1Norm (a : Fin 3) : ℝ :=
  ∫ w' : Euclid2, ‖poissonDerivKernel a 1 w'‖

theorem poissonDerivL1Norm_nonneg (a : Fin 3) : 0 ≤ poissonDerivL1Norm a :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Exact $L^1$ norm invariance of `poissonDerivScaled a t` across all $t > 0$. -/
theorem eLpNorm_poissonDerivScaled_one (a : Fin 3) {t : ℝ} (ht : 0 < t) :
    eLpNorm (fun z' : Euclid2 ↦ (poissonDerivScaled a t z' : ℂ)) 1 volume =
      ENNReal.ofReal (poissonDerivL1Norm a) := by
  have hint : Integrable (fun z' : Euclid2 ↦ (poissonDerivScaled a t z' : ℂ)) volume :=
    ((integrable_poissonDerivKernel a ht).const_mul t).ofReal
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint]
  congr 1
  have hnorm : (fun z' : Euclid2 ↦ ‖(poissonDerivScaled a t z' : ℂ)‖) =
      fun z' ↦ t⁻¹ ^ 2 * ‖poissonDerivKernel a 1 (t⁻¹ • z')‖ := by
    ext z'
    rw [Complex.norm_real, poissonDerivScaled_eq_scale a ht z', norm_mul,
      Real.norm_of_nonneg (by positivity)]
  rw [hnorm, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
      (fun w' : Euclid2 ↦ ‖poissonDerivKernel a 1 w'‖) ht.le,
    finrank_euclideanSpace_fin, smul_eq_mul, poissonDerivL1Norm]
  field_simp

private lemma fourier_poissonDerivKernel_tangential (j : Fin 2) {t : ℝ} (ht : 0 < t)
    (ξ' : Euclid2) :
    𝓕 (fun y' : Euclid2 ↦ (poissonDerivKernel j.succ t y' : ℂ)) ξ' =
      (Complex.I * (2 * π * (ξ' j : ℂ))) * (Real.exp (-(2 * π * t * ‖ξ'‖)) : ℂ) := by
  let ej : Euclid2 := euclid2Basis j
  have hej_norm : ‖ej‖ = 1 := euclid2Basis.orthonormal.1 j
  have hej_j : ej j = 1 := by
    simp [ej, EuclideanSpace.single]
  have hkern_eq : ∀ y' : Euclid2, poissonDerivKernel j.succ t y' =
      (2 * π)⁻¹ * (-3 * t * y' j) * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2) := by
    intro y'; fin_cases j <;> rfl
  let s : Set ℝ := Ioo (-(t / 2)) (t / 2)
  have hs : s ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  let F : ℝ → Euclid2 → ℂ := fun h y' ↦
    Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) • (poisson2D t (y' + h • ej) : ℂ)
  let F' : ℝ → Euclid2 → ℂ := fun h y' ↦
    Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) •
      (poissonDerivKernel j.succ t (y' + h • ej) : ℂ)
  let bound : Euclid2 → ℝ := fun y' ↦ (2 * √2 * 2 / t) * poisson2D t y'
  have hbound_int : Integrable bound volume := (integrable_poisson2D ht).const_mul _
  have hF_meas : ∀ᶠ h in 𝓝 (0 : ℝ), AEStronglyMeasurable (F h) volume := by
    refine Filter.Eventually.of_forall fun h ↦ ?_
    have hc1 : Continuous
        (fun y' : Euclid2 ↦ (Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) : ℂ)) :=
      (continuous_subtypeVal.comp Real.continuous_fourierChar).comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg
    have hc2 : Continuous (fun y' : Euclid2 ↦ (poisson2D t (y' + h • ej) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.mul
          (Continuous.rpow_const
            (continuous_const.add ((continuous_id.add continuous_const).norm.pow 2))
            fun y' ↦ Or.inl (by positivity)))
    have : F h = fun y' ↦
        (Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) : ℂ) *
          (poisson2D t (y' + h • ej) : ℂ) := by
      ext y'; simp [F, Circle.smul_def]
    rw [this]; exact (hc1.mul hc2).aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    refine (integrable_poisson2D ht).norm.mono' hF_meas.self_of_nhds
      (Filter.Eventually.of_forall fun y' ↦ by
        simp only [F, zero_smul, add_zero, Circle.smul_def, norm_smul, Circle.norm_coe,
          one_mul, Complex.norm_real, le_refl])
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have hc1 : Continuous
        (fun y' : Euclid2 ↦ (Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) : ℂ)) :=
      (continuous_subtypeVal.comp Real.continuous_fourierChar).comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg
    have hc2 : Continuous (fun y' : Euclid2 ↦ (poissonDerivKernel j.succ t y' : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_poissonDerivKernel j.succ ht)
    have : F' 0 = fun y' ↦
        (Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) : ℂ) *
          (poissonDerivKernel j.succ t y' : ℂ) := by
      ext y'; simp [F', Circle.smul_def]
    rw [this]; exact (hc1.mul hc2).aestronglyMeasurable
  have h_bound : ∀ᵐ y' ∂volume, ∀ h ∈ s, ‖F' h y'‖ ≤ bound y' :=
    Filter.Eventually.of_forall fun y' h hh ↦ by
      have hhab : |h| ≤ t / 2 := abs_le.2 ⟨hh.1.le, hh.2.le⟩
      have htri : ‖y'‖ ≤ ‖y' + h • ej‖ + t / 2 := by
        have := norm_sub_le (y' + h • ej) (h • ej)
        simp only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, hej_norm, mul_one] at this
        linarith
      have hden_cmp : (t ^ 2 + ‖y'‖ ^ 2) / 2 ≤ t ^ 2 + ‖y' + h • ej‖ ^ 2 := by
        nlinarith [norm_nonneg y', norm_nonneg (y' + h • ej),
          sq_nonneg (‖y' + h • ej‖ - t / 2)]
      have hrpow : (t ^ 2 + ‖y' + h • ej‖ ^ 2) ^ (-(3 : ℝ) / 2) ≤
          2 * √2 * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hden_cmp
          (by norm_num : -(3 : ℝ) / 2 ≤ 0)
        rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
          show (2 : ℝ) ^ (-(3 : ℝ) / 2) = (2 * √2)⁻¹ by
            rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num),
              show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
              Real.rpow_add zero_lt_two, Real.rpow_one, ← Real.sqrt_eq_rpow],
          div_inv_eq_mul, mul_comm] at h1
        exact h1
      dsimp only [F', bound]
      rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      calc |poissonDerivKernel j.succ t (y' + h • ej)|
          ≤ (2 * π)⁻¹ * 2 * (t ^ 2 + ‖y' + h • ej‖ ^ 2) ^ (-(3 : ℝ) / 2) :=
            abs_poissonDerivKernel_le j.succ ht (y' + h • ej)
        _ ≤ (2 * π)⁻¹ * 2 *
              (2 * √2 * (t ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2)) := by gcongr
        _ = 2 * √2 * 2 / t * poisson2D t y' := by rw [poisson2D_apply]; field_simp
  have h_diff : ∀ᵐ y' ∂volume, ∀ h ∈ s, HasDerivAt (F · y') (F' h y') h :=
    Filter.Eventually.of_forall fun y' h _ ↦ by
      have hden : 0 < t ^ 2 + ‖y' + h • ej‖ ^ 2 := by positivity
      have hsq_eq : ∀ x : ℝ,
          ‖y' + x • ej‖ ^ 2 = ‖y'‖ ^ 2 + 2 * x * y' j + x ^ 2 := fun x ↦ by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hej_norm, mul_one, sq_abs,
          inner_smul_right, show ⟪y', ej⟫_ℝ = y' j by
            simp [ej, EuclideanSpace.inner_single_right]]
        ring
      have hinner : HasDerivAt (fun x : ℝ ↦ t ^ 2 + ‖y' + x • ej‖ ^ 2)
          (2 * (y' + h • ej) j) h := by
        have heq : (fun x : ℝ ↦ t ^ 2 + ‖y' + x • ej‖ ^ 2) =
            fun x ↦ t ^ 2 + ‖y'‖ ^ 2 + 2 * y' j * x + x ^ 2 := by
          ext x; rw [hsq_eq]; ring
        rw [heq]
        have hd1 :
            HasDerivAt (fun x : ℝ ↦ t ^ 2 + ‖y'‖ ^ 2 + 2 * y' j * x) (2 * y' j) h := by
          simpa using ((hasDerivAt_id h).const_mul (2 * y' j)).const_add (t ^ 2 + ‖y'‖ ^ 2)
        refine (hd1.add (hasDerivAt_pow 2 h)).congr_deriv ?_
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hej_j]
        ring
      have hreal : HasDerivAt (fun x : ℝ ↦ poisson2D t (y' + x • ej))
          (poissonDerivKernel j.succ t (y' + h • ej)) h := by
        have hd := (hinner.rpow_const (p := -(3 : ℝ) / 2) (Or.inl hden.ne')).const_mul
          ((2 * π)⁻¹ * t)
        refine hd.congr_deriv ?_
        rw [hkern_eq]; norm_num; ring
      have hcomp : HasDerivAt (fun x : ℝ ↦ (poisson2D t (y' + x • ej) : ℂ))
          (poissonDerivKernel j.succ t (y' + h • ej) : ℂ) h :=
        hreal.ofReal_comp
      simpa only [F, F', Circle.smul_def, smul_eq_mul] using
        hcomp.const_mul (Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) : ℂ)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff).2
  have hval : ∀ h : ℝ, ∫ y' : Euclid2, F h y' =
      (Real.fourierChar (h * ξ' j) : ℂ) * (Real.exp (-(2 * π * t * ‖ξ'‖)) : ℂ) := by
    intro h
    rw [← fourier_poisson2D ht ξ', Real.fourier_eq]
    have htr := integral_add_right_eq_self (μ := (volume : Measure Euclid2))
      (fun y' : Euclid2 ↦ F h y') (-(h • ej))
    rw [← htr]
    have hre : ∀ z' : Euclid2, F h (z' + -(h • ej)) =
        (Real.fourierChar (h * ξ' j) : ℂ) *
          (Real.fourierChar (-(⟪z', ξ'⟫_ℝ : ℝ)) •
            (poisson2D t z' : ℂ)) := fun z' ↦ by
      dsimp only [F]
      have harg : z' + -(h • ej) + h • ej = z' := neg_add_cancel_right z' (h • ej)
      have hphase : -(⟪z' + -(h • ej), ξ'⟫_ℝ) = h * ξ' j + -⟪z', ξ'⟫_ℝ := by
        rw [inner_add_left, inner_neg_left, real_inner_smul_left,
          show ⟪ej, ξ'⟫_ℝ = ξ' j by simp [ej, EuclideanSpace.inner_single_left]]
        ring
      rw [harg, hphase, AddChar.map_add_eq_mul, Circle.smul_def, Circle.smul_def,
        Circle.coe_mul, smul_eq_mul, smul_eq_mul, mul_assoc]
    simp_rw [hre]
    rw [integral_const_mul]
  have hderiv_rhs : HasDerivAt
      (fun h : ℝ ↦
        (Real.fourierChar (h * ξ' j) : ℂ) * (Real.exp (-(2 * π * t * ‖ξ'‖)) : ℂ))
      ((Complex.I * (2 * π * (ξ' j : ℂ))) *
        (Real.exp (-(2 * π * t * ‖ξ'‖)) : ℂ)) 0 := by
    have hexp : ∀ h : ℝ, (Real.fourierChar (h * ξ' j) : ℂ) =
        Complex.exp ((2 * π * Complex.I * (ξ' j : ℂ)) * (h : ℂ)) := fun h ↦ by
      rw [Real.fourierChar_apply]
      congr 1; push_cast; ring
    simp_rw [hexp]
    have hd1 : HasDerivAt (fun h : ℝ ↦ (2 * π * Complex.I * (ξ' j : ℂ)) * (h : ℂ))
        (2 * π * Complex.I * (ξ' j : ℂ)) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
        (2 * π * Complex.I * (ξ' j : ℂ))
    have hd2 := (hd1.cexp).mul_const (Real.exp (-(2 * π * t * ‖ξ'‖)) : ℂ)
    refine hd2.congr_deriv ?_
    simp; ring
  have huniq := (hderiv_int.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun h ↦ (hval h).symm)).unique hderiv_rhs
  simpa only [F', zero_smul, add_zero, ← Real.fourier_eq] using huniq

/-- **Fourier transform of `poissonDerivKernel`**:
- $a = 0$: $\mathcal{F}_2(\partial_t P_t)(\xi') = -2\pi\|\xi'\| e^{-2\pi t \|\xi'\|}$,
- $a = 1$: $\mathcal{F}_2(\partial_{y'_0} P_t)(\xi') = 2\pi i \xi'_0 e^{-2\pi t \|\xi'\|}$,
- $a = 2$: $\mathcal{F}_2(\partial_{y'_1} P_t)(\xi') = 2\pi i \xi'_1 e^{-2\pi t \|\xi'\|}$. -/
theorem fourier_poissonDerivKernel (a : Fin 3) {t : ℝ} (ht : 0 < t) (ξ' : Euclid2) :
    𝓕 (fun y' : Euclid2 ↦ (poissonDerivKernel a t y' : ℂ)) ξ' =
      match a with
      | 0 => (-(2 * π * ‖ξ'‖) : ℂ) * (Real.exp (-(2 * π * t * ‖ξ'‖)) : ℂ)
      | 1 => (Complex.I * (2 * π * (ξ' 0 : ℂ))) * (Real.exp (-(2 * π * t * ‖ξ'‖)) : ℂ)
      | 2 =>
        (Complex.I * (2 * π * (ξ' 1 : ℂ))) * (Real.exp (-(2 * π * t * ‖ξ'‖)) : ℂ) := by
  match a with
  | 0 =>
    let s : Set ℝ := Ioo (t / 2) (2 * t)
    have hs : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    let F : ℝ → Euclid2 → ℂ := fun r y' ↦
      Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) • (poisson2D r y' : ℂ)
    let F' : ℝ → Euclid2 → ℂ := fun r y' ↦
      Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) • (poissonDerivKernel 0 r y' : ℂ)
    let bound : Euclid2 → ℝ := fun y' ↦ (4 / t) * poisson2D (t / 2) y'
    have hbound_int : Integrable bound volume :=
      (integrable_poisson2D (by linarith : 0 < t / 2)).const_mul (4 / t)
    have hF_meas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) volume := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      have hr0 : 0 < r := hr
      have hc1 : Continuous
          (fun y' : Euclid2 ↦ (Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) : ℂ)) :=
        (continuous_subtypeVal.comp Real.continuous_fourierChar).comp
          (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg
      have hc2 : Continuous (fun y' : Euclid2 ↦ (poisson2D r y' : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_const.mul
            (Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
              fun y' ↦ Or.inl (by positivity)))
      have : F r = fun y' ↦
          (Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) : ℂ) * (poisson2D r y' : ℂ) := by
        ext y'; simp [F, Circle.smul_def]
      rw [this]; exact (hc1.mul hc2).aestronglyMeasurable
    have hF_int : Integrable (F t) volume := by
      refine (integrable_poisson2D ht).norm.mono' hF_meas.self_of_nhds
        (Filter.Eventually.of_forall fun y' ↦ by
          dsimp only [F]
          rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, Complex.norm_real])
    have hF'_meas : AEStronglyMeasurable (F' t) volume := by
      have hc1 : Continuous
          (fun y' : Euclid2 ↦ (Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) : ℂ)) :=
        (continuous_subtypeVal.comp Real.continuous_fourierChar).comp
          (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg
      have hc2 : Continuous (fun y' : Euclid2 ↦ (poissonDerivKernel 0 t y' : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_poissonDerivKernel 0 ht)
      have : F' t = fun y' ↦
          (Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) : ℂ) *
            (poissonDerivKernel 0 t y' : ℂ) := by
        ext y'; simp [F', Circle.smul_def]
      rw [this]; exact (hc1.mul hc2).aestronglyMeasurable
    have h_bound : ∀ᵐ y' ∂volume, ∀ r ∈ s, ‖F' r y'‖ ≤ bound y' :=
      Filter.Eventually.of_forall fun y' r hr ↦ by
        have hr0 : 0 < r := lt_trans (by positivity) hr.1
        dsimp only [F', bound]
        rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        calc |poissonDerivKernel 0 r y'|
            ≤ (2 * π)⁻¹ * 2 * (r ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2) :=
              abs_poissonDerivKernel_le 0 hr0 y'
          _ ≤ (2 * π)⁻¹ * 2 * ((t / 2) ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
              have hle : (t / 2) ^ 2 + ‖y'‖ ^ 2 ≤ r ^ 2 + ‖y'‖ ^ 2 := by nlinarith [hr.1]
              have hrpow : (r ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2) ≤
                  ((t / 2) ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
              gcongr
          _ = 4 / t * poisson2D (t / 2) y' := by rw [poisson2D_apply]; field_simp; ring
    have h_diff : ∀ᵐ y' ∂volume, ∀ r ∈ s, HasDerivAt (F · y') (F' r y') r :=
      Filter.Eventually.of_forall fun y' r hr ↦ by
        have hr0 : 0 < r := lt_trans (by positivity) hr.1
        have hden : 0 < r ^ 2 + ‖y'‖ ^ 2 := by positivity
        have hreal : HasDerivAt (fun x : ℝ ↦ poisson2D x y') (poissonDerivKernel 0 r y') r := by
          have hd1 : HasDerivAt (fun x : ℝ ↦ (2 * π)⁻¹ * x) (2 * π)⁻¹ r := by
            simpa using (hasDerivAt_id r).const_mul (2 * π)⁻¹
          have hd2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2))
              ((-(3 : ℝ) / 2) * (r ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2) * (2 * r)) r := by
            have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ‖y'‖ ^ 2) (2 * r) r := by
              simpa using (hasDerivAt_pow 2 r).add_const (‖y'‖ ^ 2)
            refine (hinner.rpow_const (p := -(3 : ℝ) / 2) (Or.inl hden.ne')).congr_deriv ?_
            norm_num; ring
          refine (hd1.mul hd2).congr_deriv ?_
          rw [poissonDerivKernel_zero]
          have hpow : (r ^ 2 + ‖y'‖ ^ 2) ^ (-(3 : ℝ) / 2) =
              (r ^ 2 + ‖y'‖ ^ 2) * (r ^ 2 + ‖y'‖ ^ 2) ^ (-(5 : ℝ) / 2) := by
            conv_rhs => lhs; rw [← Real.rpow_one (r ^ 2 + ‖y'‖ ^ 2)]
            rw [← Real.rpow_add hden]; norm_num
          rw [hpow]; ring
        have hcomp : HasDerivAt (fun x : ℝ ↦ (poisson2D x y' : ℂ))
            (poissonDerivKernel 0 r y' : ℂ) r :=
          hreal.ofReal_comp
        simpa only [F, F', Circle.smul_def, smul_eq_mul] using
          hcomp.const_mul (Real.fourierChar (-(⟪y', ξ'⟫_ℝ : ℝ)) : ℂ)
    have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
      hF'_meas h_bound hbound_int h_diff).2
    have hderiv_rhs : HasDerivAt (fun r : ℝ ↦ (Real.exp (-(2 * π * r * ‖ξ'‖)) : ℂ))
        ((-(2 * π * ‖ξ'‖) : ℂ) * (Real.exp (-(2 * π * t * ‖ξ'‖)) : ℂ)) t := by
      have hreal : HasDerivAt (fun r : ℝ ↦ Real.exp (-(2 * π * r * ‖ξ'‖)))
          (-(2 * π * ‖ξ'‖) * Real.exp (-(2 * π * t * ‖ξ'‖))) t := by
        have hlin :
            HasDerivAt (fun r : ℝ ↦ -(2 * π * r * ‖ξ'‖)) (-(2 * π * ‖ξ'‖)) t := by
          have : (fun r : ℝ ↦ -(2 * π * r * ‖ξ'‖)) =
              fun r ↦ (-(2 * π * ‖ξ'‖)) * r := by
            ext r; ring
          rw [this]; simpa using (hasDerivAt_id t).const_mul (-(2 * π * ‖ξ'‖))
        simpa [mul_comm] using hlin.exp
      refine (hreal.ofReal_comp).congr_deriv ?_
      push_cast; ring
    have hev : (fun r : ℝ ↦ (Real.exp (-(2 * π * r * ‖ξ'‖)) : ℂ)) =ᶠ[𝓝 t]
        fun r : ℝ ↦ ∫ y' : Euclid2, F r y' := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      simpa only [F, ← Real.fourier_eq] using (fourier_poisson2D hr ξ').symm
    have huniq := (hderiv_int.congr_of_eventuallyEq hev).unique hderiv_rhs
    simpa only [F', ← Real.fourier_eq] using huniq
  | 1 => exact fourier_poissonDerivKernel_tangential 0 ht ξ'
  | 2 => exact fourier_poissonDerivKernel_tangential 1 ht ξ'

end PoissonDerivKernel

end TauCeti.PDE
