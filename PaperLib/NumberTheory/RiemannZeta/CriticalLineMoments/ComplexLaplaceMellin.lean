/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.Defs
public import PaperLib.NumberTheory.CriticalLineMoments.MellinContour
public import PaperLib.NumberTheory.RiemannZeta.CriticalLineMoments.ComplexLaplaceEnergy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Complex Laplace–Mellin Representation for Critical-Line Moments

This module extends the real Kober–Atkinson Laplace–Mellin reduction to the right half-plane
and proves the uniform $O(\log(1/\delta))$ error estimate comparing
`PaperLib.RiemannZeta.zetaRemainderLaplace` at $z = \delta + i\alpha$ against the vertical Mellin
integral of $\Gamma(s)\zeta(s)^2 e^{-s \log w(z)}$ along $\mathrm{Re}(s) = -1/2$, under standard
Lean axioms.

## Main definitions

- `PaperLib.RiemannZeta.complexLaplaceW`: the complex shifted parameter
  $w(z) = 2\pi i (e^{-iz} - 1)$.

## Main results

- `PaperLib.RiemannZeta.complexLaplaceW_eq_trig`: trigonometric expansion at $z = \delta + i\alpha$.
- `PaperLib.RiemannZeta.re_complexLaplaceW_pos`, `PaperLib.RiemannZeta.im_complexLaplaceW_pos`,
  `PaperLib.RiemannZeta.abs_im_log_complexLaplaceW_lt_pi_div_two`: positivity of the real and
  imaginary parts of $w(\delta + i\alpha)$ and the principal-branch bound
  $\lvert \mathrm{Im}\log w \rvert < \pi/2$.
- `PaperLib.RiemannZeta.exists_complexLaplace_mellin_error_le`: uniform $O(\log(1/\delta))$
  comparison for $0 < \delta < 1/16$ and $\delta \le \alpha \le 1/2$.

## References

- A. Good (1977), *Ein $\Omega$-Resultat für das quadratische Mittel der Riemannschen Zetafunktion
  auf der kritischen Linie*, Invent. Math. 41 (3), 233–251.
- E. C. Titchmarsh (1986), *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University
  Press, Chapter VII.
* Jan Moser, *Jacob's ladders and wander from Hardy-Littlewood integral (1918) to the
  $ζ$-Platonic cube form of equivalent of the Fermat-Wiles theorem*, arXiv:2610.37723 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Real Set Topology

open RiemannZeta

namespace PaperLib.RiemannZeta

/-! ### 1. The Complex Parameter $w(z) = 2\pi i (e^{-iz} - 1)$ -/

/-- The complex shifted Laplace–Mellin parameter $w(z) = 2\pi i (e^{-iz} - 1)$. -/
@[expose] noncomputable def complexLaplaceW (z : ℂ) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (Complex.exp (-Complex.I * z) - 1)


/-- Trigonometric expansion of `complexLaplaceW` at $z = \delta + i\alpha$. -/
theorem complexLaplaceW_eq_trig (δ α : ℝ) :
    complexLaplaceW ((δ : ℂ) + (α : ℂ) * Complex.I) =
      (2 * (Real.pi : ℂ)) *
        (((Real.exp α * Real.sin δ : ℝ) : ℂ) +
          ((Real.exp α * Real.cos δ - 1 : ℝ) : ℂ) * Complex.I) := by
  dsimp only [complexLaplaceW]
  have harg : -Complex.I * ((δ : ℂ) + (α : ℂ) * Complex.I) =
      (α : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  have hid : Complex.I * ((Real.exp α : ℂ) *
      ((Real.cos δ : ℂ) + ((-Real.sin δ : ℝ) : ℂ) * Complex.I) - 1) =
      (((Real.exp α * Real.sin δ : ℝ) : ℂ) +
        ((Real.exp α * Real.cos δ - 1 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    calc Complex.I * ((Complex.exp (α : ℂ)) *
            ((Complex.cos (δ : ℂ)) + (-(Complex.sin (δ : ℂ))) * Complex.I) - 1)
        = (Complex.exp (α : ℂ)) * (Complex.sin (δ : ℂ)) * (-(Complex.I * Complex.I)) +
            ((Complex.exp (α : ℂ)) * (Complex.cos (δ : ℂ)) - 1) * Complex.I := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [mul_assoc, hid]

/-- Strict positivity of `(complexLaplaceW (δ + α * I)).re` for `0 < δ < 1`. -/
theorem re_complexLaplaceW_pos {δ α : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < (complexLaplaceW ((δ : ℂ) + (α : ℂ) * Complex.I)).re := by
  rw [complexLaplaceW_eq_trig]
  have hsin : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.two_le_pi])
  have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have hre : ((2 * (Real.pi : ℂ)) *
      (((Real.exp α * Real.sin δ : ℝ) : ℂ) +
        ((Real.exp α * Real.cos δ - 1 : ℝ) : ℂ) * Complex.I)).re =
      2 * Real.pi * (Real.exp α * Real.sin δ) := by
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  positivity

/-- Strict positivity of `(complexLaplaceW (δ + α * I)).im` for `0 < δ < 1 / 4` and `δ ≤ α`. -/
theorem im_complexLaplaceW_pos {δ α : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hδα : δ ≤ α) :
    0 < (complexLaplaceW ((δ : ℂ) + (α : ℂ) * Complex.I)).im := by
  rw [complexLaplaceW_eq_trig]
  have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have him : ((2 * (Real.pi : ℂ)) *
      (((Real.exp α * Real.sin δ : ℝ) : ℂ) +
        ((Real.exp α * Real.cos δ - 1 : ℝ) : ℂ) * Complex.I)).im =
      2 * Real.pi * (Real.exp α * Real.cos δ - 1) := by
    rw [hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    congr 1
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [him]
  have hcos_id : 1 - Real.cos δ = 2 * Real.sin (δ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (δ / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
    linarith [Real.sin_sq_add_cos_sq (δ / 2)]
  have hsin_nn : 0 ≤ Real.sin (δ / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith [Real.two_le_pi])).le
  have hsin_le : Real.sin (δ / 2) ≤ δ / 2 := Real.sin_le (half_pos hδ0).le
  have hcos_ge : 1 - δ ^ 2 / 2 ≤ Real.cos δ := by
    have hsq : Real.sin (δ / 2) ^ 2 ≤ (δ / 2) ^ 2 :=
      pow_le_pow_left₀ hsin_nn hsin_le 2
    linarith
  have hexp_ge : 1 + δ ≤ Real.exp α :=
    (by linarith [Real.add_one_le_exp δ] : 1 + δ ≤ Real.exp δ).trans (Real.exp_le_exp.mpr hδα)
  have hprod : 1 < Real.exp α * Real.cos δ := by
    have h1 : (1 + δ) * (1 - δ ^ 2 / 2) ≤ Real.exp α * Real.cos δ :=
      mul_le_mul hexp_ge hcos_ge (by nlinarith) (Real.exp_pos α).le
    have h2 : 1 < (1 + δ) * (1 - δ ^ 2 / 2) := by
      have : (1 + δ) * (1 - δ ^ 2 / 2) - 1 = δ * (1 - δ / 2 - δ ^ 2 / 2) := by ring
      nlinarith
    exact lt_of_lt_of_le h2 h1
  nlinarith [Real.pi_pos]

/-- Principal-branch imaginary part bound `|(Complex.log (complexLaplaceW (δ + α * I))).im| < π / 2`
for `0 < δ < 1`. -/
theorem abs_im_log_complexLaplaceW_lt_pi_div_two {δ α : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    |(Complex.log (complexLaplaceW ((δ : ℂ) + (α : ℂ) * Complex.I))).im| < Real.pi / 2 := by
  rw [Complex.log_im, Complex.abs_arg_lt_pi_div_two_iff]
  exact Or.inl (re_complexLaplaceW_pos hδ0 hδ1)

/-! ### 2. Integration by Parts and Exact Laplace Transform of `hardyLittlewoodMain` -/

private lemma zetaMeanSq_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    zetaMeanSq t ≤ 144 * (1 + t ^ 3) := by
  rw [zetaMeanSq_def]
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) t,
      ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤ 72 * (1 + t ^ 2) := by
    intro u hu
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_riemannZeta_half_add_mul_I_le u) 2
    rw [abs_of_nonneg hu.1] at h1
    have hu_sq : u ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
    nlinarith [sq_nonneg (u - 1)]
  have hint_le : ∫ u in (0 : ℝ)..t,
      ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      ∫ _u in (0 : ℝ)..t, (72 * (1 + t ^ 2) : ℝ) := by
    refine intervalIntegral.integral_mono_on ht
      (continuous_norm_riemannZeta_half_add_mul_I_sq.intervalIntegrable 0 t)
      (intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  have ht_le : t ≤ 1 + t ^ 3 := by
    rcases le_or_gt t 1 with h1 | h1
    · linarith [pow_nonneg ht 3]
    · have : t ≤ t ^ 3 := by nlinarith
      linarith
  nlinarith

private lemma integrableOn_norm_zeta_sq_mul_cexp {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn
      (fun t : ℝ ↦ ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-z * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_norm_riemannZeta_sq_mul_exp hz).mono' ?_ ?_
  · have hcont : Continuous (fun t : ℝ ↦
        ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-z * (t : ℂ))) :=
      (Complex.continuous_ofReal.comp
        continuous_norm_riemannZeta_half_add_mul_I_sq).mul (by fun_prop)
    exact hcont.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Complex.norm_exp, hre]

private lemma integral_zeta_sq_mul_cexp_eq_mul_integral_zetaMeanSq {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ),
        ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-z * (t : ℂ)) =
      z * ∫ t in Set.Ioi (0 : ℝ), (zetaMeanSq t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
  have hint_lhs := integrableOn_norm_zeta_sq_mul_cexp hz
  have hint_rhs := integrableOn_zetaMeanSq_mul_cexp hz
  have htend_lhs : Tendsto (fun T : ℝ ↦
      ∫ t in (0 : ℝ)..T,
        ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-z * (t : ℂ)))
      atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-z * (t : ℂ)))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint_lhs tendsto_id
  have htend_rhs_base : Tendsto (fun T : ℝ ↦
      ∫ t in (0 : ℝ)..T, (zetaMeanSq t : ℂ) * Complex.exp (-z * (t : ℂ)))
      atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), (zetaMeanSq t : ℂ) * Complex.exp (-z * (t : ℂ)))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint_rhs tendsto_id
  have htend_bdry : Tendsto (fun T : ℝ ↦ (zetaMeanSq T : ℂ) * Complex.exp (-z * (T : ℂ)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun T : ℝ ↦ T ^ (0 : ℝ) * Real.exp (-z.re * T)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 z.re hz
    have h3 : Tendsto (fun T : ℝ ↦ T ^ (3 : ℝ) * Real.exp (-z.re * T)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 z.re hz
    have h_upper : Tendsto (fun T : ℝ ↦ 144 * (Real.exp (-z.re * T) + T ^ 3 * Real.exp (-z.re * T)))
        atTop (𝓝 0) := by
      have hsum : Tendsto (fun T : ℝ ↦ Real.exp (-z.re * T) + T ^ 3 * Real.exp (-z.re * T))
          atTop (𝓝 (0 + 0)) :=
        (h0.congr fun T ↦ by simp).add
          (h3.congr fun T ↦ by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
      simpa using hsum.const_mul 144
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_upper
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hre : (-z * (T : ℂ)).re = -z.re * T := by simp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zetaMeanSq_nonneg hT),
      Complex.norm_exp, hre]
    calc zetaMeanSq T * Real.exp (-z.re * T)
        ≤ 144 * (1 + T ^ 3) * Real.exp (-z.re * T) :=
          mul_le_mul_of_nonneg_right (zetaMeanSq_le_cubic hT) (Real.exp_pos _).le
      _ = 144 * (Real.exp (-z.re * T) + T ^ 3 * Real.exp (-z.re * T)) := by ring
  have htend_ibp : Tendsto (fun T : ℝ ↦
      (zetaMeanSq T : ℂ) * Complex.exp (-z * (T : ℂ)) +
        z * ∫ t in (0 : ℝ)..T, (zetaMeanSq t : ℂ) * Complex.exp (-z * (t : ℂ)))
      atTop
      (𝓝 (0 + z * ∫ t in Set.Ioi (0 : ℝ),
        (zetaMeanSq t : ℂ) * Complex.exp (-z * (t : ℂ)))) :=
    htend_bdry.add (htend_rhs_base.const_mul z)
  rw [zero_add] at htend_ibp
  refine tendsto_nhds_unique htend_lhs (htend_ibp.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ ↦ (zetaMeanSq t : ℂ))
    (u' := fun t : ℝ ↦ ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ))
    (v := fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)))
    (v' := fun t : ℝ ↦ -z * Complex.exp (-z * (t : ℂ)))
    (fun t _ ↦ (hasDerivAt_zetaMeanSq t).ofReal_comp)
    (fun t _ ↦ by
      have hd_lin : HasDerivAt (fun w : ℂ ↦ -z * w) (-z) (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).const_mul (-z)
      exact (hd_lin.cexp.congr_deriv (by ring)).comp_ofReal)
    ((Complex.continuous_ofReal.comp
      continuous_norm_riemannZeta_half_add_mul_I_sq).intervalIntegrable 0 T)
    (Continuous.intervalIntegrable (by fun_prop) 0 T)
  have hneg_int : (∫ t in (0 : ℝ)..T, (zetaMeanSq t : ℂ) * (-z * Complex.exp (-z * (t : ℂ)))) =
      (-z) * ∫ t in (0 : ℝ)..T, (zetaMeanSq t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [zetaMeanSq_zero, Complex.ofReal_zero, zero_mul, sub_zero, hneg_int] at hibp
  linear_combination -hibp

private lemma abs_id_mul_log_le {t : ℝ} (ht : 0 < t) : |t * Real.log t| ≤ 1 + t ^ 2 := by
  rw [abs_mul, abs_of_pos ht]
  rcases le_or_gt 1 t with h1 | h1
  · have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg h1
    have hlog_le : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht).trans (by linarith)
    rw [abs_of_nonneg hlog_nn]
    nlinarith [sq_nonneg t]
  · have hlog_np : Real.log t ≤ 0 := Real.log_nonpos ht.le h1.le
    rw [abs_of_nonpos hlog_np]
    have hneg : -Real.log t = Real.log t⁻¹ := (Real.log_inv t).symm
    have hle : Real.log t⁻¹ ≤ t⁻¹ :=
      (Real.log_le_sub_one_of_pos (inv_pos.mpr ht)).trans (by linarith)
    calc t * -Real.log t = t * Real.log t⁻¹ := by rw [hneg]
      _ ≤ t * t⁻¹ := mul_le_mul_of_nonneg_left hle ht.le
      _ = 1 := mul_inv_cancel₀ ht.ne'
      _ ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]

private lemma abs_hardyLittlewoodMain_le {t : ℝ} (ht : 0 < t) :
    |hardyLittlewoodMain t| ≤
      (1 + |2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)|) * (1 + t ^ 2) := by
  rw [hardyLittlewoodMain_def]
  set c : ℝ := 2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)
  have ht_le : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  calc |t * Real.log t + c * t|
      ≤ |t * Real.log t| + |c * t| := abs_add_le _ _
    _ ≤ (1 + t ^ 2) + |c| * t := by
        rw [abs_mul c t, abs_of_pos ht]
        exact add_le_add (abs_id_mul_log_le ht) le_rfl
    _ ≤ (1 + t ^ 2) + |c| * (1 + t ^ 2) := by gcongr
    _ = (1 + |c|) * (1 + t ^ 2) := by ring

private lemma integrableOn_id_mul_exp_neg_Ioi {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-δ * t)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (1 : ℝ) * Real.exp (-δ * t ^ (1 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_one hδ
  exact h1.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi

private lemma integrableOn_id_mul_log_mul_exp_neg_Ioi {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ t * Real.log t * Real.exp (-δ * t)) (Set.Ioi 0) := by
  have hdom0 : IntegrableOn (fun t : ℝ ↦ t ^ (0 : ℝ) * Real.exp (-δ * t ^ (1 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_one hδ
  have hdom2 : IntegrableOn (fun t : ℝ ↦ t ^ (2 : ℝ) * Real.exp (-δ * t ^ (1 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_one hδ
  have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp (-δ * t) + t ^ 2 * Real.exp (-δ * t))
      (Set.Ioi 0) :=
    (hdom0.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi).add
      (hdom2.congr_fun (fun t _ ↦ by simp only [Real.rpow_two, Real.rpow_one]) measurableSet_Ioi)
  refine hdom.mono' ?_ ?_
  · have hcont : Continuous (fun t : ℝ ↦ t * Real.log t * Real.exp (-δ * t)) :=
      Real.continuous_mul_log.mul (by fun_prop)
    exact hcont.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc |t * Real.log t| * Real.exp (-δ * t)
        ≤ (1 + t ^ 2) * Real.exp (-δ * t) :=
          mul_le_mul_of_nonneg_right (abs_id_mul_log_le ht) (Real.exp_pos _).le
      _ = Real.exp (-δ * t) + t ^ 2 * Real.exp (-δ * t) := by ring

private lemma integral_Ioi_id_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-δ * t) = 1 / δ ^ 2 := by
  have hG2 : ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-u) = 1 := by
    have h1 := Real.Gamma_eq_integral (s := 2) zero_lt_two
    have h2 : Real.Gamma 2 = 1 := by simp
    rw [h2] at h1
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u * Real.exp (-u)) 0 hδ
  rw [mul_zero, hG2, smul_eq_mul, mul_one] at hcomp
  have hpull : (∫ t in Set.Ioi (0 : ℝ), (δ * t) * Real.exp (-(δ * t))) =
      δ * ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-δ * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp only [neg_mul]; ring
  rw [hpull] at hcomp
  have hmul := congrArg (δ⁻¹ * ·) hcomp
  rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] at hmul
  rw [hmul]
  ring

private lemma integral_Ioi_id_mul_log_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.log t * Real.exp (-δ * t) =
      (1 - Real.eulerMascheroniConstant - Real.log δ) / δ ^ 2 := by
  have hder1 := Real.hasDerivAt_Gamma_of_pos (s := 2) zero_lt_two
  have hder2 : HasDerivAt Real.Gamma (1 - Real.eulerMascheroniConstant) 2 := by
    have h := Real.hasDerivAt_Gamma_nat 1
    simp only [Nat.cast_one, one_add_one_eq_two, Nat.factorial_one, one_mul,
      harmonic_succ, harmonic_zero, zero_add, Rat.cast_one, inv_one] at h
    refine h.congr_deriv ?_
    ring
  have hG2' : ∫ u in Set.Ioi (0 : ℝ), u * Real.log u * Real.exp (-u) =
      1 - Real.eulerMascheroniConstant := by
    have heq := hder1.unique hder2
    rw [← heq]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_assoc]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u * Real.log u * Real.exp (-u)) 0 hδ
  rw [mul_zero, hG2', smul_eq_mul] at hcomp
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), (δ * t) * Real.log (δ * t) * Real.exp (-(δ * t))) =
      (δ * Real.log δ) * (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-δ * t)) +
        δ * (∫ t in Set.Ioi (0 : ℝ), t * Real.log t * Real.exp (-δ * t)) := by
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), (δ * t) * Real.log (δ * t) * Real.exp (-(δ * t)) =
        ∫ t in Set.Ioi (0 : ℝ),
          ((δ * Real.log δ) * (t * Real.exp (-δ * t)) +
            δ * (t * Real.log t * Real.exp (-δ * t))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [Real.log_mul hδ.ne' ht.ne']
      simp only [neg_mul]
      ring
    rw [hcongr, integral_add ((integrableOn_id_mul_exp_neg_Ioi hδ).const_mul _)
      ((integrableOn_id_mul_log_mul_exp_neg_Ioi hδ).const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit, integral_Ioi_id_mul_exp_neg hδ] at hcomp
  have h_eq : δ * ∫ t in Set.Ioi (0 : ℝ), t * Real.log t * Real.exp (-δ * t) =
      δ⁻¹ * (1 - Real.eulerMascheroniConstant) - (δ * Real.log δ) * (1 / δ ^ 2) := by
    linarith
  have hmul := congrArg (δ⁻¹ * ·) h_eq
  rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] at hmul
  rw [hmul]
  field_simp [hδ.ne']

private lemma integral_hardyLittlewoodMain_real {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Set.Ioi (0 : ℝ), hardyLittlewoodMain t * Real.exp (-δ * t) =
      (Real.eulerMascheroniConstant - Real.log (2 * Real.pi) - Real.log δ) / δ ^ 2 := by
  set c : ℝ := 2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), hardyLittlewoodMain t * Real.exp (-δ * t) =
      ∫ t in Set.Ioi (0 : ℝ),
        (t * Real.log t * Real.exp (-δ * t) + c * (t * Real.exp (-δ * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hardyLittlewoodMain_def]
    dsimp only [c]
    ring
  rw [hcongr, integral_add (integrableOn_id_mul_log_mul_exp_neg_Ioi hδ)
      ((integrableOn_id_mul_exp_neg_Ioi hδ).const_mul c),
    integral_const_mul, integral_Ioi_id_mul_log_mul_exp_neg hδ, integral_Ioi_id_mul_exp_neg hδ]
  dsimp only [c]
  ring

private lemma mul_integral_hardyLittlewoodMain_cexp {z : ℂ} (hz : 0 < z.re) :
    z * ∫ t in Set.Ioi (0 : ℝ), (hardyLittlewoodMain t : ℂ) * Complex.exp (-z * (t : ℂ)) =
      (((Real.eulerMascheroniConstant - Real.log (2 * Real.pi) : ℝ) : ℂ) - Complex.log z) / z := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let F : ℂ → ℂ := fun w ↦
    ∫ t in Set.Ioi (0 : ℝ), (hardyLittlewoodMain t : ℂ) * Complex.exp (-w * (t : ℂ))
  let G : ℂ → ℂ := fun w ↦
    (((Real.eulerMascheroniConstant - Real.log (2 * Real.pi) : ℝ) : ℂ) - Complex.log w) / w ^ 2
  set C_hl : ℝ := 1 + |2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)|
  have hF_diff : DifferentiableOn ℂ F U := by
    intro w₀ hw₀
    have hw₀_re : 0 < w₀.re := hw₀
    let r : ℝ := w₀.re / 2
    have hr : 0 < r := half_pos hw₀_re
    have hball : Metric.ball w₀ r ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ hr
    let H : ℂ → ℝ → ℂ := fun w t ↦
      (hardyLittlewoodMain t : ℂ) * Complex.exp (-w * (t : ℂ))
    let H' : ℂ → ℝ → ℂ := fun w t ↦
      -(t : ℂ) * (hardyLittlewoodMain t : ℂ) * Complex.exp (-w * (t : ℂ))
    let bound : ℝ → ℝ := fun t ↦
      C_hl * (t * Real.exp (-r * t) + t ^ 3 * Real.exp (-r * t))
    have hhl_cont : Continuous hardyLittlewoodMain := by
      have heq : hardyLittlewoodMain = fun t : ℝ ↦
          t * Real.log t +
            (2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)) * t :=
        funext hardyLittlewoodMain_def
      rw [heq]
      exact Real.continuous_mul_log.add (continuous_const.mul continuous_id)
    have hbound_int : IntegrableOn bound (Set.Ioi 0) := by
      have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (1 : ℝ) * Real.exp (-r * t ^ (1 : ℝ)))
          (Set.Ioi 0) :=
        integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_one hr
      have h3 : IntegrableOn (fun t : ℝ ↦ t ^ (3 : ℝ) * Real.exp (-r * t ^ (1 : ℝ)))
          (Set.Ioi 0) :=
        integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_one hr
      exact ((h1.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi).add
        (h3.congr_fun (fun t _ ↦ by
          simp only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            Real.rpow_one]) measurableSet_Ioi)).const_mul C_hl
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := H) (F' := H') (bound := bound) hball
      (Eventually.of_forall fun w ↦
        ((Complex.continuous_ofReal.comp hhl_cont).mul (by fun_prop)).aestronglyMeasurable.restrict)
      (integrableOn_hardyLittlewoodMain_mul_cexp hw₀_re)
      (by
        have hcont_H' : Continuous fun t : ℝ ↦
            -(t : ℂ) * (hardyLittlewoodMain t : ℂ) * Complex.exp (-w₀ * (t : ℂ)) :=
          (((Complex.continuous_ofReal.comp continuous_id).neg.mul
            (Complex.continuous_ofReal.comp hhl_cont)).mul (by fun_prop))
        exact hcont_H'.aestronglyMeasurable.restrict)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
        have hre_dist : |(w - w₀).re| ≤ ‖w - w₀‖ := Complex.abs_re_le_norm (w - w₀)
        have hnorm_lt : ‖w - w₀‖ < r := by simpa [Metric.mem_ball, Complex.dist_eq] using hw
        have hw_re : r < w.re := by
          have := (abs_lt.mp (hre_dist.trans_lt hnorm_lt)).1
          simp only [Complex.sub_re] at this
          dsimp only [r] at *
          linarith
        have hexp_le : Real.exp (-w.re * t) ≤ Real.exp (-r * t) :=
          Real.exp_le_exp.mpr (by nlinarith [ht.le])
        have hre : (-w * (t : ℂ)).re = -w.re * t := by simp
        dsimp only [H', bound]
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_exp, hre]
        calc t * |hardyLittlewoodMain t| * Real.exp (-w.re * t)
            ≤ t * (C_hl * (1 + t ^ 2)) * Real.exp (-r * t) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (abs_hardyLittlewoodMain_le ht) ht.le)
                hexp_le (Real.exp_pos _).le (mul_nonneg ht.le (by positivity))
          _ = C_hl * (t * Real.exp (-r * t) + t ^ 3 * Real.exp (-r * t)) := by ring)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
        have hlin : HasDerivAt (fun u : ℂ ↦ -u * (t : ℂ)) (-(t : ℂ)) w := by
          simpa using (hasDerivAt_id w).neg.mul_const (t : ℂ)
        have hexp := hlin.cexp
        have hmul := hexp.const_mul (hardyLittlewoodMain t : ℂ)
        refine hmul.congr_deriv ?_
        dsimp only [H']
        ring)
    exact hd.2.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U := by
    intro w hw
    have hw_re : 0 < w.re := hw
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
    have hlog_d : DifferentiableAt ℂ Complex.log w :=
      (Complex.hasDerivAt_log (Or.inl hw_re)).differentiableAt
    exact ((differentiableAt_const _ |>.sub hlog_d).div
      (differentiableAt_id.pow 2) (pow_ne_zero 2 hw_ne)).differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), F w = G w := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨O, hO_open, h1O, hOV⟩ := hV
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hO_open 1 h1O
    let x : ℝ := 1 + min (r / 2) (1 / 2)
    have hx_gt1 : 1 < x := by dsimp only [x]; linarith [lt_min (half_pos hr_pos) one_half_pos]
    have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
    have hx_mem : (x : ℂ) ∈ V := by
      apply hOV
      refine ⟨hball ?_, Complex.ofReal_ne_one.mpr hx_gt1.ne'⟩
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx_gt1)]
      have : x - 1 = min (r / 2) (1 / 2) := by dsimp only [x]; ring
      rw [this]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    refine ⟨(x : ℂ), hx_mem, ?_⟩
    dsimp only [F, G]
    have hofReal_int :
        ((∫ t in Set.Ioi (0 : ℝ), hardyLittlewoodMain t * Real.exp (-x * t) : ℝ) : ℂ) =
          ∫ t in Set.Ioi (0 : ℝ),
            ((hardyLittlewoodMain t * Real.exp (-x * t) : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi 0))
        (f := fun t : ℝ ↦ hardyLittlewoodMain t * Real.exp (-x * t))).symm
    have hcongr : (∫ t in Set.Ioi (0 : ℝ),
        (hardyLittlewoodMain t : ℂ) * Complex.exp (-(x : ℂ) * (t : ℂ))) =
        ∫ t in Set.Ioi (0 : ℝ),
          ((hardyLittlewoodMain t * Real.exp (-x * t) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      push_cast
      ring
    rw [hcongr, ← hofReal_int, integral_hardyLittlewoodMain_real hx_pos, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_log hx_pos.le]
  have hFG : F z = G z :=
    hF_an.eqOn_of_preconnected_of_frequently_eq hG_an
      (convex_halfSpace_re_gt 0).isPreconnected (by simp [U] : (1 : ℂ) ∈ U) hfreq hz
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  change z * F z = _
  rw [hFG]
  dsimp only [G]
  field_simp [hz_ne]

/-! ### 3. Functional-Equation Kernel Split, Side Bounds, and Periodicity Bridge -/

private noncomputable def complexLaplaceLogZ (z : ℂ) : ℂ :=
  (Real.log (2 * Real.pi) : ℂ) + ((Real.pi / 2 : ℂ) - z) * Complex.I

private noncomputable def complexLaplaceLogNeg (z : ℂ) : ℂ :=
  (Real.log (2 * Real.pi) : ℂ) - ((Real.pi / 2 : ℂ) + z) * Complex.I

private noncomputable def complexKernelPos (z s : ℂ) : ℂ :=
  Complex.exp (-Complex.I * z / 2) * mellinZetaSqIntegrand (complexLaplaceLogZ z) s

private noncomputable def complexKernelNeg (z s : ℂ) : ℂ :=
  Complex.exp (-Complex.I * z / 2) * mellinZetaSqIntegrand (complexLaplaceLogNeg z) s

private lemma norm_zeta_sq_mul_cexp_eq_complexKernels (z : ℂ) (t : ℝ) :
    ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-z * (t : ℂ)) =
      complexKernelPos z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) +
        complexKernelNeg z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs_conj : 1 - s = starRingEnd ℂ s := by
    dsimp only [s]
    apply Complex.ext
    · simp; norm_num
    · simp
  have hnorm_sq : ((‖riemannZeta s‖ ^ 2 : ℝ) : ℂ) = riemannZeta s * riemannZeta (1 - s) := by
    rw [hs_conj, riemannZeta_conj, Complex.mul_conj', Complex.ofReal_pow]
  have hnot_neg : ∀ n : ℕ, s ≠ -n := fun n h ↦ by
    have := congrArg Complex.re h; simp [s] at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs_ne1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  have hfe := riemannZeta_one_sub hnot_neg hs_ne1
  have h2pi_cpow : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-s) =
      Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) := by
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show ((2 : ℂ) * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le, mul_comm]
  have hexp_zt : Complex.exp (-z * (t : ℂ)) =
      Complex.exp (-Complex.I * z / 2 + Complex.I * z * s) := by
    congr 1
    dsimp only [s]
    apply Complex.ext
    · simp; ring
    · simp; ring
  rw [hnorm_sq, hfe, h2pi_cpow, Complex.cos, hexp_zt]
  dsimp only [complexKernelPos, complexKernelNeg, complexLaplaceLogZ, complexLaplaceLogNeg]
  rw [mellinZetaSqIntegrand_def, mellinZetaSqIntegrand_def]
  have hexp_pos : Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) *
      Complex.exp (-((Real.pi : ℂ) * s / 2) * Complex.I) *
      Complex.exp (-Complex.I * z / 2 + Complex.I * z * s) =
      Complex.exp (-Complex.I * z / 2) *
        Complex.exp (-s * ((Real.log (2 * Real.pi) : ℂ) +
          ((Real.pi / 2 : ℂ) - z) * Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have hexp_neg : Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) *
      Complex.exp ((Real.pi : ℂ) * s / 2 * Complex.I) *
      Complex.exp (-Complex.I * z / 2 + Complex.I * z * s) =
      Complex.exp (-Complex.I * z / 2) *
        Complex.exp (-s * ((Real.log (2 * Real.pi) : ℂ) - ((Real.pi / 2 : ℂ) +
          z) * Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  linear_combination
    (Complex.Gamma s * riemannZeta s ^ 2) * hexp_pos +
    (Complex.Gamma s * riemannZeta s ^ 2) * hexp_neg

private lemma exists_complex_side_integrals_bound :
    ∃ C_side : ℝ, 0 < C_side ∧ ∀ δ α : ℝ, 0 < δ → δ < 1 / 16 →
      IntegrableOn
        (fun u : ℝ ↦
          complexKernelPos ((δ : ℂ) + (α : ℂ) * Complex.I) ((1 / 2 : ℂ) - (u : ℂ) * Complex.I))
        (Set.Ioi 0) ∧
      IntegrableOn
        (fun t : ℝ ↦
          complexKernelNeg ((δ : ℂ) + (α : ℂ) * Complex.I) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
        (Set.Ioi 0) ∧
      ‖-(∫ u in Set.Ioi (0 : ℝ),
            complexKernelPos ((δ : ℂ) + (α : ℂ) * Complex.I)
              ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) +
          (∫ t in Set.Ioi (0 : ℝ),
            complexKernelNeg ((δ : ℂ) + (α : ℂ) * Complex.I)
              ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤ C_side := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := exists_stirling_bounds_on_strip (B := 1 / 2) (by norm_num)
  have hdom0 : IntegrableOn
      (fun u : ℝ ↦ (72 * c₂) * (Real.exp (-2 * u) + u ^ 2 * Real.exp (-2 * u))) (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (0 : ℝ) * Real.exp (-2 * u ^ (1 : ℝ))) (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_one two_pos
    have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (2 : ℝ) * Real.exp (-2 * u ^ (1 : ℝ))) (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_one two_pos
    exact ((h0.congr_fun (fun u _ ↦ by simp) measurableSet_Ioi).add
      (h2.congr_fun (fun u _ ↦ by simp only [Real.rpow_two, Real.rpow_one])
        measurableSet_Ioi)).const_mul (72 * c₂)
  let I_side : ℝ := ∫ u in Set.Ioi (0 : ℝ),
    (72 * c₂) * (Real.exp (-2 * u) + u ^ 2 * Real.exp (-2 * u))
  have hI_pos : 0 < I_side := by
    have hpos : 0 < ∫ u in (0 : ℝ)..1,
        (72 * c₂) * (Real.exp (-2 * u) + u ^ 2 * Real.exp (-2 * u)) :=
      intervalIntegral.integral_pos zero_lt_one (Continuous.continuousOn (by fun_prop))
        (fun _ _ ↦ by positivity) ⟨0, Set.left_mem_Icc.mpr zero_le_one, by positivity⟩
    rw [intervalIntegral.integral_of_le zero_le_one] at hpos
    exact hpos.trans_le (setIntegral_mono_set hdom0
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by positivity)
      (MeasureTheory.ae_subset.mpr (by
        rw [Set.sdiff_eq_empty.mpr Set.Ioc_subset_Ioi_self, measure_empty])))
  refine ⟨2 * I_side, by positivity, fun δ α hδ0 hδ16 ↦ ?_⟩
  set z : ℂ := (δ : ℂ) + (α : ℂ) * Complex.I
  have h_zeta_bd : ∀ t : ℝ, 0 ≤ t →
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ 72 * (1 + t ^ 2) := by
    intro t ht
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_riemannZeta_half_add_mul_I_le t) 2
    rw [abs_of_nonneg ht] at h1
    nlinarith [sq_nonneg (t - 1)]
  have h2pi : Real.exp (-(1 / 2) * Real.log (2 * Real.pi)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
      linarith)
  have hcont_pos : Continuous (fun u : ℝ ↦ complexKernelPos z ((1 / 2 : ℂ) -
    (u : ℂ) * Complex.I)) := by
    have heq : (fun u : ℝ ↦ complexKernelPos z ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) =
        fun u : ℝ ↦ Complex.exp (-Complex.I * z / 2) *
          (Complex.Gamma ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) *
            riemannZeta ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) ^ 2 *
            Complex.exp (-((1 / 2 : ℂ) - (u : ℂ) * Complex.I) * complexLaplaceLogZ z)) := by
      ext u; dsimp only [complexKernelPos]; rw [mellinZetaSqIntegrand_def]
    rw [heq]
    refine continuous_const.mul (((continuous_iff_continuousAt.mpr fun u ↦ ?_).mul
      (((continuous_riemannZeta_half_add_mul_I.comp continuous_neg).congr fun u ↦ by
        dsimp only [Function.comp_apply]; congr 1; push_cast; ring).pow 2)).mul (by fun_prop))
    have hnot : ∀ m : ℕ, (1 / 2 : ℂ) - (u : ℂ) * Complex.I ≠ -m := fun m h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Complex.differentiableAt_Gamma _ hnot).continuousAt.comp
      (f := fun v : ℝ ↦ (1 / 2 : ℂ) - (v : ℂ) * Complex.I) (by fun_prop)
  have hcont_neg : Continuous (fun t : ℝ ↦ complexKernelNeg z ((1 / 2 : ℂ) +
    (t : ℂ) * Complex.I)) := by
    have heq : (fun t : ℝ ↦ complexKernelNeg z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ Complex.exp (-Complex.I * z / 2) *
          (Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
            riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
            Complex.exp (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * complexLaplaceLogNeg z)) := by
      ext t; dsimp only [complexKernelNeg]; rw [mellinZetaSqIntegrand_def]
    rw [heq]
    refine continuous_const.mul (((continuous_iff_continuousAt.mpr fun t ↦ ?_).mul
      (continuous_riemannZeta_half_add_mul_I.pow 2)).mul (by fun_prop))
    have hnot : ∀ m : ℕ, (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ -m := fun m h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Complex.differentiableAt_Gamma _ hnot).continuousAt.comp
      (f := fun v : ℝ ↦ (1 / 2 : ℂ) + (v : ℂ) * Complex.I) (by fun_prop)
  have hbd_pos : ∀ u : ℝ, 0 < u →
      ‖complexKernelPos z ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)‖ ≤
        (72 * c₂) * (Real.exp (-2 * u) + u ^ 2 * Real.exp (-2 * u)) := by
    intro u hu
    dsimp only [complexKernelPos, complexLaplaceLogZ]
    rw [mellinZetaSqIntegrand_def, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hG := (hst ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) (by simp; norm_num) (by simp)).2
    have hre_G : ((1 / 2 : ℂ) - (u : ℂ) * Complex.I).re = 1 / 2 := by simp
    have him_G : |((1 / 2 : ℂ) - (u : ℂ) * Complex.I).im| = u := by simp [abs_of_pos hu]
    rw [hre_G, him_G, sub_self, Real.rpow_zero, mul_one] at hG
    have hζ : ‖riemannZeta ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) ^ 2‖ ≤ 72 * (1 + u ^ 2) := by
      have hc : (1 / 2 : ℂ) - (u : ℂ) * Complex.I =
          starRingEnd ℂ ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp
      rw [norm_pow, hc, riemannZeta_conj, Complex.norm_conj]
      exact h_zeta_bd u hu.le
    have hre1 : (-Complex.I * z / 2).re = α / 2 := by simp [z]
    have hre2 : (-((1 / 2 : ℂ) - (u : ℂ) * Complex.I) *
        ((Real.log (2 * Real.pi) : ℂ) + ((Real.pi / 2 : ℂ) - z) * Complex.I)).re =
        -(1 / 2) * Real.log (2 * Real.pi) - α / 2 + (-(Real.pi / 2) + δ) * u := by
      simp [z, Complex.mul_re]; ring
    have hexp_comb : Real.exp (α / 2) * Real.exp (-(1 / 2) * Real.log (2 * Real.pi) - α / 2 +
        (-(Real.pi / 2) + δ) * u) =
        Real.exp (-(1 / 2) * Real.log (2 * Real.pi)) * Real.exp ((-(Real.pi / 2) + δ) * u) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hre1, hre2]
    have hexp_2 : Real.exp (-Real.pi * u / 2) * Real.exp ((-(Real.pi / 2) + δ) * u) ≤
        Real.exp (-2 * u) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, hu.le])
    calc Real.exp (α / 2) *
          (‖Complex.Gamma ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) *
              riemannZeta ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) ^ 2‖ *
            Real.exp (-(1 / 2) * Real.log (2 * Real.pi) - α / 2 + (-(Real.pi / 2) + δ) * u))
        = ‖Complex.Gamma ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) *
              riemannZeta ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) ^ 2‖ *
            (Real.exp (α / 2) *
              Real.exp (-(1 / 2) * Real.log (2 * Real.pi) - α / 2 +
                (-(Real.pi / 2) + δ) * u)) := by ring
      _ = ‖Complex.Gamma ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) *
              riemannZeta ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) ^ 2‖ *
            (Real.exp (-(1 / 2) * Real.log (2 * Real.pi)) *
              Real.exp ((-(Real.pi / 2) + δ) * u)) := by rw [hexp_comb]
      _ ≤ (c₂ * Real.exp (-Real.pi * u / 2) * (72 * (1 + u ^ 2))) *
            (1 * Real.exp ((-(Real.pi / 2) + δ) * u)) := by
          rw [norm_mul]; gcongr
      _ = (72 * c₂) * (1 + u ^ 2) *
            (Real.exp (-Real.pi * u / 2) * Real.exp ((-(Real.pi / 2) + δ) * u)) := by ring
      _ ≤ (72 * c₂) * (1 + u ^ 2) * Real.exp (-2 * u) := by gcongr
      _ = (72 * c₂) * (Real.exp (-2 * u) + u ^ 2 * Real.exp (-2 * u)) := by ring
  have hbd_neg : ∀ t : ℝ, 0 < t →
      ‖complexKernelNeg z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (72 * c₂) * (Real.exp (-2 * t) + t ^ 2 * Real.exp (-2 * t)) := by
    intro t ht
    dsimp only [complexKernelNeg, complexLaplaceLogNeg]
    rw [mellinZetaSqIntegrand_def, norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_exp, Complex.norm_exp]
    have hG := (hst ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) (by simp; norm_num) (by simp)).2
    have hre_G : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
    have him_G : |((1 / 2 : ℂ) + (t : ℂ) * Complex.I).im| = t := by simp [abs_of_pos ht]
    rw [hre_G, him_G, sub_self, Real.rpow_zero, mul_one] at hG
    have hζ := h_zeta_bd t ht.le
    have hre1 : (-Complex.I * z / 2).re = α / 2 := by simp [z]
    have hre2 : (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        ((Real.log (2 * Real.pi) : ℂ) - ((Real.pi / 2 : ℂ) + z) * Complex.I)).re =
        -(1 / 2) * Real.log (2 * Real.pi) - α / 2 - (Real.pi / 2 + δ) * t := by
      simp [z, Complex.mul_re]; ring
    have hexp_comb : Real.exp (α / 2) * Real.exp (-(1 / 2) * Real.log (2 * Real.pi) - α / 2 -
        (Real.pi / 2 + δ) * t) =
        Real.exp (-(1 / 2) * Real.log (2 * Real.pi)) * Real.exp (-(Real.pi / 2 + δ) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp_2 : Real.exp (-Real.pi * t / 2) * Real.exp (-(Real.pi / 2 + δ) * t) ≤
        Real.exp (-2 * t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, ht.le])
    rw [hre1, hre2]
    calc Real.exp (α / 2) *
          (‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
            Real.exp (-(1 / 2) * Real.log (2 * Real.pi) - α / 2 - (Real.pi / 2 + δ) * t))
        = ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
            (Real.exp (α / 2) * Real.exp (-(1 / 2) * Real.log (2 * Real.pi) - α / 2 -
              (Real.pi / 2 + δ) * t)) := by ring
      _ = ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
            (Real.exp (-(1 / 2) * Real.log (2 * Real.pi)) *
              Real.exp (-(Real.pi / 2 + δ) * t)) := by rw [hexp_comb]
      _ ≤ c₂ * Real.exp (-Real.pi * t / 2) * (72 * (1 + t ^ 2)) *
            (1 * Real.exp (-(Real.pi / 2 + δ) * t)) := by gcongr
      _ = (72 * c₂) * (1 + t ^ 2) *
            (Real.exp (-Real.pi * t / 2) * Real.exp (-(Real.pi / 2 + δ) * t)) := by ring
      _ ≤ (72 * c₂) * (1 + t ^ 2) * Real.exp (-2 * t) := by gcongr
      _ = (72 * c₂) * (Real.exp (-2 * t) + t ^ 2 * Real.exp (-2 * t)) := by ring
  have hint_pos : IntegrableOn
      (fun u : ℝ ↦ complexKernelPos z ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) (Set.Ioi 0) :=
    hdom0.mono' hcont_pos.aestronglyMeasurable.restrict
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hbd_pos u hu)
  have hint_neg : IntegrableOn
      (fun t : ℝ ↦ complexKernelNeg z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) (Set.Ioi 0) :=
    hdom0.mono' hcont_neg.aestronglyMeasurable.restrict
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hbd_neg t ht)
  refine ⟨hint_pos, hint_neg, ?_⟩
  have h1 : ‖∫ u in Set.Ioi (0 : ℝ), complexKernelPos z ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)‖ ≤
      I_side := by
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono_on hint_pos.norm hdom0 measurableSet_Ioi fun u hu ↦ hbd_pos u hu
  have h2 : ‖∫ t in Set.Ioi (0 : ℝ), complexKernelNeg z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      I_side := by
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono_on hint_neg.norm hdom0 measurableSet_Ioi fun t ht ↦ hbd_neg t ht
  have htri : ‖-(∫ u in Set.Ioi (0 : ℝ),
        complexKernelPos z ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) +
      (∫ t in Set.Ioi (0 : ℝ),
        complexKernelNeg z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      ‖∫ u in Set.Ioi (0 : ℝ), complexKernelPos z ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)‖ +
        ‖∫ t in Set.Ioi (0 : ℝ), complexKernelNeg z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
    simpa [norm_neg] using norm_add_le
      (-(∫ u in Set.Ioi (0 : ℝ), complexKernelPos z ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)))
      (∫ t in Set.Ioi (0 : ℝ), complexKernelNeg z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
  linarith

private lemma exp_complexLaplaceLogZ_eq {z : ℂ} :
    Complex.exp (complexLaplaceLogZ z) = complexLaplaceW z + 2 * (Real.pi : ℂ) * Complex.I := by
  dsimp only [complexLaplaceLogZ]
  dsimp only [complexLaplaceW]
  have harg : (Real.log (2 * Real.pi) : ℂ) + ((Real.pi / 2 : ℂ) - z) * Complex.I =
      (Real.log (2 * Real.pi) : ℂ) + ((Real.pi / 2 : ℂ) * Complex.I + (-Complex.I * z)) := by
    ring
  rw [harg, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity),
    Complex.exp_pi_div_two_mul_I]
  push_cast
  ring

private lemma integral_two_line_complexLaplaceLogZ_eq {δ α : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ y : ℝ, mellinZetaSqIntegrand (complexLaplaceLogZ ((δ : ℂ) + (α : ℂ) * Complex.I))
        ((2 : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y : ℝ, mellinZetaSqIntegrand
        (Complex.log (complexLaplaceW ((δ : ℂ) + (α : ℂ) * Complex.I)))
        ((2 : ℂ) + (y : ℂ) * Complex.I) := by
  set z : ℂ := (δ : ℂ) + (α : ℂ) * Complex.I
  set w : ℂ := complexLaplaceW z
  have hw_re : 0 < w.re := re_complexLaplaceW_pos hδ0 hδ1
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hZ_im : |(complexLaplaceLogZ z).im| < Real.pi / 2 := by
    have him : (complexLaplaceLogZ z).im = Real.pi / 2 - δ := by simp [complexLaplaceLogZ, z]
    rw [him, abs_of_pos (by linarith [Real.two_le_pi])]; linarith
  have hW_im : |(Complex.log w).im| < Real.pi / 2 :=
    abs_im_log_complexLaplaceW_lt_pi_div_two hδ0 hδ1
  have hZ_re : 0 < (Complex.exp (complexLaplaceLogZ z)).re := by
    rw [exp_complexLaplaceLogZ_eq]
    simpa [w] using hw_re
  have hW_re : 0 < (Complex.exp (Complex.log w)).re := by
    rwa [Complex.exp_log hw_ne]
  rw [integral_two_line_zeta_sq_eq_tsum hZ_im hZ_re,
    integral_two_line_zeta_sq_eq_tsum hW_im hW_re]
  congr 1
  refine tsum_congr fun p ↦ ?_
  set k : ℕ := (p.1 + 1) * (p.2 + 1)
  rw [exp_complexLaplaceLogZ_eq, Complex.exp_log hw_ne, mul_add, Complex.exp_add]
  have hper : Complex.exp (-(k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    have : -(k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        ((-(k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [hper, mul_one]

/-! ### 4. Main Complex Laplace–Mellin Error Estimate -/

/-- **Complex Laplace–Mellin representation error bound** (proved under standard Lean axioms):
for `z = δ + α * I` with `0 < δ < 1 / 16` and `δ ≤ α ≤ 1 / 2`, the difference between
`z * ∫_0^∞ (zetaMeanSq t - hardyLittlewoodMain t) * exp (-z * t) dt` and
`exp (-I * z / 2) * ∫_{-∞}^∞ mellinZetaSqIntegrand (log (complexLaplaceW z)) (-1/2 + I * y) dy`
is bounded in norm by `C_mellin * Real.log (1 / δ)`. -/
theorem exists_complexLaplace_mellin_error_le :
    ∃ C_mellin : ℝ, 0 < C_mellin ∧ ∀ δ α : ℝ, 0 < δ → δ < 1 / 16 → δ ≤ α → α ≤ 1 / 2 →
      ‖((δ : ℂ) + (α : ℂ) * Complex.I) * zetaRemainderLaplace δ α -
        Complex.exp (-Complex.I * ((δ : ℂ) + (α : ℂ) * Complex.I) / 2) *
          ∫ y : ℝ, mellinZetaSqIntegrand
            (Complex.log (complexLaplaceW ((δ : ℂ) + (α : ℂ) * Complex.I)))
            (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C_mellin * Real.log (1 / δ) := by
  obtain ⟨C_side, hC_side, hside⟩ := exists_complex_side_integrals_bound
  let C_A : ℝ := |Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) + Real.pi / 2 + 1
  let C_B : ℝ := C_A + 3
  let C_Z : ℝ := |Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) + Real.pi / 2 + 1
  let C_mellin : ℝ :=
    C_side + Real.exp (1 / 4) * (Real.pi / 2) + C_Z + (4 * C_B + 12 + 4 * C_A)
  have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hCA_pos : 0 < C_A := by dsimp only [C_A]; positivity
  have hCmellin_pos : 0 < C_mellin := by dsimp only [C_mellin, C_B, C_Z]; positivity
  refine ⟨C_mellin, hCmellin_pos, fun δ α hδ0 hδ16 hδα hαhalf ↦ ?_⟩
  set z : ℂ := (δ : ℂ) + (α : ℂ) * Complex.I
  set w : ℂ := complexLaplaceW z
  set L_Z : ℂ := complexLaplaceLogZ z
  set L_W : ℂ := Complex.log w
  have hz_re : 0 < z.re := by simpa [z] using hδ0
  have hδ1 : δ < 1 := by linarith
  have hw_re : 0 < w.re := re_complexLaplaceW_pos hδ0 hδ1
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_re
  have hZ_im : |L_Z.im| < Real.pi / 2 := by
    have him : L_Z.im = Real.pi / 2 - δ := by simp [L_Z, complexLaplaceLogZ, z]
    rw [him, abs_of_pos (by linarith [Real.two_le_pi])]; linarith
  have hW_im : |L_W.im| < Real.pi / 2 := abs_im_log_complexLaplaceW_lt_pi_div_two hδ0 hδ1
  have hlog_ge1 : 1 ≤ Real.log (1 / δ) := by
    have h1 : Real.exp 1 ≤ 1 / δ := by
      have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      rw [le_div_iff₀ hδ0]
      nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / δ) := Real.log_le_log (Real.exp_pos 1) h1
  -- Step 1: Decompose the LHS using integration by parts, Hardy-Littlewood transform,
  -- functional-equation split, and Mellin contour shifts.
  have hdiff_split : zetaRemainderLaplace δ α =
      (∫ t in Set.Ioi (0 : ℝ), (zetaMeanSq t : ℂ) * Complex.exp (-z * (t : ℂ))) -
        (∫ t in Set.Ioi (0 : ℝ), (hardyLittlewoodMain t : ℂ) * Complex.exp (-z * (t : ℂ))) :=
    zetaRemainderLaplace_eq_sub hδ0
  obtain ⟨_, hint_side_neg, hside_bd⟩ := hside δ α hδ0 hδ16
  have hint_pos_full : Integrable
      (fun t : ℝ ↦ complexKernelPos z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) volume :=
    ((integrable_mellinZetaSqIntegrand_vertical hZ_im (σ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun y ↦ by push_cast; rfl)).const_mul _
  have hsplit_zeta :
      (∫ t in Set.Ioi (0 : ℝ),
        ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-z * (t : ℂ))) =
      (∫ t : ℝ, complexKernelPos z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ u in Set.Ioi (0 : ℝ),
          complexKernelPos z ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) +
        (∫ t in Set.Ioi (0 : ℝ),
          complexKernelNeg z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hcongr_Ioi : (∫ t in Set.Ioi (0 : ℝ),
        ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-z * (t : ℂ))) =
        ∫ t in Set.Ioi (0 : ℝ),
          (complexKernelPos z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) +
            complexKernelNeg z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ norm_zeta_sq_mul_cexp_eq_complexKernels z t
    rw [hcongr_Ioi, integral_add hint_pos_full.integrableOn hint_side_neg]
    have hfull_eq : (∫ t : ℝ, complexKernelPos z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t in Set.Iic (0 : ℝ), complexKernelPos z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) +
          (∫ t in Set.Ioi (0 : ℝ), complexKernelPos z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_pos_full.integrableOn hint_pos_full.integrableOn]
    have hIic_eq : (∫ t in Set.Iic (0 : ℝ),
        complexKernelPos z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ u in Set.Ioi (0 : ℝ), complexKernelPos z ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) := by
      simpa [sub_eq_add_neg] using (integral_comp_neg_Ioi (0 : ℝ)
        (fun t : ℝ ↦ complexKernelPos z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))).symm
    rw [hfull_eq, hIic_eq]
    ring
  have hcontour : (∫ t : ℝ, complexKernelPos z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.exp (-Complex.I * z / 2) *
        (∫ y : ℝ, mellinZetaSqIntegrand L_W (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.exp (-Complex.I * z / 2) *
        (2 * (Real.pi : ℂ) * (1 / 4 : ℂ) -
          2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) - L_Z) * Complex.exp (-L_Z)) +
          2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) -
            L_W) * Complex.exp (-L_W))) := by
    have hA := integral_two_sub_half_mellinZetaSqIntegrand hZ_im
    have hP := integral_two_line_complexLaplaceLogZ_eq (α := α) hδ0 hδ1
    have hB1 := integral_two_sub_half_mellinZetaSqIntegrand hW_im
    have hB2 := integral_half_sub_neg_half_mellinZetaSqIntegrand hW_im
    dsimp only [complexKernelPos]
    rw [integral_const_mul, ← mul_sub]
    congr 1
    dsimp only [L_Z, L_W, w, z] at *
    linear_combination -hA + hP + hB1 + hB2
  set Side : ℂ :=
    -(∫ u in Set.Ioi (0 : ℝ), complexKernelPos z ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) +
    (∫ t in Set.Ioi (0 : ℝ), complexKernelNeg z ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
  set A_c : ℂ := ((Real.eulerMascheroniConstant - Real.log (2 * Real.pi) : ℝ) : ℂ) - Complex.log z
  set B_c : ℂ := (Real.eulerMascheroniConstant : ℂ) - L_W
  have h_err_eq :
      z * zetaRemainderLaplace δ α -
          Complex.exp (-Complex.I * z / 2) *
            ∫ y : ℝ, mellinZetaSqIntegrand L_W (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) =
      Side +
        Complex.exp (-Complex.I * z / 2) * (2 * (Real.pi : ℂ) * (1 / 4 : ℂ)) +
        (-(Complex.exp (-Complex.I * z / 2) *
          (2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) -
            L_Z) * Complex.exp (-L_Z))))) +
        (Complex.exp (-Complex.I * z / 2) * (2 * (Real.pi : ℂ) * (B_c * Complex.exp (-L_W))) -
          A_c / z) := by
    rw [hdiff_split, mul_sub, ← integral_zeta_sq_mul_cexp_eq_mul_integral_zetaMeanSq hz_re,
      mul_integral_hardyLittlewoodMain_cexp hz_re, hsplit_zeta]
    dsimp only [Side, A_c, B_c]
    linear_combination hcontour
  -- Step 2: Bound each of the four pieces uniformly.
  have hz_norm_lo : δ ≤ ‖z‖ := by
    calc δ = |z.re| := by simp [z, abs_of_pos hδ0]
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hz_norm_hi : ‖z‖ < 3 / 4 := by
    have hsq : ‖z‖ ^ 2 = δ ^ 2 + α ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [z, sq]
    have hsq_lt : ‖z‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := by nlinarith
    nlinarith [hsq_lt, norm_nonneg z]
  have hnorm_half : ‖-Complex.I * z / 2‖ ≤ 1 := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_ofNat]
    linarith
  have hpiece2 : ‖Complex.exp (-Complex.I * z / 2) * (2 * (Real.pi : ℂ) * (1 / 4 : ℂ))‖ ≤
      Real.exp (1 / 4) * (Real.pi / 2) := by
    have hre : (-Complex.I * z / 2).re = α / 2 := by simp [z]
    rw [norm_mul, Complex.norm_exp, hre]
    have hexp : Real.exp (α / 2) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr (by linarith)
    have hpi : ‖2 * (Real.pi : ℂ) * (1 / 4 : ℂ)‖ = Real.pi / 2 := by
      have : (2 * (Real.pi : ℂ) * (1 / 4 : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (half_pos Real.pi_pos).le]
    rw [hpi]
    exact mul_le_mul_of_nonneg_right hexp (half_pos Real.pi_pos).le
  have hpiece3 : ‖-(Complex.exp (-Complex.I * z / 2) *
      (2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) - L_Z) * Complex.exp (-L_Z))))‖ ≤
      C_Z := by
    have hexp_Z : Complex.exp (-Complex.I * z / 2) * (2 * (Real.pi : ℂ) * Complex.exp (-L_Z)) =
        -Complex.I * Complex.exp (Complex.I * z / 2) := by
      dsimp only [L_Z, complexLaplaceLogZ]
      have harg : -((Real.log (2 * Real.pi) : ℂ) + ((Real.pi / 2 : ℂ) - z) * Complex.I) =
          -(Real.log (2 * Real.pi) : ℂ) +
            (-((Real.pi / 2 : ℂ) * Complex.I) + Complex.I * z) := by ring
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_neg,
        ← Complex.ofReal_exp, Real.exp_log (by positivity), Complex.exp_pi_div_two_mul_I]
      have h2pi : (2 * (Real.pi : ℂ)) * (((2 * Real.pi : ℝ) : ℂ)⁻¹) = 1 := by
        push_cast
        exact mul_inv_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hcomb : Complex.exp (-Complex.I * z / 2) * Complex.exp (Complex.I * z) =
          Complex.exp (Complex.I * z / 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc Complex.exp (-Complex.I * z / 2) *
              (2 * (Real.pi : ℂ) *
                (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (Complex.I⁻¹ * Complex.exp (Complex.I * z))))
          = ((2 * (Real.pi : ℂ)) * (((2 * Real.pi : ℝ) : ℂ)⁻¹)) * Complex.I⁻¹ *
              (Complex.exp (-Complex.I * z / 2) * Complex.exp (Complex.I * z)) := by ring
        _ = 1 * (-Complex.I) * Complex.exp (Complex.I * z / 2) := by
            rw [h2pi, Complex.inv_I, hcomb]
        _ = -Complex.I * Complex.exp (Complex.I * z / 2) := by ring
    have hrearr : -(Complex.exp (-Complex.I * z / 2) *
        (2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) - L_Z) * Complex.exp (-L_Z)))) =
        -(((Real.eulerMascheroniConstant : ℂ) - L_Z) *
          (Complex.exp (-Complex.I * z / 2) * (2 * (Real.pi : ℂ) * Complex.exp (-L_Z)))) := by ring
    rw [hrearr, hexp_Z, norm_neg, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_exp]
    have hre_half : (Complex.I * z / 2).re = -(α / 2) := by simp [z]; ring
    have hexp_le1 : Real.exp (Complex.I * z / 2).re ≤ 1 := by
      rw [hre_half, Real.exp_le_one_iff]; linarith
    have hLZ_norm : ‖(Real.eulerMascheroniConstant : ℂ) - L_Z‖ ≤ C_Z := by
      dsimp only [L_Z, complexLaplaceLogZ]
      have hrew : (Real.eulerMascheroniConstant : ℂ) -
          ((Real.log (2 * Real.pi) : ℂ) + ((Real.pi / 2 : ℂ) - z) * Complex.I) =
          (Real.eulerMascheroniConstant : ℂ) - (Real.log (2 * Real.pi) : ℂ) -
            (Real.pi / 2 : ℂ) * Complex.I + z * Complex.I := by ring
      rw [hrew]
      have h1 : ‖(Real.eulerMascheroniConstant : ℂ) - (Real.log (2 * Real.pi) : ℂ) -
            (Real.pi / 2 : ℂ) * Complex.I‖ ≤
          |Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) + Real.pi / 2 := by
        calc ‖(Real.eulerMascheroniConstant : ℂ) - (Real.log (2 * Real.pi) : ℂ) -
              (Real.pi / 2 : ℂ) * Complex.I‖
            ≤ ‖(Real.eulerMascheroniConstant : ℂ)‖ + ‖(Real.log (2 * Real.pi) : ℂ)‖ +
                ‖(Real.pi / 2 : ℂ) * Complex.I‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ = |Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) + Real.pi / 2 := by
              simp [Complex.norm_real, abs_of_nonneg hlog2pi_nn, abs_of_pos Real.pi_pos]
      calc ‖(Real.eulerMascheroniConstant : ℂ) - (Real.log (2 * Real.pi) : ℂ) -
              (Real.pi / 2 : ℂ) * Complex.I + z * Complex.I‖
          ≤ ‖(Real.eulerMascheroniConstant : ℂ) - (Real.log (2 * Real.pi) : ℂ) -
                (Real.pi / 2 : ℂ) * Complex.I‖ + ‖z * Complex.I‖ := norm_add_le _ _
        _ ≤ (|Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) + Real.pi / 2) + ‖z‖ := by
            rw [norm_mul, Complex.norm_I, mul_one]; gcongr
        _ ≤ C_Z := by dsimp only [C_Z]; linarith
    calc ‖(Real.eulerMascheroniConstant : ℂ) - L_Z‖ * Real.exp (Complex.I * z / 2).re
        ≤ C_Z * 1 :=
          mul_le_mul hLZ_norm hexp_le1 (Real.exp_pos _).le (by dsimp only [C_Z]; positivity)
      _ = C_Z := mul_one C_Z
  -- Step 3: Piece 4 comparison between `w(z)` and `2πz`.
  have hw_sub_2piz : ‖w - 2 * (Real.pi : ℂ) * z‖ ≤ 2 * Real.pi * ‖z‖ ^ 2 := by
    dsimp only [w]
    dsimp only [complexLaplaceW]
    have hrew : 2 * (Real.pi : ℂ) * Complex.I * (Complex.exp (-Complex.I * z) - 1) -
        2 * (Real.pi : ℂ) * z =
        2 * (Real.pi : ℂ) * Complex.I * (Complex.exp (-Complex.I * z) - 1 - (-Complex.I * z)) := by
      have hid : 2 * (Real.pi : ℂ) * Complex.I * (-Complex.I * z) = 2 * (Real.pi : ℂ) * z := by
        rw [mul_assoc, ← mul_assoc Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      rw [← hid]
      ring
    rw [hrew, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hnorm_iz : ‖-Complex.I * z‖ ≤ 1 := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact hz_norm_hi.le.trans (by norm_num)
    have hexp_bd := Complex.norm_exp_sub_one_sub_id_le hnorm_iz
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul] at hexp_bd
    exact mul_le_mul_of_nonneg_left hexp_bd (by positivity)
  set q : ℂ := w / (2 * (Real.pi : ℂ) * z)
  have h2piz_ne : 2 * (Real.pi : ℂ) * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hz_ne
  have h2piz_norm : ‖2 * (Real.pi : ℂ) * z‖ = 2 * Real.pi * ‖z‖ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hq_sub_1 : ‖q - 1‖ ≤ ‖z‖ := by
    have hrew : q - 1 = (w - 2 * (Real.pi : ℂ) * z) / (2 * (Real.pi : ℂ) * z) := by
      dsimp only [q]; field_simp [h2piz_ne]
    rw [hrew, norm_div, h2piz_norm, div_le_iff₀ (by positivity : 0 < 2 * Real.pi * ‖z‖)]
    calc ‖w - 2 * (Real.pi : ℂ) * z‖
        ≤ 2 * Real.pi * ‖z‖ ^ 2 := hw_sub_2piz
      _ = ‖z‖ * (2 * Real.pi * ‖z‖) := by ring
  have hq_sub_lt : ‖q - 1‖ < 3 / 4 := hq_sub_1.trans_lt hz_norm_hi
  have hq_re : 0 < q.re := by
    have h1 : |q.re - 1| ≤ ‖q - 1‖ := by simpa using Complex.abs_re_le_norm (q - 1)
    linarith [(abs_lt.mp (h1.trans_lt hq_sub_lt)).1]
  have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq_re
  have hq_norm_lo : 1 / 4 ≤ ‖q‖ := by
    have := norm_sub_norm_le (1 : ℂ) q
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hw_norm_lo : (Real.pi / 2) * ‖z‖ ≤ ‖w‖ := by
    have hw_eq : w = (2 * (Real.pi : ℂ) * z) * q := by dsimp only [q]; field_simp [h2piz_ne]
    rw [hw_eq, norm_mul, h2piz_norm]
    calc (Real.pi / 2) * ‖z‖ = (2 * Real.pi * ‖z‖) * (1 / 4) := by ring
      _ ≤ (2 * Real.pi * ‖z‖) * ‖q‖ := mul_le_mul_of_nonneg_left hq_norm_lo (by positivity)
  have hLW_diff : L_W - ((Real.log (2 * Real.pi) : ℂ) + Complex.log z) = Complex.log q := by
    have hw_eq : w = (2 * (Real.pi : ℂ) * z) * q := by dsimp only [q]; field_simp [h2piz_ne]
    have harg1 : |(2 * (Real.pi : ℂ) * z).arg| < Real.pi / 2 := by
      rw [Complex.abs_arg_lt_pi_div_two_iff]
      refine Or.inl ?_
      have hre : (2 * (Real.pi : ℂ) * z).re = 2 * Real.pi * δ := by simp [z]
      rw [hre]; positivity
    have harg2 : |q.arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq_re)
    have harg_mem : (2 * (Real.pi : ℂ) * z).arg + q.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      have ha1 := abs_lt.mp harg1
      have ha2 := abs_lt.mp harg2
      exact ⟨by linarith, by linarith⟩
    have hlog_mul := (Complex.log_mul_eq_add_log_iff h2piz_ne hq_ne).mpr harg_mem
    have hlog_2pi : Complex.log (2 * (Real.pi : ℂ) * z) =
        (Real.log (2 * Real.pi) : ℂ) + Complex.log z := by
      have h := Complex.log_mul_ofReal (2 * Real.pi) (by positivity) z hz_ne
      rwa [show z * ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * z by push_cast; ring] at h
    dsimp only [L_W]
    rw [hw_eq, hlog_mul, hlog_2pi]
    ring
  have hAB_norm : ‖B_c - A_c‖ ≤ 3 * ‖z‖ := by
    have hBA : B_c - A_c = -Complex.log q := by
      dsimp only [B_c, A_c]
      push_cast
      linear_combination -hLW_diff
    rw [hBA, norm_neg, show q = 1 + (q - 1) by ring]
    have hlog_bd := Complex.norm_log_one_add_le (hq_sub_lt.trans (by norm_num : (3 / 4 : ℝ) < 1))
    have h1m_pos : 0 < 1 - ‖q - 1‖ := by linarith
    have hinv_le : (1 - ‖q - 1‖)⁻¹ ≤ 4 := by
      rw [inv_le_iff_one_le_mul₀ h1m_pos]
      linarith
    have hsq_le : ‖q - 1‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq_sub_1 2
    calc ‖Complex.log (1 + (q - 1))‖
        ≤ ‖q - 1‖ ^ 2 * (1 - ‖q - 1‖)⁻¹ / 2 + ‖q - 1‖ := hlog_bd
      _ ≤ ‖z‖ ^ 2 * 4 / 2 + ‖z‖ := by gcongr
      _ = (2 * ‖z‖ + 1) * ‖z‖ := by ring
      _ ≤ 3 * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
  have hA_norm : ‖A_c‖ ≤ C_A * Real.log (1 / δ) := by
    have hlogz_norm : ‖Complex.log z‖ ≤ Real.log (1 / δ) + Real.pi / 2 := by
      have hsplit : Complex.log z =
        ((Complex.log z).re : ℂ) + ((Complex.log z).im : ℂ) * Complex.I :=
        (Complex.re_add_im (Complex.log z)).symm
      rw [hsplit]
      have hre_abs : |(Complex.log z).re| ≤ Real.log (1 / δ) := by
        rw [Complex.log_re]
        have hle1 : ‖z‖ ≤ 1 := hz_norm_hi.le.trans (by norm_num)
        have hlog_np : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg z) hle1
        rw [abs_of_nonpos hlog_np, Real.log_div one_ne_zero hδ0.ne', Real.log_one, zero_sub,
          neg_le_neg_iff]
        exact Real.log_le_log hδ0 hz_norm_lo
      have him_abs : |(Complex.log z).im| ≤ Real.pi / 2 := by
        rw [Complex.log_im]
        exact (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re)).le
      calc ‖((Complex.log z).re : ℂ) + ((Complex.log z).im : ℂ) * Complex.I‖
          ≤ ‖((Complex.log z).re : ℂ)‖ + ‖((Complex.log z).im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |(Complex.log z).re| + |(Complex.log z).im| := by simp [Complex.norm_real]
        _ ≤ Real.log (1 / δ) + Real.pi / 2 := add_le_add hre_abs him_abs
    dsimp only [A_c]
    have hconst : ‖((Real.eulerMascheroniConstant - Real.log (2 * Real.pi) : ℝ) : ℂ)‖ ≤
        |Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |Real.eulerMascheroniConstant - Real.log (2 * Real.pi)|
          ≤ |Real.eulerMascheroniConstant| + |Real.log (2 * Real.pi)| := abs_sub _ _
        _ = |Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) := by
            rw [abs_of_nonneg hlog2pi_nn]
    calc ‖((Real.eulerMascheroniConstant - Real.log (2 * Real.pi) : ℝ) : ℂ) - Complex.log z‖
        ≤ ‖((Real.eulerMascheroniConstant - Real.log (2 * Real.pi) : ℝ) : ℂ)‖ +
            ‖Complex.log z‖ := norm_sub_le _ _
      _ ≤ (|Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) + Real.pi / 2) +
            Real.log (1 / δ) := by linarith
      _ ≤ (|Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) + Real.pi / 2) *
            Real.log (1 / δ) + Real.log (1 / δ) := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) hlog_ge1
      _ = C_A * Real.log (1 / δ) := by dsimp only [C_A]; ring
  have hB_norm : ‖B_c‖ ≤ C_B * Real.log (1 / δ) := by
    have hB_eq : B_c = A_c + (B_c - A_c) := by ring
    rw [hB_eq]
    calc ‖A_c + (B_c - A_c)‖ ≤ ‖A_c‖ + ‖B_c - A_c‖ := norm_add_le _ _
      _ ≤ C_A * Real.log (1 / δ) + 3 * ‖z‖ := add_le_add hA_norm hAB_norm
      _ ≤ C_A * Real.log (1 / δ) + 3 := by linarith [hz_norm_hi]
      _ ≤ C_A * Real.log (1 / δ) + 3 * Real.log (1 / δ) := by linarith
      _ = C_B * Real.log (1 / δ) := by dsimp only [C_B]; ring
  have hpiece4 :
      ‖Complex.exp (-Complex.I * z / 2) * (2 * (Real.pi : ℂ) * (B_c * Complex.exp (-L_W))) -
        A_c / z‖ ≤ (4 * C_B + 12 + 4 * C_A) * Real.log (1 / δ) := by
    have hexp_LW : Complex.exp (-L_W) = w⁻¹ := by
      dsimp only [L_W]; rw [Complex.exp_neg, Complex.exp_log hw_ne]
    have hsplit4 :
        Complex.exp (-Complex.I * z / 2) * (2 * (Real.pi : ℂ) * (B_c * Complex.exp (-L_W))) -
          A_c / z =
        (Complex.exp (-Complex.I * z / 2) - 1) * (2 * (Real.pi : ℂ) * B_c / w) +
          (2 * (Real.pi : ℂ) * (B_c - A_c) / w) +
          A_c * ((2 * (Real.pi : ℂ) * z - w) / (w * z)) := by
      rw [hexp_LW]
      field_simp [hw_ne, hz_ne]
      ring
    rw [hsplit4]
    have h4a : ‖(Complex.exp (-Complex.I * z / 2) - 1) * (2 * (Real.pi : ℂ) * B_c / w)‖ ≤
        4 * C_B * Real.log (1 / δ) := by
      have h_exp : ‖Complex.exp (-Complex.I * z / 2) - 1‖ ≤ ‖z‖ := by
        have h := Complex.norm_exp_sub_one_le hnorm_half
        have hnorm_half_eq : ‖-Complex.I * z / 2‖ = ‖z‖ / 2 := by
          rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_ofNat]
        linarith
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      calc ‖Complex.exp (-Complex.I * z / 2) - 1‖ * (2 * Real.pi * ‖B_c‖ / ‖w‖)
          ≤ ‖z‖ * (2 * Real.pi * (C_B * Real.log (1 / δ)) / ((Real.pi / 2) * ‖z‖)) := by
            gcongr
        _ = 4 * C_B * Real.log (1 / δ) := by
            have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
            field_simp [hzn, Real.pi_ne_zero]; ring
    have h4b : ‖2 * (Real.pi : ℂ) * (B_c - A_c) / w‖ ≤ 12 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      calc 2 * Real.pi * ‖B_c - A_c‖ / ‖w‖
          ≤ 2 * Real.pi * (3 * ‖z‖) / ((Real.pi / 2) * ‖z‖) := by gcongr
        _ = 12 := by
            have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
            field_simp [hzn, Real.pi_ne_zero]; ring
    have h4c : ‖A_c * ((2 * (Real.pi : ℂ) * z - w) / (w * z))‖ ≤ 4 * C_A * Real.log (1 / δ) := by
      rw [norm_mul, norm_div, norm_mul, norm_sub_rev (2 * (Real.pi : ℂ) * z) w]
      calc ‖A_c‖ * (‖w - 2 * (Real.pi : ℂ) * z‖ / (‖w‖ * ‖z‖))
          ≤ (C_A * Real.log (1 / δ)) * ((2 * Real.pi * ‖z‖ ^ 2) / ((Real.pi / 2 * ‖z‖) * ‖z‖)) := by
            gcongr
        _ = 4 * C_A * Real.log (1 / δ) := by
            have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
            field_simp [hzn, Real.pi_ne_zero]; ring
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    calc ‖(Complex.exp (-Complex.I * z / 2) - 1) * (2 * (Real.pi : ℂ) * B_c / w)‖ +
            ‖2 * (Real.pi : ℂ) * (B_c - A_c) / w‖ +
          ‖A_c * ((2 * (Real.pi : ℂ) * z - w) / (w * z))‖
        ≤ 4 * C_B * Real.log (1 / δ) + 12 + 4 * C_A * Real.log (1 / δ) := by linarith
      _ ≤ 4 * C_B * Real.log (1 / δ) + 12 * Real.log (1 / δ) + 4 * C_A * Real.log (1 / δ) := by
          linarith
      _ = (4 * C_B + 12 + 4 * C_A) * Real.log (1 / δ) := by ring
  -- Step 4: Combine all four pieces using `1 ≤ Real.log (1 / δ)`.
  rw [h_err_eq]
  have hside_sc : C_side ≤ C_side * Real.log (1 / δ) := le_mul_of_one_le_right hC_side.le hlog_ge1
  have hp2_sc : Real.exp (1 / 4) * (Real.pi / 2) ≤
    Real.exp (1 / 4) * (Real.pi / 2) * Real.log (1 / δ) :=
    le_mul_of_one_le_right (by positivity) hlog_ge1
  have hp3_sc : C_Z ≤ C_Z * Real.log (1 / δ) :=
    le_mul_of_one_le_right (by dsimp only [C_Z]; positivity) hlog_ge1
  refine ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
  dsimp only [C_mellin]
  linarith

end PaperLib.RiemannZeta
