module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Exact Smoothed Approximate Functional Equation Contour Shift

This module establishes the exact contour-shift identities for the rational-weight smoothed
approximate functional equation:

1. Explicit Stirling vertical-strip decay bounds `norm_Gammaℝ_strip_le` and
   `norm_completedRiemannZeta_strip_le`.
2. `completedRiemannZeta_eq_smoothed_integral`: shifting `Λ(s + w) K_A(w) e^{-i (π/4) w}` across
   `Re w = ±σ₀` picks up the poles at `w = 0`, `w = -s`, and `w = 1 - s`.
3. `hardyZ_eq_two_re_smoothed_integral`: exact critical-line formula for `hardyZ t`.
4. `integral_Gammaℝ_mul_zeta_mul_expRatKernel_eq_tsum`: term-by-term Dirichlet-series expansion
   on any line `Re(z + σ₀) > 1`.
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ExplicitPrimeAbundancy

public section

/-- Explicit vertical-strip decay bound for `Gammaℝ u` when `1/2 ≤ Re u ≤ B + 1` and
`2 ≤ |Im u|`:
`‖Gammaℝ u‖ ≤ exp (B ^ 2 + 2 * B + 5) * (|u.im| + 2) ^ B * exp (-(π / 4) * |u.im|)`. -/
theorem norm_Gammaℝ_strip_le {u : ℂ} {B : ℝ} (hB : 1 ≤ B)
    (hu_lo : 1 / 2 ≤ u.re) (hu_hi : u.re ≤ B + 1) (him : 2 ≤ |u.im|) :
    ‖Gammaℝ u‖ ≤
      Real.exp (B ^ 2 + 2 * B + 5) * (|u.im| + 2) ^ B * Real.exp (-(π / 4) * |u.im|) := by
  rw [Gammaℝ_def, norm_mul]
  have hpi_bd : ‖(π : ℂ) ^ (-u / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hre_neg : (-u / 2).re ≤ 0 := by simp; linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) hre_neg
  set w : ℂ := u / 2
  have hw_re : 0 < w.re := by simp [w]; linarith
  have hw_re_hi : w.re ≤ (B + 1) / 2 := by simp [w]; linarith
  have hw_im : |w.im| = |u.im| / 2 := by simp [w, abs_div]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hw_norm_ge : 1 ≤ ‖w‖ := by
    have := Complex.abs_im_le_norm w
    linarith [hw_im]
  have hst_ub : Real.log ‖Complex.Gamma w‖ -
      ((w.re - 1 / 2) * Real.log ‖w‖ - w.im * w.arg - w.re + Real.log (2 * π) / 2) ≤
      1 / (6 * ‖w‖) := by
    rw [← TauCeti.stirlingRemainder_re (Complex.mem_slitPlane_iff.mpr (Or.inl hw_re))]
    exact ((Complex.re_le_norm _).trans_lt
      (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hw_re.le hw0)).le
  have hang : w.im * w.arg ≥ (π / 2) * |w.im| - (π / 2) * w.re := by
    have h1 := abs_im_mul_pi_div_two_sub_abs_arg_le hw_re
    have h2 : w.im * w.arg = |w.im| * |w.arg| := by
      rcases le_total 0 w.im with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Complex.arg_nonneg_iff.mpr h)]
      · rcases eq_or_lt_of_le h with h0 | hlt
        · simp [h0]
        · rw [abs_of_neg hlt, abs_of_neg (Complex.arg_neg_iff.mpr hlt)]; ring
    nlinarith
  have hnorm_w_le : ‖w‖ ≤ Real.exp ((B + 1) / 2) * (|u.im| + 2) := by
    have h1 : ‖w‖ ≤ w.re + |w.im| := by
      have := Complex.norm_le_abs_re_add_abs_im w; rwa [abs_of_pos hw_re] at this
    have h2 : w.re + |w.im| ≤ ((B + 1) / 2 + 1) * (|u.im| + 2) := by
      nlinarith [hw_re_hi, hw_im, abs_nonneg u.im]
    have h3 : (B + 1) / 2 + 1 ≤ Real.exp ((B + 1) / 2) := by
      linarith [Real.add_one_le_exp ((B + 1) / 2)]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))
  have hlog_w : Real.log ‖w‖ ≤ (B + 1) / 2 + Real.log (|u.im| + 2) := by
    calc Real.log ‖w‖ ≤ Real.log (Real.exp ((B + 1) / 2) * (|u.im| + 2)) :=
          Real.log_le_log (norm_pos_iff.mpr hw0) hnorm_w_le
      _ = (B + 1) / 2 + Real.log (|u.im| + 2) := by
          rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  have hterm1 : (w.re - 1 / 2) * Real.log ‖w‖ ≤ B * Real.log (|u.im| + 2) + B * (B + 1) / 2 := by
    have h1 : (w.re - 1 / 2) * Real.log ‖w‖ ≤ B * Real.log ‖w‖ :=
      mul_le_mul_of_nonneg_right (by linarith [hw_re_hi]) (Real.log_nonneg hw_norm_ge)
    nlinarith [hlog_w]
  have hlog2pi : Real.log (2 * π) / 2 ≤ 2 := by
    have h1 : 2 * π ≤ Real.exp 4 := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h4 : Real.exp 2 * Real.exp 2 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.pi_lt_four, Real.exp_pos 2]
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_exp] at this; linarith
  have h2w : 1 / (6 * ‖w‖) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hw_norm_ge]
  have hconst_le : π * (B + 1) / 4 + B * (B + 1) / 2 + 4 ≤ B ^ 2 + 2 * B + 5 := by
    have hpi4 : π < 4 := Real.pi_lt_four
    nlinarith
  have hgam_le : ‖Complex.Gamma w‖ ≤
      Real.exp (B ^ 2 + 2 * B + 5) * (|u.im| + 2) ^ B * Real.exp (-(π / 4) * |u.im|) := by
    have hlog_gam : Real.log ‖Complex.Gamma w‖ ≤
        (B ^ 2 + 2 * B + 5) + B * Real.log (|u.im| + 2) + (-(π / 4) * |u.im|) := by
      have hpi_re : (π / 2) * w.re ≤ π * (B + 1) / 4 := by nlinarith [hw_re_hi, Real.pi_pos]
      have hpi_im : (π / 2) * |w.im| = (π / 4) * |u.im| := by rw [hw_im]; ring
      linarith [hst_ub, hang, hterm1, hlog2pi, h2w, hpi_re, hpi_im, hw_re, hconst_le]
    have hne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw_re
    rw [← Real.exp_log (norm_pos_iff.mpr hne)]
    calc Real.exp (Real.log ‖Complex.Gamma w‖)
        ≤ Real.exp ((B ^ 2 + 2 * B + 5) + B * Real.log (|u.im| + 2) + (-(π / 4) * |u.im|)) :=
          Real.exp_le_exp.mpr hlog_gam
      _ = Real.exp (B ^ 2 + 2 * B + 5) * (|u.im| + 2) ^ B * Real.exp (-(π / 4) * |u.im|) := by
          rw [Real.exp_add, Real.exp_add,
            Real.rpow_def_of_pos (by positivity : 0 < |u.im| + 2), mul_comm B]
  calc ‖(π : ℂ) ^ (-u / 2)‖ * ‖Complex.Gamma w‖
      ≤ 1 * (Real.exp (B ^ 2 + 2 * B + 5) * (|u.im| + 2) ^ B * Real.exp (-(π / 4) * |u.im|)) :=
        mul_le_mul hpi_bd hgam_le (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Decay bound for `completedRiemannZeta z` in a vertical strip `|z.re| ≤ B`, `|z.im| ≥ 2`:
`‖Λ(z)‖ ≤ 200 * exp (B ^ 2 + 2 * B + 5) * (|z.im| + 2) ^ (B + 2) * exp (-(π / 4) * |z.im|)`. -/
theorem norm_completedRiemannZeta_strip_le {z : ℂ} {B : ℝ} (hB : 1 ≤ B)
    (hre : |z.re| ≤ B) (him : 2 ≤ |z.im|) :
    ‖completedRiemannZeta z‖ ≤
      200 * Real.exp (B ^ 2 + 2 * B + 5) * (|z.im| + 2) ^ (B + 2) *
        Real.exp (-(π / 4) * |z.im|) := by
  suffices hhalf : ∀ u : ℂ, (1 / 2 : ℝ) ≤ u.re → u.re ≤ B + 1 → 2 ≤ |u.im| →
      ‖completedRiemannZeta u‖ ≤
        200 * Real.exp (B ^ 2 + 2 * B + 5) * (|u.im| + 2) ^ (B + 2) *
          Real.exp (-(π / 4) * |u.im|) by
    rcases le_total (1 / 2 : ℝ) z.re with hge | hle
    · exact hhalf z hge (by linarith [(abs_le.mp hre).2]) him
    · rw [← completedRiemannZeta_one_sub z]
      have h1 : (1 / 2 : ℝ) ≤ (1 - z).re := by simp; linarith
      have h2 : (1 - z).re ≤ B + 1 := by simp; linarith [(abs_le.mp hre).1]
      have h3 : |(1 - z).im| = |z.im| := by simp
      simpa [h3] using hhalf (1 - z) h1 h2 (by rwa [h3])
  intro u hu_lo hu_hi hu_im
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu_lo; linarith
  have hζ_bd : ‖riemannZeta u‖ ≤ 200 * (|u.im| + 2) ^ (2 : ℝ) := by
    have h1 := norm_riemannZeta_le_of_neg_half_le_re (by linarith) hu_im
    simpa [Real.rpow_two] using h1
  have hΓ_eq : completedRiemannZeta u = Gammaℝ u * riemannZeta u := by
    have hΓne : Gammaℝ u ≠ 0 := by
      rw [Gammaℝ_def]
      exact mul_ne_zero
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
        (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    rw [riemannZeta_def_of_ne_zero hu0, mul_div_cancel₀ _ hΓne]
  have hΓ_bd := norm_Gammaℝ_strip_le hB hu_lo hu_hi hu_im
  have hprod : (|u.im| + 2) ^ B * (|u.im| + 2) ^ (2 : ℝ) = (|u.im| + 2) ^ (B + 2) := by
    rw [← Real.rpow_add (by positivity : 0 < |u.im| + 2)]
  rw [hΓ_eq, norm_mul]
  calc ‖Gammaℝ u‖ * ‖riemannZeta u‖
      ≤ (Real.exp (B ^ 2 + 2 * B + 5) * (|u.im| + 2) ^ B * Real.exp (-(π / 4) * |u.im|)) *
          (200 * (|u.im| + 2) ^ (2 : ℝ)) :=
        mul_le_mul hΓ_bd hζ_bd (norm_nonneg _) (by positivity)
    _ = 200 * Real.exp (B ^ 2 + 2 * B + 5) *
          ((|u.im| + 2) ^ B * (|u.im| + 2) ^ (2 : ℝ)) * Real.exp (-(π / 4) * |u.im|) := by ring
    _ = 200 * Real.exp (B ^ 2 + 2 * B + 5) * (|u.im| + 2) ^ (B + 2) *
          Real.exp (-(π / 4) * |u.im|) := by rw [hprod]

/-- Decay bound for `ratKernel A w` whenever `A ≤ |w.im|`. -/
private lemma norm_ratKernel_tail_le {A : ℝ} (hA : 1 ≤ A) {w : ℂ} (hw : A ≤ |w.im|) :
    ‖ratKernel A w‖ ≤ 3 * (π / A) * Real.exp (-(π / A) * |w.im|) := by
  have hsplit : ((π / A : ℝ) : ℂ) * w =
      (((π / A) * w.re : ℝ) : ℂ) + (((π / A) * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [ratKernel_eq, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ π / A), hsplit]
  have hsh : Real.sinh ((π / A) * |w.im|) ≤
      ‖Complex.sin ((((π / A) * w.re : ℝ) : ℂ) + (((π / A) * w.im : ℝ) : ℂ) * I)‖ := by
    have := abs_sinh_le_norm_sin_add_mul_I ((π / A) * w.re) ((π / A) * w.im)
    rwa [abs_sinh_eq_sinh_abs, abs_mul, abs_of_pos (by positivity : 0 < π / A)] at this
  have hu1 : 1 ≤ (π / A) * |w.im| := by
    have hpi3 : 3 < π := Real.pi_gt_three
    have : (π / A) * A = π := div_mul_cancel₀ _ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ π / A)]
  have hsh_pos : 0 < Real.sinh ((π / A) * |w.im|) := Real.sinh_pos_iff.mpr (by linarith)
  have hinv := (inv_anti₀ hsh_pos hsh).trans (inv_sinh_le_three_exp_neg hu1)
  rw [div_eq_mul_inv]
  calc (π / A) * ‖Complex.sin _‖⁻¹ ≤ (π / A) * (3 * Real.exp (-((π / A) * |w.im|))) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 3 * (π / A) * Real.exp (-(π / A) * |w.im|) := by rw [neg_mul]; ring

/-- Exponential decay of `Λ(s + w) * expRatKernel A w` for large `|w.im|`. -/
private lemma norm_completedZeta_mul_expRatKernel_tail {s w : ℂ} {A B : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hre : |(s + w).re| ≤ B) (hbig : max (2 * |s.im| + 4) A ≤ |w.im|) :
    ‖completedRiemannZeta (s + w) * expRatKernel A w‖ ≤
      (600 * (π / A) * Real.exp (B ^ 2 + 2 * B + 5 + (π / 4) * |s.im|)) *
        (|w.im| + |s.im| + 2) ^ (B + 2) * Real.exp (-(π / A) * |w.im|) := by
  have h1 : 2 * |s.im| + 4 ≤ |w.im| := (le_max_left _ _).trans hbig
  have h2 : A ≤ |w.im| := (le_max_right _ _).trans hbig
  have hzim_ge : |w.im| - |s.im| ≤ |(s + w).im| := by
    have h := abs_sub_abs_le_abs_add w.im s.im
    rw [Complex.add_im, add_comm]
    linarith [neg_le_abs (|w.im| - |s.im|)]
  have hzim_ge2 : 2 ≤ |(s + w).im| := by linarith [abs_nonneg s.im]
  have hzim_le : |(s + w).im| + 2 ≤ |w.im| + |s.im| + 2 := by
    rw [Complex.add_im]; linarith [abs_add_le s.im w.im]
  have hΛ := norm_completedRiemannZeta_strip_le hB hre hzim_ge2
  have hpow : (|(s + w).im| + 2) ^ (B + 2) ≤ (|w.im| + |s.im| + 2) ^ (B + 2) :=
    Real.rpow_le_rpow (by positivity) hzim_le (by positivity)
  have hexp_Λ : Real.exp (-(π / 4) * |(s + w).im|) *
      ‖Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w)‖ ≤
      Real.exp ((π / 4) * |s.im|) := by
    rw [Complex.norm_exp]
    have hre_e : (-I * ((π / 4 : ℝ) : ℂ) * w).re = (π / 4) * w.im := by simp
    rw [hre_e, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [Real.pi_pos, hzim_ge, le_abs_self w.im]
  have hrat := norm_ratKernel_tail_le hA h2
  rw [norm_mul, expRatKernel_eq, norm_mul]
  calc ‖completedRiemannZeta (s + w)‖ *
        (‖ratKernel A w‖ * ‖Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w)‖)
      ≤ (200 * Real.exp (B ^ 2 + 2 * B + 5) * (|w.im| + |s.im| + 2) ^ (B + 2) *
          Real.exp (-(π / 4) * |(s + w).im|)) *
          ((3 * (π / A) * Real.exp (-(π / A) * |w.im|)) *
            ‖Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w)‖) := by
        refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right hrat (norm_nonneg _))
          (by positivity) (by positivity)
        exact hΛ.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.exp_pos _).le)
    _ = 600 * (π / A) * Real.exp (B ^ 2 + 2 * B + 5) * (|w.im| + |s.im| + 2) ^ (B + 2) *
          (Real.exp (-(π / 4) * |(s + w).im|) *
            ‖Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w)‖) *
          Real.exp (-(π / A) * |w.im|) := by ring
    _ ≤ 600 * (π / A) * Real.exp (B ^ 2 + 2 * B + 5) * (|w.im| + |s.im| + 2) ^ (B + 2) *
          Real.exp ((π / 4) * |s.im|) * Real.exp (-(π / A) * |w.im|) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hexp_Λ (by positivity)
    _ = (600 * (π / A) * Real.exp (B ^ 2 + 2 * B + 5 + (π / 4) * |s.im|)) *
          (|w.im| + |s.im| + 2) ^ (B + 2) * Real.exp (-(π / A) * |w.im|) := by
        have hexp_s : Real.exp (B ^ 2 + 2 * B + 5 + (π / 4) * |s.im|) =
            Real.exp (B ^ 2 + 2 * B + 5) * Real.exp ((π / 4) * |s.im|) := Real.exp_add _ _
        rw [hexp_s]; ring

private lemma integrable_completedZeta_mul_expRatKernel {s : ℂ} {A σ : ℝ}
    (hA : 1 ≤ A) (hσ0 : 0 < |σ|) (hσA : |σ| < A) (hs_re : s.re + σ ≠ 0 ∧ s.re + σ ≠ 1) :
    Integrable (fun v : ℝ ↦ completedRiemannZeta (s + ((σ : ℂ) + (v : ℂ) * I)) *
      expRatKernel A ((σ : ℂ) + (v : ℂ) * I)) volume := by
  have hmap : Continuous (fun v : ℝ ↦ (σ : ℂ) + (v : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun v : ℝ ↦ completedRiemannZeta (s + ((σ : ℂ) + (v : ℂ) * I)) *
      expRatKernel A ((σ : ℂ) + (v : ℂ) * I)) := by
    have hΛ : Continuous (fun v : ℝ ↦ completedRiemannZeta (s + ((σ : ℂ) + (v : ℂ) * I))) := by
      refine continuous_iff_continuousAt.mpr fun v ↦ ?_
      have hne0 : s + ((σ : ℂ) + (v : ℂ) * I) ≠ 0 := fun h ↦
        hs_re.1 (by simpa using congrArg Complex.re h)
      have hne1 : s + ((σ : ℂ) + (v : ℂ) * I) ≠ 1 := fun h ↦
        hs_re.2 (by simpa using congrArg Complex.re h)
      have hadd : Continuous (fun u : ℝ ↦ s + ((σ : ℂ) + (u : ℂ) * I)) :=
        continuous_const.add hmap
      exact ContinuousAt.comp (g := completedRiemannZeta)
        (f := fun u : ℝ ↦ s + ((σ : ℂ) + (u : ℂ) * I))
        (differentiableAt_completedZeta hne0 hne1).continuousAt hadd.continuousAt
    have hK : Continuous (fun v : ℝ ↦ expRatKernel A ((σ : ℂ) + (v : ℂ) * I)) := by
      have hsin_ne : ∀ v : ℝ,
          Complex.sin (((π / A : ℝ) : ℂ) * ((σ : ℂ) + (v : ℂ) * I)) ≠ 0 := by
        intro v h0
        have hsplit : ((π / A : ℝ) : ℂ) * ((σ : ℂ) + (v : ℂ) * I) =
            (((π / A) * σ : ℝ) : ℂ) + (((π / A) * v : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp
        have h1 := abs_sin_le_norm_sin_add_mul_I ((π / A) * σ) ((π / A) * v)
        rw [← hsplit, h0, norm_zero] at h1
        have hsin_pos : 0 < Real.sin ((π / A) * |σ|) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
            exact mul_lt_mul_of_pos_left hσA Real.pi_pos)
        have habs : |Real.sin ((π / A) * σ)| = Real.sin ((π / A) * |σ|) := by
          rcases le_or_gt 0 σ with h | h
          · rw [abs_of_nonneg h, abs_of_pos (by rwa [abs_of_nonneg h] at hsin_pos)]
          · have hneg : Real.sin ((π / A) * σ) < 0 := by
              rw [abs_of_neg h, mul_neg, Real.sin_neg] at hsin_pos; linarith
            rw [abs_of_neg hneg, abs_of_neg h, mul_neg, Real.sin_neg]
        linarith
      have heq : (fun v : ℝ ↦ expRatKernel A ((σ : ℂ) + (v : ℂ) * I)) =
          fun v : ℝ ↦ (((π / A : ℝ) : ℂ) /
            Complex.sin (((π / A : ℝ) : ℂ) * ((σ : ℂ) + (v : ℂ) * I))) *
            Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * ((σ : ℂ) + (v : ℂ) * I)) := by
        ext v; rw [expRatKernel_eq, ratKernel_eq]
      rw [heq]
      exact (continuous_const.div
        (Complex.continuous_sin.comp (continuous_const.mul hmap)) hsin_ne).mul
        (Complex.continuous_exp.comp (continuous_const.mul hmap))
    exact hΛ.mul hK
  set B : ℝ := |s.re + σ| + 1
  set V₀ : ℝ := max (2 * |s.im| + 4) A
  set n : ℕ := Nat.ceil (B + 2)
  have htail_dom : Integrable (fun v : ℝ ↦
      (|v| + (|s.im| + 2)) ^ n * Real.exp (-(π / A) * |v|)) volume :=
    integrable_add_abs_pow_mul_exp_neg (by positivity) (by positivity) n
  set C₁ : ℝ := 600 * (π / A) * Real.exp (B ^ 2 + 2 * B + 5 + (π / 4) * |s.im|)
  have hcomp : IntegrableOn (fun v : ℝ ↦ completedRiemannZeta (s + ((σ : ℂ) + (v : ℂ) * I)) *
      expRatKernel A ((σ : ℂ) + (v : ℂ) * I)) (Set.Icc (-V₀) V₀) volume :=
    hcont.continuousOn.integrableOn_Icc
  have htail_int : IntegrableOn (fun v : ℝ ↦ completedRiemannZeta (s + ((σ : ℂ) + (v : ℂ) * I)) *
      expRatKernel A ((σ : ℂ) + (v : ℂ) * I)) (Set.Icc (-V₀) V₀)ᶜ volume := by
    refine Integrable.mono' (htail_dom.const_mul C₁).integrableOn
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_Icc.isOpen_compl.measurableSet] with v hv
    have hv_big : V₀ ≤ |v| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hv
      rcases hv with h | h
      · rw [abs_of_neg (by linarith [le_max_right (2 * |s.im| + 4) A])]; linarith
      · rw [abs_of_pos (by linarith [le_max_right (2 * |s.im| + 4) A])]; linarith
    have hbd := norm_completedZeta_mul_expRatKernel_tail (s := s) (w := (σ : ℂ) + (v : ℂ) * I)
      (B := B) hA (by linarith [abs_nonneg (s.re + σ)])
      (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]; linarith)
      (by simpa [V₀] using hv_big)
    have hpow : (|v| + |s.im| + 2) ^ (B + 2) ≤ (|v| + (|s.im| + 2)) ^ n := by
      rw [← Real.rpow_natCast, add_assoc]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v, abs_nonneg s.im])
        (Nat.le_ceil _)
    have him : ((σ : ℂ) + (v : ℂ) * I).im = v := by simp
    rw [him] at hbd
    exact hbd.trans (by
      calc C₁ * (|v| + |s.im| + 2) ^ (B + 2) * Real.exp (-(π / A) * |v|)
          ≤ C₁ * (|v| + (|s.im| + 2)) ^ n * Real.exp (-(π / A) * |v|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
              (Real.exp_pos _).le
        _ = C₁ * ((|v| + (|s.im| + 2)) ^ n * Real.exp (-(π / A) * |v|)) := by ring)
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-V₀) V₀)]
  exact hcomp.union htail_int

/-- The residue-removed kernel `expRatKernel A w - w⁻¹` has a finite limit as `w → 0`. -/
private lemma exists_tendsto_expRatKernel_sub_inv {A : ℝ} (hA : 0 < A) :
    ∃ L : ℂ, Tendsto (fun w : ℂ ↦ expRatKernel A w - w⁻¹) (𝓝[≠] 0) (𝓝 L) := by
  set c : ℂ := ((π / A : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  set num : ℂ → ℂ := fun w ↦ c * Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w)
  set den : ℂ → ℂ := fun w ↦ Complex.sin (c * w)
  have hden0 : den 0 = 0 := by simp [den]
  have hnum0 : num 0 = c := by simp [num]
  have hden_entire : DifferentiableOn ℂ den Set.univ := fun u _ ↦
    ((Complex.differentiable_sin (c * u)).comp u
      ((differentiableAt_const c).mul differentiableAt_id)).differentiableWithinAt
  have hderiv_den : HasDerivAt den c 0 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.sin (c * w))
        (Complex.cos (c * 0) * (c * 1)) 0 :=
      (Complex.hasDerivAt_sin (c * 0)).comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul c)
    simpa [den] using h1
  have hq_diff : DifferentiableAt ℂ (dslope den 0) 0 :=
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hden_entire).differentiableAt
      Filter.univ_mem
  have hq_val : dslope den 0 0 = c := by rw [dslope_same, hderiv_den.deriv]
  have hnum_diff : DifferentiableAt ℂ num 0 :=
    differentiableAt_const c |>.mul
      ((differentiableAt_const (-I * ((π / 4 : ℝ) : ℂ)) |>.mul differentiableAt_id).cexp)
  have hnum_slope : Tendsto (fun w ↦ w⁻¹ * (num w - c)) (𝓝[≠] 0) (𝓝 (deriv num 0)) := by
    rw [← hnum0]
    refine (hasDerivAt_iff_tendsto_slope.mp hnum_diff.hasDerivAt).congr fun w ↦ ?_
    rw [slope_def_field, sub_zero, div_eq_inv_mul]
  have hden_slope : Tendsto (fun w ↦ w⁻¹ * (dslope den 0 w - c)) (𝓝[≠] 0)
      (𝓝 (deriv (dslope den 0) 0)) := by
    rw [← hq_val]
    refine (hasDerivAt_iff_tendsto_slope.mp hq_diff.hasDerivAt).congr fun w ↦ ?_
    rw [slope_def_field, sub_zero, div_eq_inv_mul]
  have hq_lim : Tendsto (dslope den 0) (𝓝[≠] 0) (𝓝 c) :=
    hq_val ▸ hq_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨(deriv num 0 - deriv (dslope den 0) 0) / c, ?_⟩
  have hcomb := (hnum_slope.sub hden_slope).div hq_lim hc_ne
  refine hcomb.congr' ?_
  have hev_ne : ∀ᶠ w in 𝓝[≠] 0, dslope den 0 w ≠ 0 :=
    (hq_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne (by rwa [hq_val])
  filter_upwards [self_mem_nhdsWithin, hev_ne] with w hw hqne
  have hdw : den w = w * dslope den 0 w := by
    have := sub_smul_dslope den 0 w
    rw [sub_zero, hden0, sub_zero, smul_eq_mul] at this
    exact this.symm
  rw [expRatKernel_eq, ratKernel_eq]
  change _ = (c / den w) * Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w) - w⁻¹
  rw [hdw]
  simp only [Pi.div_apply, num]
  field_simp [hw, hqne]
  ring

/-- Rectangle residue calculation for the smoothed contour shift on `[-σ₀, σ₀] × [-V, V]`. -/
private theorem smoothed_rect_residue {s : ℂ} {A σ₀ V : ℝ}
    (hs_lo : 1 / 2 ≤ s.re) (hs_im : 10 ≤ s.im)
    (hA : 6 ≤ A) (hσ₀_lo : max s.re (1 - s.re) < σ₀) (hσ₀_hi : σ₀ < A)
    (hV : max (2 * |s.im| + 4) A ≤ V) :
    (∫ x : ℝ in (-σ₀)..σ₀,
        completedRiemannZeta (s + ((x : ℂ) + (-V : ℂ) * I)) *
          expRatKernel A ((x : ℂ) + (-V : ℂ) * I)) -
      (∫ x : ℝ in (-σ₀)..σ₀,
        completedRiemannZeta (s + ((x : ℂ) + (V : ℂ) * I)) *
          expRatKernel A ((x : ℂ) + (V : ℂ) * I)) +
      I * (∫ v : ℝ in (-V)..V,
        completedRiemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) *
          expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)) -
      I * (∫ v : ℝ in (-V)..V,
        completedRiemannZeta (s + ((-σ₀ : ℂ) + (v : ℂ) * I)) *
          expRatKernel A ((-σ₀ : ℂ) + (v : ℂ) * I)) =
      2 * (π : ℂ) * I *
        (completedRiemannZeta s - expRatKernel A (-s) + expRatKernel A (1 - s)) := by
  have hA_pos : 0 < A := by linarith
  have hσ₀_pos : 0 < σ₀ := lt_of_le_of_lt (by linarith [le_max_left s.re (1 - s.re)]) hσ₀_lo
  have hs0 : s ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  obtain ⟨L₀, hL₀⟩ := exists_tendsto_expRatKernel_sub_inv hA_pos
  set K₀ : ℂ → ℂ := fun w ↦ if w = 0 then L₀ else expRatKernel A w - w⁻¹
  have hsin_ne_strip : ∀ w : ℂ, |w.re| < A → w ≠ 0 →
      Complex.sin (((π / A : ℝ) : ℂ) * w) ≠ 0 := by
    intro w hre hw0 h0
    have hsplit : ((π / A : ℝ) : ℂ) * w =
        (((π / A) * w.re : ℝ) : ℂ) + (((π / A) * w.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    have hnorm : ‖Complex.sin (((π / A : ℝ) : ℂ) * w)‖ ^ 2 = 0 := by
      rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [hsplit, sq_norm_sin_add_mul_I] at hnorm
    have hsh0 : Real.sinh ((π / A) * w.im) = 0 := by
      nlinarith [sq_nonneg (Real.sin ((π / A) * w.re)), sq_nonneg (Real.sinh ((π / A) * w.im))]
    have hsin0 : Real.sin ((π / A) * w.re) = 0 := by
      nlinarith [sq_nonneg (Real.sin ((π / A) * w.re)), sq_nonneg (Real.sinh ((π / A) * w.im))]
    have him0 : w.im = 0 :=
      (mul_eq_zero.mp (Real.sinh_eq_zero.mp hsh0)).resolve_left (by positivity)
    have hre0 : w.re = 0 := by
      by_contra hne
      have hpos : 0 < Real.sin ((π / A) * |w.re|) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hA_pos]
          exact mul_lt_mul_of_pos_left hre Real.pi_pos)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_neg hlt, mul_neg, Real.sin_neg, hsin0, neg_zero] at hpos
        exact lt_irrefl _ hpos
      · rw [abs_of_pos hgt, hsin0] at hpos
        exact lt_irrefl _ hpos
    exact hw0 (Complex.ext hre0 him0)
  have hK_diff : ∀ w : ℂ, |w.re| < A → w ≠ 0 → DifferentiableAt ℂ (expRatKernel A) w := by
    intro w hre hw0
    have heq : expRatKernel A = fun u : ℂ ↦
        (((π / A : ℝ) : ℂ) / Complex.sin (((π / A : ℝ) : ℂ) * u)) *
          Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * u) := by
      ext u; rw [expRatKernel_eq, ratKernel_eq]
    rw [heq]
    exact ((differentiableAt_const _).div
      ((Complex.differentiable_sin _).comp w
        (differentiableAt_const _ |>.mul differentiableAt_id))
      (hsin_ne_strip w hre hw0)).mul
      ((differentiableAt_const _ |>.mul differentiableAt_id).cexp)
  have hK₀_diff : ∀ w : ℂ, |w.re| < A → DifferentiableAt ℂ K₀ w := by
    intro w hre
    by_cases hw0 : w = 0
    · subst hw0
      have hdiff_on : DifferentiableOn ℂ K₀ (Metric.ball (0 : ℂ) A \ {0}) := by
        intro u ⟨hu_ball, hu0⟩
        have hu0' : u ≠ 0 := hu0
        have hu_re : |u.re| < A := by
          calc |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
            _ < A := by simpa [Metric.mem_ball, dist_zero_right] using hu_ball
        have hev : ∀ᶠ v in 𝓝 u, v ≠ 0 := isOpen_ne.mem_nhds hu0'
        have hd : DifferentiableAt ℂ (fun v ↦ expRatKernel A v - v⁻¹) u :=
          (hK_diff u hu_re hu0').sub (differentiableAt_id.inv hu0')
        exact (hd.congr_of_eventuallyEq
          (hev.mono fun v hv ↦ by simp [K₀, hv])).differentiableWithinAt
      have hcont0 : ContinuousAt K₀ 0 := by
        rw [← continuousWithinAt_compl_self, ContinuousWithinAt, show K₀ 0 = L₀ by simp [K₀]]
        exact hL₀.congr' (eventually_nhdsWithin_of_forall fun v hv ↦ by
          simp [K₀, Set.mem_compl_singleton_iff.mp hv])
      have hball : Metric.ball (0 : ℂ) A ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hA_pos
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball).mp
        ⟨hdiff_on, hcont0⟩).differentiableAt hball
    · have hev : ∀ᶠ v in 𝓝 w, v ≠ 0 := isOpen_ne.mem_nhds hw0
      exact ((hK_diff w hre hw0).sub (differentiableAt_id.inv hw0)).congr_of_eventuallyEq
        (hev.mono fun v hv ↦ by simp [K₀, hv])
  set F : ℂ → ℂ := fun w ↦ completedRiemannZeta (s + w) * expRatKernel A w
  have hV_pos : 0 < V := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hV)
  have hV_im : s.im < V := by
    have := (le_max_left _ _).trans hV
    rw [abs_of_pos (by linarith : 0 < s.im)] at this
    linarith
  set z : ℂ := (-σ₀ : ℂ) + (-V : ℂ) * I
  set w : ℂ := (σ₀ : ℂ) + (V : ℂ) * I
  have hzre : z.re = -σ₀ := by simp [z]
  have hzim : z.im = -V := by simp [z]
  have hwre : w.re = σ₀ := by simp [w]
  have hwim : w.im = V := by simp [w]
  have hsre_lt : s.re < σ₀ := lt_of_le_of_lt (le_max_left s.re (1 - s.re)) hσ₀_lo
  have h1sre_lt : 1 - s.re < σ₀ := lt_of_le_of_lt (le_max_right s.re (1 - s.re)) hσ₀_lo
  have hrect_re : ∀ u ∈ Complex.Rectangle z w, |u.re| < A := fun u hu ↦ by
    have h1 : u.re ∈ Set.Icc (-σ₀) σ₀ := by
      simpa [Complex.Rectangle, z, w, Set.uIcc_of_le (by linarith : -σ₀ ≤ σ₀)] using hu.1
    exact abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hp0 : (0 : ℂ) ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [z, w] <;> linarith
  have hp_ns : (-s) ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [z, w] <;> linarith
  have hp_1s : (1 - s) ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [z, w] <;> linarith
  set f₁ : ℂ → ℂ := fun u ↦ completedRiemannZeta₀ (s + u) * expRatKernel A u
  have hf₁_eq :
      (∫ x : ℝ in (-σ₀)..σ₀, f₁ ((x : ℂ) + (-V : ℂ) * I)) -
        (∫ x : ℝ in (-σ₀)..σ₀, f₁ ((x : ℂ) + (V : ℂ) * I)) +
        I * (∫ v : ℝ in (-V)..V, f₁ ((σ₀ : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ in (-V)..V, f₁ ((-σ₀ : ℂ) + (v : ℂ) * I)) =
        2 * (π : ℂ) * I * completedRiemannZeta₀ s := by
    have hres := integral_boundary_rect_eq_of_simple_pole (f := f₁) (z := z) (w := w)
      (p := 0) (r := completedRiemannZeta₀ s)
      (L := completedRiemannZeta₀ s * L₀ + deriv (fun u ↦ completedRiemannZeta₀ (s + u)) 0)
      hp0
      (fun u hu hu0 ↦ ((differentiable_completedZeta₀ (s + u)).comp u
        ((differentiableAt_const s).add differentiableAt_id)).mul
        (hK_diff u (hrect_re u hu) hu0))
      (by
        have hΛ₀_d : DifferentiableAt ℂ (fun u ↦ completedRiemannZeta₀ (s + u)) 0 :=
          (differentiable_completedZeta₀ (s + 0)).comp 0
            ((differentiableAt_const s).add differentiableAt_id)
        have hslope : Tendsto (fun u ↦ (completedRiemannZeta₀ (s + u) - completedRiemannZeta₀ s) *
            u⁻¹) (𝓝[≠] 0) (𝓝 (deriv (fun u ↦ completedRiemannZeta₀ (s + u)) 0)) := by
          refine (hasDerivAt_iff_tendsto_slope.mp hΛ₀_d.hasDerivAt).congr fun u ↦ ?_
          rw [slope_def_field, sub_zero, add_zero, div_eq_mul_inv]
        have hΛ₀_c : Tendsto (fun u ↦ completedRiemannZeta₀ (s + u)) (𝓝[≠] 0)
            (𝓝 (completedRiemannZeta₀ s)) := by
          simpa using hΛ₀_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hcomb := (hΛ₀_c.mul hL₀).add hslope
        refine hcomb.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
        simp only [f₁, sub_zero]; ring)
    simpa [hzre, hzim, hwre, hwim] using hres
  set f₂ : ℂ → ℂ := fun u ↦ -(u - (-s))⁻¹ * K₀ u
  have hf₂_eq :
      (∫ x : ℝ in (-σ₀)..σ₀, f₂ ((x : ℂ) + (-V : ℂ) * I)) -
        (∫ x : ℝ in (-σ₀)..σ₀, f₂ ((x : ℂ) + (V : ℂ) * I)) +
        I * (∫ v : ℝ in (-V)..V, f₂ ((σ₀ : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ in (-V)..V, f₂ ((-σ₀ : ℂ) + (v : ℂ) * I)) =
        2 * (π : ℂ) * I * (-K₀ (-s)) := by
    have hK₀_ns : DifferentiableAt ℂ K₀ (-s) :=
      hK₀_diff (-s) (by
        simp only [Complex.neg_re, abs_neg]
        have : |s.re| < σ₀ := abs_lt.mpr ⟨by linarith, hsre_lt⟩
        linarith)
    have hres := integral_boundary_rect_eq_of_simple_pole (f := f₂) (z := z) (w := w)
      (p := -s) (r := -K₀ (-s)) (L := -deriv K₀ (-s)) hp_ns
      (fun u hu hun ↦ ((differentiableAt_id.sub (differentiableAt_const (-s))).inv
        (sub_ne_zero.mpr hun)).neg.mul (hK₀_diff u (hrect_re u hu)))
      (by
        have hslope0 : Tendsto (fun u ↦ (u - (-s))⁻¹ * (K₀ u - K₀ (-s)))
            (𝓝[≠] (-s)) (𝓝 (deriv K₀ (-s))) := by
          refine (hasDerivAt_iff_tendsto_slope.mp hK₀_ns.hasDerivAt).congr fun u ↦ ?_
          rw [slope_def_field, div_eq_inv_mul]
        refine hslope0.neg.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
        simp only [f₂]; ring)
    simpa [hzre, hzim, hwre, hwim] using hres
  set f₃ : ℂ → ℂ := fun u ↦ (u - (1 - s))⁻¹ * K₀ u
  have hf₃_eq :
      (∫ x : ℝ in (-σ₀)..σ₀, f₃ ((x : ℂ) + (-V : ℂ) * I)) -
        (∫ x : ℝ in (-σ₀)..σ₀, f₃ ((x : ℂ) + (V : ℂ) * I)) +
        I * (∫ v : ℝ in (-V)..V, f₃ ((σ₀ : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ in (-V)..V, f₃ ((-σ₀ : ℂ) + (v : ℂ) * I)) =
        2 * (π : ℂ) * I * (K₀ (1 - s)) := by
    have hK₀_1s : DifferentiableAt ℂ K₀ (1 - s) :=
      hK₀_diff (1 - s) (by
        have : |(1 - s).re| < σ₀ := by
          simp only [Complex.sub_re, Complex.one_re]
          exact abs_lt.mpr ⟨by linarith, h1sre_lt⟩
        linarith)
    have hres := integral_boundary_rect_eq_of_simple_pole (f := f₃) (z := z) (w := w)
      (p := 1 - s) (r := K₀ (1 - s)) (L := deriv K₀ (1 - s)) hp_1s
      (fun u hu hun ↦ ((differentiableAt_id.sub (differentiableAt_const (1 - s))).inv
        (sub_ne_zero.mpr hun)).mul (hK₀_diff u (hrect_re u hu)))
      (by
        have hslope : Tendsto (fun u ↦ (u - (1 - s))⁻¹ * (K₀ u - K₀ (1 - s)))
            (𝓝[≠] (1 - s)) (𝓝 (deriv K₀ (1 - s))) := by
          refine (hasDerivAt_iff_tendsto_slope.mp hK₀_1s.hasDerivAt).congr fun u ↦ ?_
          rw [slope_def_field, div_eq_inv_mul]
        refine hslope.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
        simp only [f₃]; ring)
    simpa [hzre, hzim, hwre, hwim] using hres
  set f₄ : ℂ → ℂ := fun u ↦ (-(u - (-s))⁻¹ + (u - (1 - s))⁻¹) * u⁻¹
  have hinv0 := integral_boundary_rect_inv_sub hp0
  have hinv_ns := integral_boundary_rect_inv_sub hp_ns
  have hinv_1s := integral_boundary_rect_inv_sub hp_1s
  rw [hzre, hzim, hwre, hwim] at hinv0 hinv_ns hinv_1s
  have hfr_ne : ∀ {p : ℂ}, p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im →
      ∀ u ∈ frontier (Complex.Rectangle z w), u ≠ p := fun {p} hp u hu h ↦ by
    rw [← Complex.interior_rectangle
      (by simp [z, w]; linarith) (by simp [z, w]; linarith)] at hp
    exact disjoint_left.1 disjoint_interior_frontier hp (h ▸ hu)
  have hpt : ∀ u ∈ frontier (Complex.Rectangle z w),
      F u = f₁ u + f₂ u + f₃ u + f₄ u ∧
      f₄ u = (-s⁻¹) * (u - 0)⁻¹ + s⁻¹ * (u - (-s))⁻¹ +
        (1 - s)⁻¹ * (u - (1 - s))⁻¹ + (-(1 - s)⁻¹) * (u - 0)⁻¹ := by
    intro u hu
    have hu_ne : u ≠ 0 ∧ u ≠ -s ∧ u ≠ 1 - s :=
      ⟨hfr_ne hp0 u hu, hfr_ne hp_ns u hu, hfr_ne hp_1s u hu⟩
    have hK₀u : K₀ u = expRatKernel A u - u⁻¹ := by simp [K₀, hu_ne.1]
    constructor
    · simp only [F, f₁, f₂, f₃, f₄, hK₀u, completedRiemannZeta_eq]
      have h1 : 1 / (s + u) = (u - (-s))⁻¹ := by rw [one_div]; congr 1; ring
      have h2 : -(1 / (1 - (s + u))) = (u - (1 - s))⁻¹ := by
        rw [one_div, ← inv_neg]; congr 1; ring
      rw [h1, sub_eq_add_neg (completedRiemannZeta₀ (s + u) - (u - (-s))⁻¹), h2]
      ring
    · simp only [f₄, sub_zero]
      have h1 : u - (-s) ≠ 0 := sub_ne_zero.mpr hu_ne.2.1
      have h2 : u - (1 - s) ≠ 0 := sub_ne_zero.mpr hu_ne.2.2
      field_simp [hu_ne.1, h1, h2, hs0, h1s0]
      ring
  have hmem_h : ∀ (y₀ : ℝ), y₀ = -V ∨ y₀ = V → ∀ x ∈ Set.uIcc (-σ₀) σ₀,
      (x : ℂ) + (y₀ : ℂ) * I ∈ frontier (Complex.Rectangle z w) := by
    intro y₀ hy x hx
    rw [Set.uIcc_of_le (by linarith : -σ₀ ≤ σ₀)] at hx
    rw [Complex.frontier_rectangle]
    rcases hy with rfl | rfl
    · left; exact ⟨by simpa [z, w, Set.uIcc_of_le (by linarith : -σ₀ ≤ σ₀)] using hx,
        Or.inl (by simp [z])⟩
    · left; exact ⟨by simpa [z, w, Set.uIcc_of_le (by linarith : -σ₀ ≤ σ₀)] using hx,
        Or.inr (by simp [w])⟩
  have hmem_v : ∀ (x₀ : ℝ), x₀ = -σ₀ ∨ x₀ = σ₀ → ∀ v ∈ Set.uIcc (-V) V,
      (x₀ : ℂ) + (v : ℂ) * I ∈ frontier (Complex.Rectangle z w) := by
    intro x₀ hx v hv
    rw [Set.uIcc_of_le (by linarith : -V ≤ V)] at hv
    rw [Complex.frontier_rectangle]
    rcases hx with rfl | rfl
    · right; exact ⟨Or.inl (by simp [z]),
        by simpa [z, w, Set.uIcc_of_le (by linarith : -V ≤ V)] using hv⟩
    · right; exact ⟨Or.inr (by simp [w]),
        by simpa [z, w, Set.uIcc_of_le (by linarith : -V ≤ V)] using hv⟩
  have hcont_fr : ∀ g : ℂ → ℂ, ContinuousOn g (frontier (Complex.Rectangle z w)) →
      (∀ y₀ : ℝ, y₀ = -V ∨ y₀ = V →
        IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (y₀ : ℂ) * I)) volume (-σ₀) σ₀) ∧
      (∀ x₀ : ℝ, x₀ = -σ₀ ∨ x₀ = σ₀ →
        IntervalIntegrable (fun v : ℝ ↦ g ((x₀ : ℂ) + (v : ℂ) * I)) volume (-V) V) := by
    intro g hg
    exact ⟨fun y₀ hy ↦
      (hg.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        (hmem_h y₀ hy)).intervalIntegrable,
      fun x₀ hx ↦
      (hg.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        (hmem_v x₀ hx)).intervalIntegrable⟩
  have hfr_sub : frontier (Complex.Rectangle z w) ⊆ Complex.Rectangle z w :=
    frontier_subset_closure.trans (Complex.isClosed_rectangle z w).closure_eq.subset
  have hf₁_c : ContinuousOn f₁ (frontier (Complex.Rectangle z w)) := fun u hu ↦
    (((differentiable_completedZeta₀ (s + u)).comp u
      ((differentiableAt_const s).add differentiableAt_id)).mul
      (hK_diff u (hrect_re u (hfr_sub hu)) (hfr_ne hp0 u hu))).continuousAt.continuousWithinAt
  have hf₂_c : ContinuousOn f₂ (frontier (Complex.Rectangle z w)) := fun u hu ↦
    ((((differentiableAt_id.sub (differentiableAt_const (-s))).inv
      (sub_ne_zero.mpr (hfr_ne hp_ns u hu))).neg).mul
      (hK₀_diff u (hrect_re u (hfr_sub hu)))).continuousAt.continuousWithinAt
  have hf₃_c : ContinuousOn f₃ (frontier (Complex.Rectangle z w)) := fun u hu ↦
    (((differentiableAt_id.sub (differentiableAt_const (1 - s))).inv
      (sub_ne_zero.mpr (hfr_ne hp_1s u hu))).mul
      (hK₀_diff u (hrect_re u (hfr_sub hu)))).continuousAt.continuousWithinAt
  have hinv_c : ∀ {p : ℂ}, p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im →
      ContinuousOn (fun u : ℂ ↦ (u - p)⁻¹) (frontier (Complex.Rectangle z w)) :=
    fun {p} hp u hu ↦
    (((differentiableAt_id (𝕜 := ℂ)).sub (differentiableAt_const p)).inv
      (sub_ne_zero.mpr (hfr_ne hp u hu))).continuousAt.continuousWithinAt
  have hf₄_c : ContinuousOn f₄ (frontier (Complex.Rectangle z w)) := fun u hu ↦
    (((((differentiableAt_id (𝕜 := ℂ)).sub (differentiableAt_const (-s))).inv
      (sub_ne_zero.mpr (hfr_ne hp_ns u hu))).neg.add
      (((differentiableAt_id (𝕜 := ℂ)).sub (differentiableAt_const (1 - s))).inv
        (sub_ne_zero.mpr (hfr_ne hp_1s u hu)))).mul
      ((differentiableAt_id (𝕜 := ℂ)).inv (hfr_ne hp0 u hu))).continuousAt.continuousWithinAt
  have hsplit_h : ∀ (y₀ : ℝ) (hy : y₀ = -V ∨ y₀ = V),
      (∫ x : ℝ in (-σ₀)..σ₀, F ((x : ℂ) + (y₀ : ℂ) * I)) =
        (∫ x : ℝ in (-σ₀)..σ₀, f₁ ((x : ℂ) + (y₀ : ℂ) * I)) +
        (∫ x : ℝ in (-σ₀)..σ₀, f₂ ((x : ℂ) + (y₀ : ℂ) * I)) +
        (∫ x : ℝ in (-σ₀)..σ₀, f₃ ((x : ℂ) + (y₀ : ℂ) * I)) +
        (-s⁻¹) * (∫ x : ℝ in (-σ₀)..σ₀, ((x : ℂ) + (y₀ : ℂ) * I - 0)⁻¹) +
        s⁻¹ * (∫ x : ℝ in (-σ₀)..σ₀, ((x : ℂ) + (y₀ : ℂ) * I - (-s))⁻¹) +
        (1 - s)⁻¹ * (∫ x : ℝ in (-σ₀)..σ₀, ((x : ℂ) + (y₀ : ℂ) * I - (1 - s))⁻¹) +
        (-(1 - s)⁻¹) * (∫ x : ℝ in (-σ₀)..σ₀, ((x : ℂ) + (y₀ : ℂ) * I - 0)⁻¹) := by
    intro y₀ hy
    have hi1 := (hcont_fr f₁ hf₁_c).1 y₀ hy
    have hi2 := (hcont_fr f₂ hf₂_c).1 y₀ hy
    have hi3 := (hcont_fr f₃ hf₃_c).1 y₀ hy
    have hi4 := (hcont_fr f₄ hf₄_c).1 y₀ hy
    have h0i := (hcont_fr _ (hinv_c hp0)).1 y₀ hy
    have hnsi := (hcont_fr _ (hinv_c hp_ns)).1 y₀ hy
    have h1si := (hcont_fr _ (hinv_c hp_1s)).1 y₀ hy
    have hF : (∫ x : ℝ in (-σ₀)..σ₀, F ((x : ℂ) + (y₀ : ℂ) * I)) =
        (∫ x : ℝ in (-σ₀)..σ₀, f₁ ((x : ℂ) + (y₀ : ℂ) * I)) +
        (∫ x : ℝ in (-σ₀)..σ₀, f₂ ((x : ℂ) + (y₀ : ℂ) * I)) +
        (∫ x : ℝ in (-σ₀)..σ₀, f₃ ((x : ℂ) + (y₀ : ℂ) * I)) +
        (∫ x : ℝ in (-σ₀)..σ₀, f₄ ((x : ℂ) + (y₀ : ℂ) * I)) := by
      rw [intervalIntegral.integral_congr fun x hx ↦ (hpt _ (hmem_h y₀ hy x hx)).1,
        intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
        intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2]
    have h4 : (∫ x : ℝ in (-σ₀)..σ₀, f₄ ((x : ℂ) + (y₀ : ℂ) * I)) =
        (-s⁻¹) * (∫ x : ℝ in (-σ₀)..σ₀, ((x : ℂ) + (y₀ : ℂ) * I - 0)⁻¹) +
        s⁻¹ * (∫ x : ℝ in (-σ₀)..σ₀, ((x : ℂ) + (y₀ : ℂ) * I - (-s))⁻¹) +
        (1 - s)⁻¹ * (∫ x : ℝ in (-σ₀)..σ₀, ((x : ℂ) + (y₀ : ℂ) * I - (1 - s))⁻¹) +
        (-(1 - s)⁻¹) * (∫ x : ℝ in (-σ₀)..σ₀, ((x : ℂ) + (y₀ : ℂ) * I - 0)⁻¹) := by
      rw [intervalIntegral.integral_congr fun x hx ↦ (hpt _ (hmem_h y₀ hy x hx)).2,
        intervalIntegral.integral_add (((h0i.const_mul _).add (hnsi.const_mul _)).add
          (h1si.const_mul _)) (h0i.const_mul _),
        intervalIntegral.integral_add ((h0i.const_mul _).add (hnsi.const_mul _))
          (h1si.const_mul _),
        intervalIntegral.integral_add (h0i.const_mul _) (hnsi.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hF, h4]; ring
  have hsplit_v : ∀ (x₀ : ℝ) (hx : x₀ = -σ₀ ∨ x₀ = σ₀),
      (∫ v : ℝ in (-V)..V, F ((x₀ : ℂ) + (v : ℂ) * I)) =
        (∫ v : ℝ in (-V)..V, f₁ ((x₀ : ℂ) + (v : ℂ) * I)) +
        (∫ v : ℝ in (-V)..V, f₂ ((x₀ : ℂ) + (v : ℂ) * I)) +
        (∫ v : ℝ in (-V)..V, f₃ ((x₀ : ℂ) + (v : ℂ) * I)) +
        (-s⁻¹) * (∫ v : ℝ in (-V)..V, ((x₀ : ℂ) + (v : ℂ) * I - 0)⁻¹) +
        s⁻¹ * (∫ v : ℝ in (-V)..V, ((x₀ : ℂ) + (v : ℂ) * I - (-s))⁻¹) +
        (1 - s)⁻¹ * (∫ v : ℝ in (-V)..V, ((x₀ : ℂ) + (v : ℂ) * I - (1 - s))⁻¹) +
        (-(1 - s)⁻¹) * (∫ v : ℝ in (-V)..V, ((x₀ : ℂ) + (v : ℂ) * I - 0)⁻¹) := by
    intro x₀ hx
    have hi1 := (hcont_fr f₁ hf₁_c).2 x₀ hx
    have hi2 := (hcont_fr f₂ hf₂_c).2 x₀ hx
    have hi3 := (hcont_fr f₃ hf₃_c).2 x₀ hx
    have hi4 := (hcont_fr f₄ hf₄_c).2 x₀ hx
    have h0i := (hcont_fr _ (hinv_c hp0)).2 x₀ hx
    have hnsi := (hcont_fr _ (hinv_c hp_ns)).2 x₀ hx
    have h1si := (hcont_fr _ (hinv_c hp_1s)).2 x₀ hx
    have hF : (∫ v : ℝ in (-V)..V, F ((x₀ : ℂ) + (v : ℂ) * I)) =
        (∫ v : ℝ in (-V)..V, f₁ ((x₀ : ℂ) + (v : ℂ) * I)) +
        (∫ v : ℝ in (-V)..V, f₂ ((x₀ : ℂ) + (v : ℂ) * I)) +
        (∫ v : ℝ in (-V)..V, f₃ ((x₀ : ℂ) + (v : ℂ) * I)) +
        (∫ v : ℝ in (-V)..V, f₄ ((x₀ : ℂ) + (v : ℂ) * I)) := by
      rw [intervalIntegral.integral_congr fun v hv ↦ (hpt _ (hmem_v x₀ hx v hv)).1,
        intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
        intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2]
    have h4 : (∫ v : ℝ in (-V)..V, f₄ ((x₀ : ℂ) + (v : ℂ) * I)) =
        (-s⁻¹) * (∫ v : ℝ in (-V)..V, ((x₀ : ℂ) + (v : ℂ) * I - 0)⁻¹) +
        s⁻¹ * (∫ v : ℝ in (-V)..V, ((x₀ : ℂ) + (v : ℂ) * I - (-s))⁻¹) +
        (1 - s)⁻¹ * (∫ v : ℝ in (-V)..V, ((x₀ : ℂ) + (v : ℂ) * I - (1 - s))⁻¹) +
        (-(1 - s)⁻¹) * (∫ v : ℝ in (-V)..V, ((x₀ : ℂ) + (v : ℂ) * I - 0)⁻¹) := by
      rw [intervalIntegral.integral_congr fun v hv ↦ (hpt _ (hmem_v x₀ hx v hv)).2,
        intervalIntegral.integral_add (((h0i.const_mul _).add (hnsi.const_mul _)).add
          (h1si.const_mul _)) (h0i.const_mul _),
        intervalIntegral.integral_add ((h0i.const_mul _).add (hnsi.const_mul _))
          (h1si.const_mul _),
        intervalIntegral.integral_add (h0i.const_mul _) (hnsi.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hF, h4]; ring
  have hsh_neg := hsplit_h (-V) (Or.inl rfl)
  have hsv_neg := hsplit_v (-σ₀) (Or.inl rfl)
  simp only [Complex.ofReal_neg] at hsh_neg hsv_neg hinv0 hinv_ns hinv_1s
  change (∫ x : ℝ in (-σ₀)..σ₀, F ((x : ℂ) + -(V : ℂ) * I)) -
      (∫ x : ℝ in (-σ₀)..σ₀, F ((x : ℂ) + (V : ℂ) * I)) +
      I * (∫ v : ℝ in (-V)..V, F ((σ₀ : ℂ) + (v : ℂ) * I)) -
      I * (∫ v : ℝ in (-V)..V, F (-(σ₀ : ℂ) + (v : ℂ) * I)) = _
  rw [hsh_neg, hsplit_h V (Or.inr rfl), hsplit_v σ₀ (Or.inr rfl), hsv_neg]
  have hK₀_ns_eq : K₀ (-s) = expRatKernel A (-s) - (-s)⁻¹ := by simp [K₀, hs0]
  have hK₀_1s_eq : K₀ (1 - s) = expRatKernel A (1 - s) - (1 - s)⁻¹ := by simp [K₀, h1s0]
  have hres_sum : completedRiemannZeta₀ s + (-K₀ (-s)) + K₀ (1 - s) =
      completedRiemannZeta s - expRatKernel A (-s) + expRatKernel A (1 - s) := by
    rw [hK₀_ns_eq, hK₀_1s_eq, completedRiemannZeta_eq, inv_neg, one_div, one_div]
    ring
  linear_combination hf₁_eq + hf₂_eq + hf₃_eq + (-s⁻¹) * hinv0 + s⁻¹ * hinv_ns +
    (1 - s)⁻¹ * hinv_1s + (-(1 - s)⁻¹) * hinv0 + (2 * (π : ℂ) * I) * hres_sum

/-- Horizontal rectangle edges vanish as `V → ∞` in the smoothed contour shift. -/
private theorem smoothed_horiz_tendsto_zero {s : ℂ} {A σ₀ sgn : ℝ}
    (hs_lo : 1 / 2 ≤ s.re) (hA : 6 ≤ A) (hσ₀_pos : 0 < σ₀) (hsgn : |sgn| = 1) :
    Tendsto (fun V : ℝ ↦ ∫ x : ℝ in (-σ₀)..σ₀,
        completedRiemannZeta (s + ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)) *
          expRatKernel A ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
  have hA_pos : 0 < A := by linarith
  set B : ℝ := s.re + σ₀ + 1
  set n : ℕ := Nat.ceil (B + 2)
  set C : ℝ := 2 * σ₀ * (600 * (π / A) * Real.exp (B ^ 2 + 2 * B + 5 + (π / 4) * |s.im|))
  have hlim0 : Tendsto (fun V : ℝ ↦ C * (V + |s.im| + 2) ^ n * Real.exp (-(π / A) * V))
      atTop (𝓝 0) := by
    have hrate : 0 < π / A := by positivity
    have h1 : Tendsto (fun V : ℝ ↦ ((π / A) * (V + (|s.im| + 2))) ^ n *
        Real.exp (-((π / A) * (V + (|s.im| + 2))))) atTop (𝓝 0) := by
      have hbase : Tendsto (fun u : ℝ ↦ u ^ n * Real.exp (-u)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
      exact hbase.comp
        ((tendsto_id.atTop_add (tendsto_const_nhds (x := |s.im| + 2))).const_mul_atTop hrate)
    have hscale := h1.const_mul (C * (A / π) ^ n * Real.exp ((π / A) * (|s.im| + 2)))
    rw [mul_zero] at hscale
    refine hscale.congr fun V ↦ ?_
    have hcancel : (A / π) ^ n * (π / A) ^ n = 1 := by
      rw [← mul_pow]; field_simp [Real.pi_pos.ne', hA_pos.ne']; simp
    have hexp : Real.exp ((π / A) * (|s.im| + 2)) *
        Real.exp (-((π / A) * (V + (|s.im| + 2)))) = Real.exp (-(π / A) * V) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_pow, ← add_assoc V |s.im| 2]
    calc C * (A / π) ^ n * Real.exp ((π / A) * (|s.im| + 2)) *
          ((π / A) ^ n * (V + |s.im| + 2) ^ n * Real.exp (-((π / A) * (V + |s.im| + 2))))
        = C * ((A / π) ^ n * (π / A) ^ n) * (V + |s.im| + 2) ^ n *
          (Real.exp ((π / A) * (|s.im| + 2)) * Real.exp (-((π / A) * (V + (|s.im| + 2))))) := by
          rw [add_assoc V |s.im| 2]; ring
      _ = C * (V + |s.im| + 2) ^ n * Real.exp (-(π / A) * V) := by
          rw [hcancel, hexp, mul_one]
  refine squeeze_zero_norm' ?_ hlim0
  filter_upwards [eventually_ge_atTop (max (2 * |s.im| + 4) A)] with V hV
  have hV_pos : 0 < V := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hV)
  have hbd : ∀ x ∈ Set.uIoc (-σ₀) σ₀,
      ‖completedRiemannZeta (s + ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)) *
          expRatKernel A ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)‖ ≤
        (600 * (π / A) * Real.exp (B ^ 2 + 2 * B + 5 + (π / 4) * |s.im|)) *
          (V + |s.im| + 2) ^ n * Real.exp (-(π / A) * V) := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith : -σ₀ ≤ σ₀)] at hx
    have him_abs : |((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I).im| = V := by
      simp [abs_mul, hsgn, abs_of_pos hV_pos]
    have hre_le : |(s + ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)).re| ≤ B := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, B]
      exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 := norm_completedZeta_mul_expRatKernel_tail (s := s)
      (w := (x : ℂ) + ((sgn * V : ℝ) : ℂ) * I) (A := A) (B := B) (by linarith)
      (by linarith) hre_le (by rwa [him_abs])
    rw [him_abs] at h1
    have hpow : (V + |s.im| + 2) ^ (B + 2) ≤ (V + |s.im| + 2) ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) (Nat.le_ceil _)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.exp_pos _).le)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [show σ₀ - -σ₀ = 2 * σ₀ by ring, abs_of_pos (by positivity : 0 < 2 * σ₀)] at hnorm
  calc _ ≤ _ := hnorm
    _ = C * (V + |s.im| + 2) ^ n * Real.exp (-(π / A) * V) := by simp only [C]; ring

/-- Exact smoothed approximate functional equation contour shift:
for `1/2 ≤ s.re`, `10 ≤ s.im`, `6 ≤ A`, and `max s.re (1 - s.re) < σ₀ < A`,
`Λ(s)` equals the sum of the right vertical integral for `s`, the conjugate right vertical integral
for `1 - conj s`, and the two tiny polar terms `K_A(-s) - K_A(1 - s)`. -/
theorem completedRiemannZeta_eq_smoothed_integral {s : ℂ} {A σ₀ : ℝ}
    (hs_lo : 1 / 2 ≤ s.re) (hs_im : 10 ≤ s.im)
    (hA : 6 ≤ A) (hσ₀_lo : max s.re (1 - s.re) < σ₀) (hσ₀_hi : σ₀ < A) :
    completedRiemannZeta s =
      ((2 * π : ℝ) : ℂ)⁻¹ *
        (∫ v : ℝ, completedRiemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) *
          expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)) +
      conj (((2 * π : ℝ) : ℂ)⁻¹ *
        (∫ v : ℝ, completedRiemannZeta ((1 - conj s) + ((σ₀ : ℂ) + (v : ℂ) * I)) *
          expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I))) +
      expRatKernel A (-s) - expRatKernel A (1 - s) := by
  have hsre_lt : s.re < σ₀ := lt_of_le_of_lt (le_max_left s.re (1 - s.re)) hσ₀_lo
  have hσ₀_pos : 0 < σ₀ := by linarith
  have hint_pos : Integrable (fun v : ℝ ↦
      completedRiemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) *
        expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)) volume :=
    integrable_completedZeta_mul_expRatKernel (by linarith) (by rwa [abs_of_pos hσ₀_pos])
      (by rwa [abs_of_pos hσ₀_pos]) ⟨by linarith, by linarith⟩
  have hint_neg : Integrable (fun v : ℝ ↦
      completedRiemannZeta (s + (-(σ₀ : ℂ) + (v : ℂ) * I)) *
        expRatKernel A (-(σ₀ : ℂ) + (v : ℂ) * I)) volume := by
    simpa only [Complex.ofReal_neg] using
      integrable_completedZeta_mul_expRatKernel (s := s) (A := A) (σ := -σ₀)
        (by linarith) (by rw [abs_neg, abs_of_pos hσ₀_pos]; exact hσ₀_pos)
        (by rw [abs_neg, abs_of_pos hσ₀_pos]; exact hσ₀_hi) ⟨by linarith, by linarith⟩
  set I_pos : ℂ := ∫ v : ℝ, completedRiemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) *
    expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)
  set I_neg : ℂ := ∫ v : ℝ, completedRiemannZeta (s + (-(σ₀ : ℂ) + (v : ℂ) * I)) *
    expRatKernel A (-(σ₀ : ℂ) + (v : ℂ) * I)
  set I_conj : ℂ := ∫ v : ℝ, completedRiemannZeta ((1 - conj s) + ((σ₀ : ℂ) + (v : ℂ) * I)) *
    expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)
  have hlim_lhs : Tendsto (fun V : ℝ ↦
      (∫ x : ℝ in (-σ₀)..σ₀,
          completedRiemannZeta (s + ((x : ℂ) + -(V : ℂ) * I)) *
            expRatKernel A ((x : ℂ) + -(V : ℂ) * I)) -
        (∫ x : ℝ in (-σ₀)..σ₀,
          completedRiemannZeta (s + ((x : ℂ) + (V : ℂ) * I)) *
            expRatKernel A ((x : ℂ) + (V : ℂ) * I)) +
        I * (∫ v : ℝ in (-V)..V,
          completedRiemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) *
            expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ in (-V)..V,
          completedRiemannZeta (s + (-(σ₀ : ℂ) + (v : ℂ) * I)) *
            expRatKernel A (-(σ₀ : ℂ) + (v : ℂ) * I)))
      atTop (𝓝 (I * I_pos - I * I_neg)) := by
    have h1 := smoothed_horiz_tendsto_zero (s := s) (A := A) (σ₀ := σ₀) (sgn := -1)
      hs_lo hA hσ₀_pos (by norm_num)
    have h2 := smoothed_horiz_tendsto_zero (s := s) (A := A) (σ₀ := σ₀) (sgn := 1)
      hs_lo hA hσ₀_pos (by norm_num)
    have h3 : Tendsto (fun V : ℝ ↦ ∫ v : ℝ in (-V)..V,
        completedRiemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) *
          expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)) atTop (𝓝 I_pos) :=
      intervalIntegral_tendsto_integral hint_pos tendsto_neg_atTop_atBot tendsto_id
    have h4 : Tendsto (fun V : ℝ ↦ ∫ v : ℝ in (-V)..V,
        completedRiemannZeta (s + (-(σ₀ : ℂ) + (v : ℂ) * I)) *
          expRatKernel A (-(σ₀ : ℂ) + (v : ℂ) * I)) atTop (𝓝 I_neg) :=
      intervalIntegral_tendsto_integral hint_neg tendsto_neg_atTop_atBot tendsto_id
    have h1' : Tendsto (fun V : ℝ ↦ ∫ x : ℝ in (-σ₀)..σ₀,
        completedRiemannZeta (s + ((x : ℂ) + -(V : ℂ) * I)) *
          expRatKernel A ((x : ℂ) + -(V : ℂ) * I)) atTop (𝓝 0) := by
      simpa only [neg_one_mul, Complex.ofReal_neg] using h1
    have h2' : Tendsto (fun V : ℝ ↦ ∫ x : ℝ in (-σ₀)..σ₀,
        completedRiemannZeta (s + ((x : ℂ) + (V : ℂ) * I)) *
          expRatKernel A ((x : ℂ) + (V : ℂ) * I)) atTop (𝓝 0) := by
      simpa only [one_mul] using h2
    have hcomb := ((h1'.sub h2').add (h3.const_mul I)).sub (h4.const_mul I)
    simpa only [sub_self, zero_add] using hcomb
  have hlim_rhs : Tendsto (fun V : ℝ ↦
      (∫ x : ℝ in (-σ₀)..σ₀,
          completedRiemannZeta (s + ((x : ℂ) + -(V : ℂ) * I)) *
            expRatKernel A ((x : ℂ) + -(V : ℂ) * I)) -
        (∫ x : ℝ in (-σ₀)..σ₀,
          completedRiemannZeta (s + ((x : ℂ) + (V : ℂ) * I)) *
            expRatKernel A ((x : ℂ) + (V : ℂ) * I)) +
        I * (∫ v : ℝ in (-V)..V,
          completedRiemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) *
            expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ in (-V)..V,
          completedRiemannZeta (s + (-(σ₀ : ℂ) + (v : ℂ) * I)) *
            expRatKernel A (-(σ₀ : ℂ) + (v : ℂ) * I)))
      atTop (𝓝 (2 * (π : ℂ) * I *
        (completedRiemannZeta s - expRatKernel A (-s) + expRatKernel A (1 - s)))) :=
    tendsto_const_nhds.congr'
      (eventually_ge_atTop (max (2 * |s.im| + 4) A) |>.mono fun V hV ↦
        (smoothed_rect_residue hs_lo hs_im hA hσ₀_lo hσ₀_hi hV).symm)
  have heq : I * I_pos - I * I_neg =
      2 * (π : ℂ) * I *
        (completedRiemannZeta s - expRatKernel A (-s) + expRatKernel A (1 - s)) :=
    tendsto_nhds_unique hlim_lhs hlim_rhs
  have hleft_eq : -I_neg = conj I_conj := by
    simp only [I_neg, I_conj]
    rw [← MeasureTheory.integral_neg, ← integral_conj]
    congr 1; ext v
    set u : ℂ := (σ₀ : ℂ) + (v : ℂ) * I
    have hneg_conj : (-σ₀ : ℂ) + (v : ℂ) * I = -conj u := by
      apply Complex.ext <;> simp [u]
    have h1su : 1 - (s + (-conj u)) = conj ((1 - conj s) + u) := by
      simp only [map_add, map_sub, map_one, Complex.conj_conj]; ring
    have hne0 : (1 - conj s) + u ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.conj_re, u,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at this
      linarith [lt_of_le_of_lt (le_max_right s.re (1 - s.re)) hσ₀_lo]
    have hne1 : (1 - conj s) + u ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.conj_re, u,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, add_zero] at this
      linarith [lt_of_le_of_lt (le_max_left s.re (1 - s.re)) hσ₀_lo]
    simp only [hneg_conj, expRatKernel_neg_conj, map_mul]
    rw [← completedRiemannZeta_one_sub (s + -conj u), h1su, completedRiemannZeta_conj hne0 hne1]
    ring
  have h2 : (2 * (π : ℂ)) *
      (completedRiemannZeta s - expRatKernel A (-s) + expRatKernel A (1 - s)) =
      I_pos + conj I_conj := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination -heq + I * hleft_eq
  have h2p : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hdiv : completedRiemannZeta s - expRatKernel A (-s) + expRatKernel A (1 - s) =
      ((2 * π : ℝ) : ℂ)⁻¹ * I_pos + conj (((2 * π : ℝ) : ℂ)⁻¹ * I_conj) := by
    rw [map_mul, map_inv₀, Complex.conj_ofReal]
    apply mul_left_cancel₀ h2p
    calc ((2 * π : ℝ) : ℂ) *
          (completedRiemannZeta s - expRatKernel A (-s) + expRatKernel A (1 - s))
        = (2 * (π : ℂ)) *
            (completedRiemannZeta s - expRatKernel A (-s) + expRatKernel A (1 - s)) := by
          push_cast; ring
      _ = I_pos + conj I_conj := h2
      _ = ((2 * π : ℝ) : ℂ) *
            (((2 * π : ℝ) : ℂ)⁻¹ * I_pos + ((2 * π : ℝ) : ℂ)⁻¹ * conj I_conj) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h2p, one_mul, one_mul]
  change completedRiemannZeta s =
    ((2 * π : ℝ) : ℂ)⁻¹ * I_pos + conj (((2 * π : ℝ) : ℂ)⁻¹ * I_conj) +
      expRatKernel A (-s) - expRatKernel A (1 - s)
  linear_combination hdiv

/-- Exact smoothed AFE formula on the critical line `s = 1/2 + i t`:
`hardyZ t` is twice the real part of the normalized right vertical integral minus a tiny
polar correction. -/
theorem hardyZ_eq_two_re_smoothed_integral {t A σ₀ : ℝ}
    (ht : 10 ≤ t) (hA : 6 ≤ A) (hσ₀_lo : 1 / 2 < σ₀) (hσ₀_hi : σ₀ < A) :
    hardyZ t =
      2 * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) *
        (((2 * π : ℝ) : ℂ)⁻¹ *
          ∫ v : ℝ, (Gammaℝ (((1 / 2 : ℂ) + (t : ℂ) * I) + ((σ₀ : ℂ) + (v : ℂ) * I)) /
            Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
            riemannZeta (((1 / 2 : ℂ) + (t : ℂ) * I) + ((σ₀ : ℂ) + (v : ℂ) * I)) *
            expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I))).re -
      2 * (expRatKernel A ((1 / 2 : ℂ) - (t : ℂ) * I)).re /
        (π ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  set c : ℝ := π ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖
  have hc_pos : 0 < c := by
    have hne : Complex.Gamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp)
    exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (norm_pos_iff.mpr hne)
  have h1s_eq : 1 - conj s = s := by apply Complex.ext <;> simp [s]; norm_num
  have h1s_sub : 1 - s = (1 / 2 : ℂ) - (t : ℂ) * I := by
    apply Complex.ext <;> simp [s]; norm_num
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hsm := completedRiemannZeta_eq_smoothed_integral (s := s) (A := A) (σ₀ := σ₀)
    (by linarith [hs_re]) (by linarith [hs_im]) hA
    (by rw [hs_re, max_lt_iff]; exact ⟨hσ₀_lo, by linarith⟩) hσ₀_hi
  rw [h1s_eq] at hsm
  have hpoles : expRatKernel A (-s) - expRatKernel A (1 - s) =
      -((2 * (expRatKernel A (1 - s)).re : ℝ) : ℂ) := by
    have hns : -s = -conj (1 - s) := by apply Complex.ext <;> simp [s]; norm_num
    rw [hns, expRatKernel_neg_conj]
    have hadd : expRatKernel A (1 - s) + conj (expRatKernel A (1 - s)) =
        ((2 * (expRatKernel A (1 - s)).re : ℝ) : ℂ) := by
      rw [Complex.add_conj]
    linear_combination -hadd
  have hΓs : Gammaℝ s = (c : ℂ) * Complex.exp (I * (riemannSiegelTheta t : ℂ)) :=
    Gammaℝ_half_add_im_eq t
  have hΓs_ne : Gammaℝ s ≠ 0 := by
    rw [hΓs]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne') (Complex.exp_ne_zero _)
  have hint_rew : ∫ v : ℝ, completedRiemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) *
      expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I) =
      (c : ℂ) * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) *
        ∫ v : ℝ, (Gammaℝ (s + ((σ₀ : ℂ) + (v : ℂ) * I)) / Gammaℝ s) *
          riemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) *
          expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    congr 1; ext v
    have hne0 : s + ((σ₀ : ℂ) + (v : ℂ) * I) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp [s] at this; linarith
    have hΓv_ne : Gammaℝ (s + ((σ₀ : ℂ) + (v : ℂ) * I)) ≠ 0 := by
      rw [Gammaℝ_def]
      exact mul_ne_zero
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
        (Complex.Gamma_ne_zero_of_re_pos (by simp [s]; linarith))
    have hΛv : completedRiemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) =
        Gammaℝ (s + ((σ₀ : ℂ) + (v : ℂ) * I)) * riemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) := by
      rw [riemannZeta_def_of_ne_zero hne0, mul_div_cancel₀ _ hΓv_ne]
    rw [hΛv, ← mul_assoc, ← hΓs]
    field_simp [hΓs_ne]
  set I_sm : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
    ∫ v : ℝ, completedRiemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) *
      expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)
  have hre_sm := congrArg Complex.re hsm
  rw [completedRiemannZeta_half_add_im_eq_hardyZ t, show (c : ℂ) * (hardyZ t : ℂ) =
      ((c * hardyZ t : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re] at hre_sm
  have hrhs_eq : I_sm + conj I_sm + expRatKernel A (-s) - expRatKernel A (1 - s) =
      ((2 * I_sm.re : ℝ) : ℂ) + (-((2 * (expRatKernel A (1 - s)).re : ℝ) : ℂ)) := by
    have h1 : I_sm + conj I_sm = ((2 * I_sm.re : ℝ) : ℂ) := by
      rw [Complex.add_conj]
    linear_combination h1 + hpoles
  change c * hardyZ t = (I_sm + conj I_sm + expRatKernel A (-s) - expRatKernel A (1 - s)).re
    at hre_sm
  rw [hrhs_eq, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_re] at hre_sm
  have hre_I : 2 * I_sm.re =
      c * (2 * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) *
        (((2 * π : ℝ) : ℂ)⁻¹ *
          ∫ v : ℝ, (Gammaℝ (s + ((σ₀ : ℂ) + (v : ℂ) * I)) / Gammaℝ s) *
            riemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) *
            expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I))).re) := by
    have hmul : I_sm = (c : ℂ) * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) *
        (((2 * π : ℝ) : ℂ)⁻¹ *
          ∫ v : ℝ, (Gammaℝ (s + ((σ₀ : ℂ) + (v : ℂ) * I)) / Gammaℝ s) *
            riemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) *
            expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I))) := by
      simp only [I_sm, hint_rew]; ring
    rw [hmul, Complex.re_ofReal_mul]; ring
  rw [hre_I, h1s_sub] at hre_sm
  have hdiv : hardyZ t = (c * hardyZ t) / c := (mul_div_cancel_left₀ _ hc_pos.ne').symm
  rw [hdiv, hre_sm]
  field_simp [hc_pos.ne']
  ring

/-- Term-by-term Dirichlet-series expansion of the smoothed AFE vertical integral whenever
`1 < z.re + σ₀`, `0 < σ₀ < A`, and `1 ≤ A`:
`∫_ℝ Gammaℝ(z + σ₀ + i v) * ζ(z + σ₀ + i v) * expRatKernel A (σ₀ + i v) dv =
 ∑' n : ℕ, ∫_ℝ Gammaℝ(z + σ₀ + i v) * (n + 1)^{-(z + σ₀ + i v)} * expRatKernel A (σ₀ + i v) dv`. -/
theorem integral_Gammaℝ_mul_zeta_mul_expRatKernel_eq_tsum {z : ℂ} {A σ₀ : ℝ}
    (hA : 1 ≤ A) (hσ₀ : 0 < σ₀) (hσ₀A : σ₀ < A) (hre : 1 < z.re + σ₀) :
    (∫ v : ℝ, Gammaℝ (z + ((σ₀ : ℂ) + (v : ℂ) * I)) *
        riemannZeta (z + ((σ₀ : ℂ) + (v : ℂ) * I)) *
        expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)) =
      ∑' n : ℕ, ∫ v : ℝ,
        Gammaℝ (z + ((σ₀ : ℂ) + (v : ℂ) * I)) *
          (((n : ℂ) + 1) ^ (-(z + ((σ₀ : ℂ) + (v : ℂ) * I)))) *
          expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I) := by
  set α : ℝ := z.re + σ₀
  set K : ℝ → ℂ := fun v ↦
    Gammaℝ (z + ((σ₀ : ℂ) + (v : ℂ) * I)) * expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)
  have hK_int : Integrable K volume := by
    have hmap : Continuous (fun v : ℝ ↦ (σ₀ : ℂ) + (v : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont : Continuous K := by
      have hΓ : Continuous (fun v : ℝ ↦ Gammaℝ (z + ((σ₀ : ℂ) + (v : ℂ) * I))) := by
        refine continuous_iff_continuousAt.mpr fun v ↦ ?_
        have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ (π : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2))
            (z + ((σ₀ : ℂ) + (v : ℂ) * I)) :=
          ((differentiableAt_id.neg.div_const 2).const_cpow
            (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))).mul
            ((Complex.differentiableAt_Gamma _ fun m hm ↦ by
              have := congrArg Complex.re hm; simp at this; linarith).comp _
              (differentiableAt_id.div_const 2))
        have hfun : Gammaℝ = fun u : ℂ ↦ (π : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2) :=
          funext fun u ↦ Gammaℝ_def u
        have hadd : Continuous (fun u : ℝ ↦ z + ((σ₀ : ℂ) + (u : ℂ) * I)) :=
          continuous_const.add hmap
        rw [hfun]
        exact ContinuousAt.comp
          (g := fun u : ℂ ↦ (π : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2))
          (f := fun u : ℝ ↦ z + ((σ₀ : ℂ) + (u : ℂ) * I))
          h1.continuousAt hadd.continuousAt
      have hE : Continuous (fun v : ℝ ↦ expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)) := by
        have heq : (fun v : ℝ ↦ expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)) =
            fun v : ℝ ↦ (((π / A : ℝ) : ℂ) /
              Complex.sin (((π / A : ℝ) : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I))) *
              Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) := by
          ext v; rw [expRatKernel_eq, ratKernel_eq]
        rw [heq]
        exact (continuous_const.div
          (Complex.continuous_sin.comp (continuous_const.mul hmap))
          (fun v ↦ ratKernel_sin_ne_zero (by linarith) (by simpa using hσ₀)
            (by simpa using hσ₀A))).mul
          (Complex.continuous_exp.comp (continuous_const.mul hmap))
      exact hΓ.mul hE
    set V₀ : ℝ := max (2 * |z.im| + 4) A
    set B : ℝ := α + 1
    set m : ℕ := Nat.ceil B
    have hdom_int : Integrable (fun v : ℝ ↦
        (|v| + (|z.im| + 2)) ^ m * Real.exp (-(π / A) * |v|)) volume :=
      integrable_add_abs_pow_mul_exp_neg (by positivity) (by positivity) m
    set C₁ : ℝ := 3 * (π / A) * Real.exp (B ^ 2 + 2 * B + 5 + (π / 4) * |z.im|)
    have hcomp : IntegrableOn K (Set.Icc (-V₀) V₀) volume := hcont.continuousOn.integrableOn_Icc
    have htail : IntegrableOn K (Set.Icc (-V₀) V₀)ᶜ volume := by
      refine Integrable.mono' (hdom_int.const_mul C₁).integrableOn
        hcont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem isClosed_Icc.isOpen_compl.measurableSet] with v hv
      have hv_big : V₀ ≤ |v| := by
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hv
        rcases hv with h | h
        · rw [abs_of_neg (by linarith [le_max_right (2 * |z.im| + 4) A])]; linarith
        · rw [abs_of_pos (by linarith [le_max_right (2 * |z.im| + 4) A])]; linarith
      set u : ℂ := z + ((σ₀ : ℂ) + (v : ℂ) * I)
      have hu_re : u.re = α := by simp [u, α]
      have hu_im_ge : |v| - |z.im| ≤ |u.im| := by
        have h := abs_sub_abs_le_abs_add v z.im
        have huim : u.im = z.im + v := by simp [u]
        rw [huim, add_comm]; linarith [neg_le_abs (|v| - |z.im|)]
      have hu_im_ge2 : 2 ≤ |u.im| := by linarith [(le_max_left _ _).trans hv_big, abs_nonneg z.im]
      have hu_im_le : |u.im| + 2 ≤ |v| + (|z.im| + 2) := by
        have huim : u.im = z.im + v := by simp [u]
        rw [huim]; linarith [abs_add_le z.im v]
      have hΓ_le := norm_Gammaℝ_strip_le (u := u) (B := B)
        (by simp only [B, α]; linarith) (by rw [hu_re]; linarith)
        (by simp only [hu_re, B]; linarith) hu_im_ge2
      have hrat := norm_ratKernel_tail_le hA (w := (σ₀ : ℂ) + (v : ℂ) * I)
        (by simpa using (le_max_right (2 * |z.im| + 4) A).trans hv_big)
      have him_v : |((σ₀ : ℂ) + (v : ℂ) * I).im| = |v| := by simp
      rw [him_v] at hrat
      have hexp_comb : Real.exp (-(π / 4) * |u.im|) *
          ‖Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I))‖ ≤
          Real.exp ((π / 4) * |z.im|) := by
        rw [Complex.norm_exp]
        have hre_e : (-I * ((π / 4 : ℝ) : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)).re = (π / 4) * v := by
          simp
        rw [hre_e, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hu_im_ge, le_abs_self v])
      have hpow_le : (|u.im| + 2) ^ B ≤ (|v| + (|z.im| + 2)) ^ m := by
        calc (|u.im| + 2) ^ B ≤ (|v| + (|z.im| + 2)) ^ B :=
              Real.rpow_le_rpow (by positivity) hu_im_le (by simp only [B, α]; linarith)
          _ ≤ (|v| + (|z.im| + 2)) ^ (m : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v, abs_nonneg z.im])
                (Nat.le_ceil B)
          _ = (|v| + (|z.im| + 2)) ^ m := Real.rpow_natCast _ _
      simp only [K, norm_mul]
      rw [expRatKernel_eq, norm_mul]
      calc ‖Gammaℝ u‖ *
            (‖ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I)‖ *
              ‖Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I))‖)
          ≤ (Real.exp (B ^ 2 + 2 * B + 5) * (|v| + (|z.im| + 2)) ^ m *
              Real.exp (-(π / 4) * |u.im|)) *
              ((3 * (π / A) * Real.exp (-(π / A) * |v|)) *
                ‖Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I))‖) :=
            mul_le_mul
              (hΓ_le.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le) (Real.exp_pos _).le))
              (mul_le_mul_of_nonneg_right hrat (norm_nonneg _)) (by positivity) (by positivity)
        _ = 3 * (π / A) * Real.exp (B ^ 2 + 2 * B + 5) * (|v| + (|z.im| + 2)) ^ m *
              (Real.exp (-(π / 4) * |u.im|) *
                ‖Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I))‖) *
              Real.exp (-(π / A) * |v|) := by ring
        _ ≤ 3 * (π / A) * Real.exp (B ^ 2 + 2 * B + 5) * (|v| + (|z.im| + 2)) ^ m *
              Real.exp ((π / 4) * |z.im|) * Real.exp (-(π / A) * |v|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_comb (by positivity))
              (Real.exp_pos _).le
        _ = C₁ * ((|v| + (|z.im| + 2)) ^ m * Real.exp (-(π / A) * |v|)) := by
            simp only [C₁, Real.exp_add]; ring
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-V₀) V₀)]
    exact hcomp.union htail
  set f : ℕ → ℝ → ℂ := fun n v ↦
    K v * (((n : ℂ) + 1) ^ (-(z + ((σ₀ : ℂ) + (v : ℂ) * I))))
  have hterm_norm : ∀ (n : ℕ) (v : ℝ),
      ‖f n v‖ = ‖K v‖ * ((n : ℝ) + 1) ^ (-α) := by
    intro n v
    simp only [f, norm_mul]
    congr 1
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    congr 1; simp [α]
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) volume := fun n ↦ by
    have hc : Continuous (fun v : ℝ ↦ (((n : ℂ) + 1) ^ (-(z + ((σ₀ : ℂ) + (v : ℂ) * I))))) := by
      have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have harg : Continuous (fun v : ℝ ↦ -(z + ((σ₀ : ℂ) + (v : ℂ) * I))) :=
        (continuous_const.add (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).neg
      exact Continuous.const_cpow harg (Or.inl hne)
    exact hK_int.aestronglyMeasurable.mul hc.aestronglyMeasurable
  have hsum_int : (∑' n : ℕ, ∫⁻ v : ℝ, ‖f n v‖ₑ ∂volume) ≠ ⊤ := by
    have h1 : ∀ n : ℕ, ∫⁻ v : ℝ, ‖f n v‖ₑ ∂volume =
        ENNReal.ofReal (((n : ℝ) + 1) ^ (-α)) * ∫⁻ v : ℝ, ‖K v‖ₑ ∂volume := by
      intro n
      have heq : (fun v : ℝ ↦ ‖f n v‖ₑ) =
          fun v : ℝ ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ (-α)) * ‖K v‖ₑ := by
        ext v
        rw [← ofReal_norm, ← ofReal_norm, hterm_norm,
          ENNReal.ofReal_mul (by positivity), mul_comm]
      rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [h1, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hK_int.2.ne
    have hsum_r : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α)) := by
      have h2 := (Real.summable_nat_rpow_inv (p := α)).mpr hre
      have h3 := h2.comp_injective Nat.succ_injective
      refine h3.congr fun n ↦ ?_
      simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_r]
    exact ENNReal.ofReal_ne_top
  have htsum_eq := MeasureTheory.integral_tsum hf_meas hsum_int
  have hpoint : ∀ v : ℝ,
      Gammaℝ (z + ((σ₀ : ℂ) + (v : ℂ) * I)) *
        riemannZeta (z + ((σ₀ : ℂ) + (v : ℂ) * I)) *
        expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I) =
      ∑' n : ℕ, f n v := by
    intro v
    have hre_v : 1 < (z + ((σ₀ : ℂ) + (v : ℂ) * I)).re := by simpa [α] using hre
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre_v]
    have hmul : Gammaℝ (z + ((σ₀ : ℂ) + (v : ℂ) * I)) *
        (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (z + ((σ₀ : ℂ) + (v : ℂ) * I))) *
        expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I) =
        K v * ∑' n : ℕ, ((n : ℂ) + 1) ^ (-(z + ((σ₀ : ℂ) + (v : ℂ) * I))) := by
      simp only [K]
      rw [show (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (z + ((σ₀ : ℂ) + (v : ℂ) * I))) =
          ∑' n : ℕ, ((n : ℂ) + 1) ^ (-(z + ((σ₀ : ℂ) + (v : ℂ) * I))) by
        congr 1; ext n; rw [one_div, Complex.cpow_neg]]
      ring
    rw [hmul, ← tsum_mul_left]
  simp_rw [hpoint]
  rw [htsum_eq]
  congr 1; ext n; congr 1; ext v
  simp only [f, K]; ring

end

end ExplicitPrimeAbundancy
