module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaApproxEq
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeZetaEm
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSmoothedShift
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaStirlingKernel
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Stirling Kernel Bounds for the `T = 9019` Horizontal Line

This module establishes the explicit Stirling log-Gamma ratio estimates, sector argument bounds,
and unified main-line error integral bounds used in `ZetaHorizontalLine` to prove
`0 < (riemannZeta (σ + 9019 * I)).re` uniformly for `σ ∈ [1/2, 2]`.

## Main definitions and results

* `ExplicitPrimeAbundancy.X9019`: the cutoff parameter `√(9019 / (2π))`.
* `ExplicitPrimeAbundancy.horizRatio`: normalised `Gammaℝ` ratio kernel at `T = 9019`.
* `ExplicitPrimeAbundancy.horizLogRem`: exact log-Gamma remainder for `horizRatio`.
* `ExplicitPrimeAbundancy.norm_horiz_main_err_le`: unified main-line error integral bound.
-/

namespace ExplicitPrimeAbundancy

open Complex Filter MeasureTheory Real Set Topology

public section

/-- The fixed cutoff parameter `X = √(9019 / (2π))` for `T = 9019`. -/
noncomputable def X9019 : ℝ :=
  Real.sqrt ((9019 : ℝ) / (2 * π))

/-- Defining formula for `X9019`. -/
theorem X9019_eq : X9019 = Real.sqrt ((9019 : ℝ) / (2 * π)) := by
  rw [X9019]

/-- Elementary numerical bounds `37 ≤ X9019 ≤ 38` and `1430 ≤ X9019 ^ 2`. -/
theorem X9019_bounds : 37 ≤ X9019 ∧ X9019 ≤ 38 ∧ (1430 : ℝ) ≤ X9019 ^ 2 := by
  have hpi_lo : (314 / 100 : ℝ) < π := by linarith only [Real.pi_gt_d2]
  have hpi_hi : π < (315 / 100 : ℝ) := by linarith only [Real.pi_lt_d2]
  have hpos : 0 ≤ (9019 : ℝ) / (2 * π) := by positivity
  have hsq : X9019 ^ 2 = (9019 : ℝ) / (2 * π) := Real.sq_sqrt hpos
  have hsq_lo : (1430 : ℝ) ≤ (9019 : ℝ) / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hpi_hi]
  have hsq_hi : (9019 : ℝ) / (2 * π) ≤ (38 : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hpi_lo]
  have h37 : (37 : ℝ) ≤ X9019 := by
    rw [X9019, Real.le_sqrt (by norm_num) hpos]; linarith only [hsq_lo]
  have h38 : X9019 ≤ 38 := by
    rw [X9019, Real.sqrt_le_left (by norm_num)]; exact hsq_hi
  exact ⟨h37, h38, by linarith only [hsq, hsq_lo]⟩

/-- The normalised `Gammaℝ` ratio kernel for `T = 9019`:
`horizRatio z w = (Gammaℝ (z + w) / Gammaℝ z) * exp (-I * (π / 4) * w) * X9019 ^ (-w)`. -/
noncomputable def horizRatio (z w : ℂ) : ℂ :=
  Gammaℝ (z + w) / Gammaℝ z * Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w) *
    (X9019 : ℂ) ^ (-w)

/-- Defining formula for `horizRatio`. -/
theorem horizRatio_eq (z w : ℂ) :
    horizRatio z w = Gammaℝ (z + w) / Gammaℝ z *
      Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w) * (X9019 : ℂ) ^ (-w) := by
  rw [horizRatio]

/-- Stirling's main-term function `S(u) = (u - 1/2) log u - u + log (2π) / 2`. -/
noncomputable def stirlingMain (u : ℂ) : ℂ :=
  (u - 1 / 2) * Complex.log u - u + (Real.log (2 * π) / 2 : ℝ)

/-- Defining formula for `stirlingMain`. -/
theorem stirlingMain_eq (u : ℂ) :
    stirlingMain u = (u - 1 / 2) * Complex.log u - u + (Real.log (2 * π) / 2 : ℝ) := by
  rw [stirlingMain]

/-- Sector argument bound: if `-1 ≤ u.re` and `2 ≤ u.im`, then `|u.arg| ≤ π - π / 3`. -/
theorem abs_arg_le_two_pi_div_three {u : ℂ} (hre : -1 ≤ u.re) (him : 2 ≤ u.im) :
    |u.arg| ≤ π - π / 3 := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at him; norm_num at him
  have hnorm_ge : 2 ≤ ‖u‖ := him.trans (le_trans (le_abs_self _) (Complex.abs_im_le_norm u))
  have harg_nn : 0 ≤ u.arg := Complex.arg_nonneg_iff.mpr (by linarith)
  have harg_le_pi : u.arg ≤ π := Complex.arg_le_pi u
  rw [abs_of_nonneg harg_nn]
  have hcos : Real.cos (2 * π / 3) ≤ Real.cos u.arg := by
    rw [Complex.cos_arg hu0]
    have hcos_val : Real.cos (2 * π / 3) = -(1 / 2) := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [hcos_val, le_div_iff₀ (by linarith)]
    nlinarith only [hre, hnorm_ge]
  by_contra hlt
  push Not at hlt
  have h23 : 2 * π / 3 < u.arg := by linarith
  have hanti := Real.strictAntiOn_cos (⟨by positivity, by linarith [Real.pi_pos]⟩ :
      2 * π / 3 ∈ Set.Icc 0 π) ⟨harg_nn, harg_le_pi⟩ h23
  linarith

/-- Explicit algebraic bound on the Stirling main-term difference around `u₀ = (9019 / 2) * I`:
for `‖p‖ ≤ 100`, `‖S(u₀ + p) - S(u₀) - p * log u₀‖ ≤ (81/40 * ‖p‖^2 + 41/80 * ‖p‖) / (9019/2)`. -/
theorem norm_stirlingMain_diff_le {p : ℂ} (hp : ‖p‖ ≤ 100) :
    let u0 : ℂ := ((9019 / 2 : ℝ) : ℂ) * I
    ‖stirlingMain (u0 + p) - stirlingMain u0 - p * Complex.log u0‖ ≤
      ((81 / 40 : ℝ) * ‖p‖ ^ 2 + (41 / 80 : ℝ) * ‖p‖) / (9019 / 2) := by
  intro u0
  have hu0_norm : ‖u0‖ = 9019 / 2 := by
    simp [u0]
  have hu0_ne : u0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hu0_norm; norm_num at hu0_norm
  set r : ℂ := p / u0
  have hr_norm : ‖r‖ = ‖p‖ / (9019 / 2) := by simp [r, hu0_norm]
  have hr_le : ‖r‖ ≤ 1 / 40 := by rw [hr_norm]; linarith only [hp]
  have hr_half : ‖r‖ ≤ 1 / 2 := by linarith only [hr_le]
  have h1r_re : 1 / 2 ≤ (1 + r).re := by
    have hre : |r.re| ≤ ‖r‖ := Complex.abs_re_le_norm r
    have hlb := (abs_le.mp hre).1
    simp only [Complex.add_re, Complex.one_re]; linarith only [hlb, hr_half]
  have h1r_ne : 1 + r ≠ 0 := fun h ↦ by simp [h] at h1r_re; norm_num at h1r_re
  have harg_u0 : u0.arg = π / 2 := by
    rw [Complex.arg_eq_pi_div_two_iff]; simp [u0]
  have harg_1r : |(1 + r).arg| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith only [h1r_re]))
  have hlog_add : Complex.log (u0 + p) = Complex.log u0 + Complex.log (1 + r) := by
    have hmul : u0 + p = u0 * (1 + r) := by
      simp only [r]; field_simp [hu0_ne]
    rw [hmul, Complex.log_mul hu0_ne h1r_ne]
    constructor <;> linarith [abs_lt.mp harg_1r, harg_u0, Real.pi_pos]
  have hident : stirlingMain (u0 + p) - stirlingMain u0 - p * Complex.log u0 =
      u0 * (Complex.log (1 + r) - r) + (p - 1 / 2) * Complex.log (1 + r) := by
    simp only [stirlingMain, hlog_add]
    have hur : u0 * r = p := mul_div_cancel₀ p hu0_ne
    calc ((u0 + p - 1 / 2) * (Complex.log u0 + Complex.log (1 + r)) - (u0 + p) +
            (Real.log (2 * π) / 2 : ℝ)) -
          ((u0 - 1 / 2) * Complex.log u0 - u0 + (Real.log (2 * π) / 2 : ℝ)) -
          p * Complex.log u0
        = u0 * Complex.log (1 + r) - p + (p - 1 / 2) * Complex.log (1 + r) := by ring
      _ = u0 * Complex.log (1 + r) - u0 * r + (p - 1 / 2) * Complex.log (1 + r) := by rw [hur]
      _ = u0 * (Complex.log (1 + r) - r) + (p - 1 / 2) * Complex.log (1 + r) := by ring
  rw [hident]
  have hlog_sub : ‖Complex.log (1 + r) - r‖ ≤ ‖r‖ ^ 2 := by
    have h := norm_log_one_add_sub_le (by linarith only [hr_half])
    have h1 : 1 ≤ 2 * (1 - ‖r‖) := by linarith only [hr_half]
    exact h.trans (div_le_self (sq_nonneg _) h1)
  have hlog_bd : ‖Complex.log (1 + r)‖ ≤ (41 / 40 : ℝ) * ‖r‖ := by
    have h1 := norm_add_le (Complex.log (1 + r) - r) r
    rw [sub_add_cancel] at h1
    have h2 : ‖r‖ ^ 2 ≤ (1 / 40 : ℝ) * ‖r‖ := by nlinarith [norm_nonneg r, hr_le]
    linarith only [h1, hlog_sub, h2]
  have ht1 : ‖u0 * (Complex.log (1 + r) - r)‖ ≤ ‖p‖ ^ 2 / (9019 / 2) := by
    rw [norm_mul, hu0_norm]
    calc (9019 / 2 : ℝ) * ‖Complex.log (1 + r) - r‖
        ≤ (9019 / 2) * ‖r‖ ^ 2 := mul_le_mul_of_nonneg_left hlog_sub (by norm_num)
      _ = ‖p‖ ^ 2 / (9019 / 2) := by rw [hr_norm]; field_simp
  have ht2 : ‖(p - 1 / 2) * Complex.log (1 + r)‖ ≤
      ((41 / 40 : ℝ) * ‖p‖ ^ 2 + (41 / 80 : ℝ) * ‖p‖) / (9019 / 2) := by
    have hp12 : ‖p - 1 / 2‖ ≤ ‖p‖ + 1 / 2 := by
      have h := norm_sub_le p (1 / 2 : ℂ)
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith only [h, hhalf]
    rw [norm_mul]
    calc ‖p - 1 / 2‖ * ‖Complex.log (1 + r)‖
        ≤ (‖p‖ + 1 / 2) * ((41 / 40 : ℝ) * ‖r‖) :=
          mul_le_mul hp12 hlog_bd (norm_nonneg _) (by positivity)
      _ = ((41 / 40 : ℝ) * ‖p‖ ^ 2 + (41 / 80 : ℝ) * ‖p‖) / (9019 / 2) := by
          rw [hr_norm]; ring
  have htri := norm_add_le (u0 * (Complex.log (1 + r) - r)) ((p - 1 / 2) * Complex.log (1 + r))
  have halg : ‖p‖ ^ 2 / (9019 / 2 : ℝ) +
      ((41 / 40 : ℝ) * ‖p‖ ^ 2 + (41 / 80 : ℝ) * ‖p‖) / (9019 / 2) =
      ((81 / 40 : ℝ) * ‖p‖ ^ 2 + (41 / 80 : ℝ) * ‖p‖) / (9019 / 2) := by ring
  linarith only [htri, ht1, ht2, halg]

/-- Uniform upper bound on `‖Gammaℝ u‖` on the strip `1 ≤ u.re ≤ 9` for all `u.im : ℝ`. -/
private lemma norm_Gammaℝ_9019_strip_le {u : ℂ} (hlo : 1 ≤ u.re) (hhi : u.re ≤ 9) :
    ‖Gammaℝ u‖ ≤ Real.exp 8 * (5 + |u.im| / 2) ^ 4 * Real.exp (-(π / 4) * |u.im|) := by
  rw [Gammaℝ_def, norm_mul]
  have hpi_bd : ‖(π : ℂ) ^ (-u / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hre : (-u / 2).re ≤ 0 := by simp; linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) hre
  set w : ℂ := u / 2
  have hw_re_lo : 1 / 2 ≤ w.re := by simp [w]; linarith
  have hw_re_hi : w.re ≤ 9 / 2 := by simp [w]; linarith
  have hw_im : |w.im| = |u.im| / 2 := by simp [w, abs_div]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_re_lo; norm_num at hw_re_lo
  have hw_norm_ge : 1 / 2 ≤ ‖w‖ :=
    hw_re_lo.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm w))
  have hw_norm_le : ‖w‖ ≤ 5 + |u.im| / 2 := by
    have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_nonneg (by linarith only [hw_re_lo]), hw_im] at h1
    linarith only [h1, hw_re_hi]
  have harg : |w.arg| ≤ π - π / 2 := by
    have := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith only [hw_re_lo]); linarith
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_lt (δ := π / 2)
    (half_pos Real.pi_pos) harg hw0
  have hsin4 : 12 * Real.sin (π / 2 / 2) ^ 2 * ‖w‖ = 6 * ‖w‖ := by
    rw [show (π / 2 / 2 : ℝ) = π / 4 by ring, Real.sin_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [hsin4] at hst
  have hst_ub : Real.log ‖Complex.Gamma w‖ -
      ((w.re - 1 / 2) * Real.log ‖w‖ - w.im * w.arg - w.re + Real.log (2 * π) / 2) ≤ 2 / ‖w‖ := by
    have h1 := (abs_lt.mp hst).2.le
    have h2 : 1 / (6 * ‖w‖) ≤ 2 / ‖w‖ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hw_norm_ge]
    linarith only [h1, h2]
  have hγ_ne : Complex.Gamma w ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by linarith only [hw_re_lo])
  have hnorm_pos : 0 < ‖Complex.Gamma w‖ := norm_pos_iff.mpr hγ_ne
  have hang : -(w.im * w.arg) - w.re ≤ -(π / 2) * |w.im| + (π / 2 - 1) * w.re := by
    have h := neg_im_mul_arg_sub_re_le (by linarith only [hw_re_lo] : 0 < w.re)
    have hpos : 0 ≤ (π / 2 - 1) * w.re := by nlinarith [Real.pi_gt_three, hw_re_lo]
    linarith only [h, hpos]
  have hlog2pi : Real.log (2 * π) / 2 ≤ 1 := by
    have h1 : 2 * π ≤ Real.exp 2 := by
      have he : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith only [he, hsq, Real.pi_lt_d2]
    have h2 : Real.log (2 * π) ≤ 2 := by
      calc Real.log (2 * π) ≤ Real.log (Real.exp 2) := Real.log_le_log (by positivity) h1
        _ = 2 := Real.log_exp 2
    linarith only [h2]
  have h2norm : 2 / ‖w‖ ≤ 4 := by
    rw [div_le_iff₀ (by linarith only [hw_norm_ge])]; linarith only [hw_norm_ge]
  have hpow_log : (w.re - 1 / 2) * Real.log ‖w‖ ≤ 4 * Real.log (5 + |u.im| / 2) := by
    have h5 : 1 ≤ 5 + |u.im| / 2 := by linarith [abs_nonneg u.im]
    have hlog_le : Real.log ‖w‖ ≤ Real.log (5 + |u.im| / 2) :=
      Real.log_le_log (by linarith only [hw_norm_ge]) hw_norm_le
    have hlog_nn : 0 ≤ Real.log (5 + |u.im| / 2) := Real.log_nonneg h5
    have h1 : (w.re - 1 / 2) * Real.log ‖w‖ ≤ (w.re - 1 / 2) * Real.log (5 + |u.im| / 2) :=
      mul_le_mul_of_nonneg_left hlog_le (by linarith only [hw_re_lo])
    have h2 : (w.re - 1 / 2) * Real.log (5 + |u.im| / 2) ≤ 4 * Real.log (5 + |u.im| / 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hw_re_hi]) hlog_nn
    linarith only [h1, h2]
  have hconst : (π / 2 - 1) * w.re + Real.log (2 * π) / 2 + 2 / ‖w‖ ≤ 8 := by
    have hpi : π / 2 - 1 ≤ 3 / 5 := by linarith only [Real.pi_lt_d2]
    nlinarith only [hpi, hw_re_lo, hw_re_hi, hlog2pi, h2norm]
  have hlog_γ : Real.log ‖Complex.Gamma w‖ ≤
      8 + 4 * Real.log (5 + |u.im| / 2) - (π / 4) * |u.im| := by
    have hpi_im : (π / 2) * |w.im| = (π / 4) * |u.im| := by rw [hw_im]; ring
    linarith only [hst_ub, hang, hpow_log, hconst, hpi_im]
  have hγ_bd : ‖Complex.Gamma w‖ ≤
      Real.exp 8 * (5 + |u.im| / 2) ^ 4 * Real.exp (-(π / 4) * |u.im|) := by
    rw [← Real.exp_log hnorm_pos]
    calc Real.exp (Real.log ‖Complex.Gamma w‖)
        ≤ Real.exp (8 + 4 * Real.log (5 + |u.im| / 2) - (π / 4) * |u.im|) :=
          Real.exp_le_exp.mpr hlog_γ
      _ = Real.exp 8 * Real.exp (4 * Real.log (5 + |u.im| / 2)) *
            Real.exp (-(π / 4) * |u.im|) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]; congr 2; ring
      _ = Real.exp 8 * (5 + |u.im| / 2) ^ 4 * Real.exp (-(π / 4) * |u.im|) := by
          congr 2
          rw [show (4 : ℝ) * Real.log (5 + |u.im| / 2) =
            Real.log ((5 + |u.im| / 2) ^ (4 : ℕ)) by rw [Real.log_pow]; norm_num,
            Real.exp_log (by positivity)]
  calc ‖(π : ℂ) ^ (-u / 2)‖ * ‖Complex.Gamma w‖
      ≤ 1 * (Real.exp 8 * (5 + |u.im| / 2) ^ 4 * Real.exp (-(π / 4) * |u.im|)) :=
        mul_le_mul hpi_bd hγ_bd (norm_nonneg _) zero_le_one
    _ = Real.exp 8 * (5 + |u.im| / 2) ^ 4 * Real.exp (-(π / 4) * |u.im|) := one_mul _

/-- Uniform lower bound on `‖Gammaℝ z‖` for `z = x + 9019 * I` with `-1 ≤ x ≤ 2`. -/
theorem norm_Gammaℝ_9019_ge {x : ℝ} (hlo : -1 ≤ x) (hhi : x ≤ 2) :
    let z : ℂ := (x : ℂ) + (9019 : ℂ) * I
    Real.exp (-3) / 20000 * Real.exp (-(π / 4) * 9019) ≤ ‖Gammaℝ z‖ := by
  intro z
  rw [Gammaℝ_def, norm_mul]
  have hpi_ge : (1 / 4 : ℝ) ≤ ‖(π : ℂ) ^ (-z / 2)‖ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hre : -1 ≤ (-z / 2).re := by simp [z]; linarith
    calc (1 / 4 : ℝ) ≤ π ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one, one_div, inv_le_inv₀ (by norm_num) Real.pi_pos]
          linarith only [Real.pi_lt_d2]
      _ ≤ π ^ (-z / 2).re := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hre
  set w : ℂ := z / 2
  have hw_re : w.re = x / 2 := by simp [w, z]
  have hw_im : w.im = 9019 / 2 := by simp [w, z]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_im; norm_num at hw_im
  have hw_norm_ge : 4509 ≤ ‖w‖ := by
    have := Complex.abs_im_le_norm w; rw [hw_im, abs_of_pos (by norm_num)] at this; linarith
  have hw_norm_le : ‖w‖ ≤ 5000 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im w
    rw [hw_re, hw_im, abs_of_pos (by norm_num : (0 : ℝ) < 9019 / 2)] at h1
    have habs : |x / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith only [h1, habs]
  have harg : |w.arg| ≤ π - π / 3 :=
    abs_arg_le_two_pi_div_three (by linarith only [hw_re, hlo]) (by linarith only [hw_im])
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_lt (δ := π / 3)
    (by positivity) harg hw0
  have hsin6 : 12 * Real.sin (π / 3 / 2) ^ 2 * ‖w‖ = 3 * ‖w‖ := by
    rw [show (π / 3 / 2 : ℝ) = π / 6 by ring, Real.sin_pi_div_six]; ring
  rw [hsin6] at hst
  have hst_lb : -(2 / ((1 / 8 : ℝ) * ‖w‖)) ≤ Real.log ‖Complex.Gamma w‖ -
      ((w.re - 1 / 2) * Real.log ‖w‖ - w.im * w.arg - w.re + Real.log (2 * π) / 2) := by
    have h1 := (abs_lt.mp hst).1.le
    have h2 : 1 / (3 * ‖w‖) ≤ 2 / ((1 / 8 : ℝ) * ‖w‖) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hw_norm_ge]
    linarith only [h1, h2]
  have hγ_ne : Complex.Gamma w ≠ 0 := by
    have hmem : w ∈ slitPlane := Or.inr (by linarith only [hw_im])
    rw [← TauCeti.exp_logGamma hmem]
    exact Complex.exp_ne_zero _
  have hnorm_pos : 0 < ‖Complex.Gamma w‖ := norm_pos_iff.mpr hγ_ne
  have harg_ub : w.arg ≤ π / 2 + 1 / 4509 := by
    rcases le_or_gt 0 w.re with hr | hr
    · have := (Complex.abs_arg_le_pi_div_two_iff.mpr hr)
      linarith [(abs_le.mp this).2]
    · have harg_gt : π / 2 < w.arg := by
        by_contra hle; push Not at hle
        have hnn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr (by linarith only [hw_im])
        have hre_nn : 0 ≤ w.re := by
          have := Complex.cos_arg hw0
          have hcn : 0 ≤ Real.cos w.arg := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
          have hmul : w.re = ‖w‖ * Real.cos w.arg := by rw [this]; field_simp
          nlinarith [norm_nonneg w]
        linarith only [hr, hre_nn]
      set θ : ℝ := w.arg - π / 2
      have hθ_pos : 0 < θ := by change 0 < w.arg - π / 2; linarith only [harg_gt]
      have hθ_lt : θ ≤ π / 6 := by
        have hnn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr (by linarith only [hw_im])
        rw [abs_of_nonneg hnn] at harg; change w.arg - π / 2 ≤ π / 6; linarith only [harg]
      have hsin_eq : Real.sin θ = -w.re / ‖w‖ := by
        have h1 : Real.sin θ = -Real.cos w.arg := by
          simp only [θ, Real.sin_sub_pi_div_two]
        rw [h1, Complex.cos_arg hw0]; ring
      have hsin_ge : (2 / π) * θ ≤ Real.sin θ :=
        Real.mul_le_sin hθ_pos.le (by linarith only [hθ_lt, Real.pi_pos])
      have hre_bd : -w.re / ‖w‖ ≤ (1 / 2) / 4509 := by
        have hneg : -w.re ≤ 1 / 2 := by linarith only [hw_re, hlo]
        exact div_le_div₀ (by norm_num) hneg (by norm_num) hw_norm_ge
      have hθ_bd : θ ≤ 1 / 4509 := by
        have hpi_le : π ≤ 4 := by linarith only [Real.pi_lt_d2]
        have : (2 / 4 : ℝ) * θ ≤ (2 / π) * θ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi_le)
            hθ_pos.le
        linarith only [this, hsin_ge, hsin_eq, hre_bd]
      change w.arg - π / 2 ≤ 1 / 4509 at hθ_bd; linarith only [hθ_bd]
  have h16 : 2 / ((1 / 8 : ℝ) * ‖w‖) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith only [hw_norm_ge])]; linarith only [hw_norm_ge]
  have hlog2pi_nn : 0 ≤ Real.log (2 * π) / 2 := by
    have : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
    exact div_nonneg (Real.log_nonneg this) (by norm_num)
  have hpow_ge : -Real.log 5000 ≤ (w.re - 1 / 2) * Real.log ‖w‖ := by
    have hlog_nn : 0 ≤ Real.log ‖w‖ := Real.log_nonneg (by linarith only [hw_norm_ge])
    have hlog_le : Real.log ‖w‖ ≤ Real.log 5000 :=
      Real.log_le_log (by linarith only [hw_norm_ge]) hw_norm_le
    nlinarith only [hw_re, hlo, hlog_nn, hlog_le]
  have him_arg : -(w.im * w.arg) ≥ -(π / 4) * 9019 - 101 / 100 := by
    have h1 : w.im * w.arg ≤ (9019 / 2) * (π / 2 + 1 / 4509) := by
      rw [hw_im]; exact mul_le_mul_of_nonneg_left harg_ub (by norm_num)
    linarith only [h1]
  have hlog_γ : -Real.log 5000 - 3 - (π / 4) * 9019 ≤ Real.log ‖Complex.Gamma w‖ := by
    linarith only [hst_lb, h16, hlog2pi_nn, hpow_ge, him_arg, hw_re, hhi]
  have hγ_ge : Real.exp (-3) / 5000 * Real.exp (-(π / 4) * 9019) ≤ ‖Complex.Gamma w‖ := by
    rw [← Real.exp_log hnorm_pos]
    calc Real.exp (-3) / 5000 * Real.exp (-(π / 4) * 9019)
        = Real.exp (-Real.log 5000 - 3 - (π / 4) * 9019) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add,
            Real.exp_neg (Real.log 5000), Real.exp_log (by norm_num : (0 : ℝ) < 5000),
            show -(π / 4 * 9019) = -(π / 4) * 9019 by ring]
          ring
      _ ≤ Real.exp (Real.log ‖Complex.Gamma w‖) := Real.exp_le_exp.mpr hlog_γ
  calc Real.exp (-3) / 20000 * Real.exp (-(π / 4) * 9019)
      = (1 / 4) * (Real.exp (-3) / 5000 * Real.exp (-(π / 4) * 9019)) := by ring
    _ ≤ ‖(π : ℂ) ^ (-z / 2)‖ * ‖Complex.Gamma w‖ :=
        mul_le_mul hpi_ge hγ_ge (by positivity) (norm_nonneg _)

/-- Crude polynomial upper bound on `‖horizRatio z (a + v * I)‖` valid for all `v : ℝ` whenever
`z = x + 9019 * I`, `-1 ≤ x ≤ 2`, `0 ≤ a`, and `1 ≤ x + a ≤ 9`. -/
theorem norm_horizRatio_crude_le {x a v : ℝ}
    (hx_lo : -1 ≤ x) (hx_hi : x ≤ 2) (ha : 0 ≤ a) (hxa_lo : 1 ≤ x + a) (hxa_hi : x + a ≤ 9) :
    let z : ℂ := (x : ℂ) + (9019 : ℂ) * I
    let w : ℂ := (a : ℂ) + (v : ℂ) * I
    ‖horizRatio z w‖ ≤ 20000 * Real.exp 11 * (4600 + |v|) ^ 4 := by
  intro z w
  have hX_ge : 1 ≤ X9019 := by linarith [X9019_bounds.1]
  have hX_pos : 0 < X9019 := by linarith
  have hnum := norm_Gammaℝ_9019_strip_le (u := z + w)
    (by simp [z, w]; linarith) (by simp [z, w]; linarith)
  have hden := norm_Gammaℝ_9019_ge hx_lo hx_hi
  have hden_pos : 0 < Real.exp (-3) / 20000 * Real.exp (-(π / 4) * 9019) := by positivity
  have hexp_norm : ‖Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w)‖ = Real.exp ((π / 4) * v) := by
    rw [Complex.norm_exp]
    congr 1
    simp [w, Complex.mul_re, Complex.mul_im]
  have hX_norm : ‖(X9019 : ℂ) ^ (-w)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre : (-w).re ≤ 0 := by simp [w]; linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hX_ge hre
  have hdiv : ‖Gammaℝ (z + w) / Gammaℝ z‖ ≤
      (Real.exp 8 * (5 + |9019 + v| / 2) ^ 4 * Real.exp (-(π / 4) * |9019 + v|)) /
      (Real.exp (-3) / 20000 * Real.exp (-(π / 4) * 9019)) := by
    rw [norm_div]
    have hzw_im : (z + w).im = 9019 + v := by simp [z, w]
    rw [hzw_im] at hnum
    exact div_le_div₀ (by positivity) hnum hden_pos hden
  have hexp_cancel :
      Real.exp (-(π / 4) * |9019 + v|) / Real.exp (-(π / 4) * 9019) *
        Real.exp ((π / 4) * v) ≤ 1 := by
    rw [← Real.exp_sub, ← Real.exp_add]
    refine Real.exp_le_one_iff.mpr ?_
    have habs : 9019 + v ≤ |9019 + v| := le_abs_self _
    nlinarith only [habs, Real.pi_pos]
  have h5_le : 5 + |9019 + v| / 2 ≤ 4600 + |v| := by
    have htri : |9019 + v| ≤ 9019 + |v| := by
      have := abs_add_le (9019 : ℝ) v
      rwa [abs_of_pos (by norm_num : (0 : ℝ) < 9019)] at this
    linarith only [htri, abs_nonneg v]
  have hpow_le : (5 + |9019 + v| / 2) ^ 4 ≤ (4600 + |v|) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h5_le 4
  have h11 : Real.exp 8 / (Real.exp (-3) / 20000) = 20000 * Real.exp 11 := by
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.exp_sub]; norm_num
  rw [horizRatio, norm_mul, norm_mul, hexp_norm]
  calc ‖Gammaℝ (z + w) / Gammaℝ z‖ * Real.exp ((π / 4) * v) * ‖(X9019 : ℂ) ^ (-w)‖
      ≤ ((Real.exp 8 * (5 + |9019 + v| / 2) ^ 4 * Real.exp (-(π / 4) * |9019 + v|)) /
          (Real.exp (-3) / 20000 * Real.exp (-(π / 4) * 9019))) *
          Real.exp ((π / 4) * v) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hdiv (by positivity)) hX_norm
          (norm_nonneg _) (by positivity)
    _ = (Real.exp 8 / (Real.exp (-3) / 20000)) * (5 + |9019 + v| / 2) ^ 4 *
          (Real.exp (-(π / 4) * |9019 + v|) / Real.exp (-(π / 4) * 9019) *
            Real.exp ((π / 4) * v)) := by ring
    _ ≤ (20000 * Real.exp 11) * (4600 + |v|) ^ 4 * 1 := by
        rw [h11]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          hexp_cancel (by positivity) (by positivity)
    _ = 20000 * Real.exp 11 * (4600 + |v|) ^ 4 := mul_one _

/-- Log-remainder `R_z(w) = logGamma((z+w)/2) - logGamma(z/2) - (w/2) * log((9019/2)*I)`. -/
noncomputable def horizLogRem (z w : ℂ) : ℂ :=
  TauCeti.logGamma ((z + w) / 2) - TauCeti.logGamma (z / 2) -
    (w / 2) * Complex.log (((9019 / 2 : ℝ) : ℂ) * I)

/-- Defining formula for `horizLogRem`. -/
theorem horizLogRem_eq (z w : ℂ) :
    horizLogRem z w = TauCeti.logGamma ((z + w) / 2) - TauCeti.logGamma (z / 2) -
      (w / 2) * Complex.log (((9019 / 2 : ℝ) : ℂ) * I) := by
  rw [horizLogRem]

/-- Evaluation of `horizLogRem` at `w = 0`. -/
@[simp]
theorem horizLogRem_zero (z : ℂ) : horizLogRem z 0 = 0 := by
  simp [horizLogRem]

/-- Exact exponential identity `horizRatio z w = exp (horizLogRem z w)` whenever `(z + w) / 2`
and `z / 2` lie in `slitPlane`. -/
theorem horizRatio_eq_exp {z w : ℂ}
    (hzw : (z + w) / 2 ∈ Complex.slitPlane) (hz : z / 2 ∈ Complex.slitPlane) :
    horizRatio z w = Complex.exp (horizLogRem z w) := by
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hX_pos : 0 < X9019 := by linarith [X9019_bounds.1]
  have hX_ne : (X9019 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  have hlog_u0 : Complex.log (((9019 / 2 : ℝ) : ℂ) * I) =
      ((Real.log (9019 / 2) : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I := by
    have hpos : (0 : ℝ) < 9019 / 2 := by norm_num
    rw [Complex.log_mul (Complex.ofReal_ne_zero.mpr hpos.ne') Complex.I_ne_zero]
    · rw [← Complex.ofReal_log hpos.le, Complex.log_I]; push_cast; ring
    · rw [Complex.arg_ofReal_of_nonneg hpos.le, Complex.arg_I]
      constructor <;> linarith [Real.pi_pos]
  have hlogX : (Real.log X9019 : ℂ) =
      (((Real.log (9019 / 2) - Real.log π) / 2 : ℝ) : ℂ) := by
    have hXsq : X9019 ^ 2 = (9019 / 2 : ℝ) / π := by
      have h := Real.sq_sqrt (by positivity : 0 ≤ (9019 : ℝ) / (2 * π))
      change X9019 ^ 2 = (9019 : ℝ) / (2 * π) at h
      rw [h]; ring
    have hlog2 : Real.log (X9019 ^ 2) = 2 * Real.log X9019 := by
      rw [Real.log_pow]; norm_num
    have hlog_div : Real.log ((9019 / 2 : ℝ) / π) = Real.log (9019 / 2) - Real.log π :=
      Real.log_div (by norm_num) Real.pi_pos.ne'
    have hreal : Real.log X9019 = (Real.log (9019 / 2) - Real.log π) / 2 := by
      linarith [hXsq ▸ hlog2, hlog_div]
    exact congrArg Complex.ofReal hreal
  rw [horizRatio, Gammaℝ_def, Gammaℝ_def, ← TauCeti.exp_logGamma hzw, ← TauCeti.exp_logGamma hz]
  rw [Complex.cpow_def_of_ne_zero hpi_ne, Complex.cpow_def_of_ne_zero hpi_ne,
    Complex.cpow_def_of_ne_zero hX_ne, ← Complex.ofReal_log Real.pi_pos.le,
    ← Complex.ofReal_log hX_pos.le, hlogX]
  have hdiv_exp : ∀ a b c d : ℂ,
      (Complex.exp a * Complex.exp b) / (Complex.exp c * Complex.exp d) =
        Complex.exp (a + b - c - d) := fun a b c d ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]; congr 1; ring
  rw [hdiv_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [horizLogRem, hlog_u0]
  push_cast
  ring

/-- Unified bound on `‖horizLogRem z (a + v * I)‖` for `z = x + 9019 * I`, `-1 ≤ x ≤ 2`,
`1 ≤ x + a ≤ 9`, `|v| ≤ 180`, with Stirling constant `C0` for `z / 2` (`C0 = 2` if `0 ≤ x`,
`C0 = 16` in general). -/
theorem norm_horizLogRem_le {x a v C0 : ℝ}
    (hx_lo : -1 ≤ x) (hx_hi : x ≤ 2) (hxa_lo : 1 ≤ x + a) (hxa_hi : x + a ≤ 9)
    (hv : |v| ≤ 180)
    (hC0 : (0 ≤ x ∧ C0 = 2) ∨ C0 = 16) :
    let z : ℂ := (x : ℂ) + (9019 : ℂ) * I
    let w : ℂ := (a : ℂ) + (v : ℂ) * I
    ‖horizLogRem z w‖ ≤
      ((81 / 40 : ℝ) * ((x + a) / 2 + |v| / 2) ^ 2 +
        (41 / 80 : ℝ) * ((x + a) / 2 + |v| / 2) + 81 / 40 + 41 / 80) / (9019 / 2) +
      2 / 4419 + C0 / 4509 := by
  intro z w
  set u0 : ℂ := ((9019 / 2 : ℝ) : ℂ) * I
  set u1 : ℂ := (z + w) / 2
  set u2 : ℂ := z / 2
  set p : ℂ := u1 - u0
  set q : ℂ := u2 - u0
  have hu1_eq : u1 = u0 + p := by simp [p]
  have hu2_eq : u2 = u0 + q := by simp [q]
  have hp_sub_q : p - q = w / 2 := by simp only [p, q, u1, u2]; ring
  have hdecomp : horizLogRem z w =
      (TauCeti.logGamma u1 - stirlingMain u1) -
      (TauCeti.logGamma u2 - stirlingMain u2) +
      (stirlingMain (u0 + p) - stirlingMain u0 - p * Complex.log u0) -
      (stirlingMain (u0 + q) - stirlingMain u0 - q * Complex.log u0) := by
    rw [← hu1_eq, ← hu2_eq, horizLogRem]
    have hmul : p * Complex.log u0 - q * Complex.log u0 = (w / 2) * Complex.log u0 := by
      rw [← sub_mul, hp_sub_q]
    linear_combination -hmul
  have hu1_re : u1.re = (x + a) / 2 := by simp [u1, z, w]
  have hu1_im : u1.im = (9019 + v) / 2 := by simp [u1, z, w]
  have hu2_re : u2.re = x / 2 := by simp [u2, z]
  have hu2_im : u2.im = 9019 / 2 := by simp [u2, z]
  have hu1_norm_ge : 4419 ≤ ‖u1‖ := by
    have h1 := Complex.abs_im_le_norm u1
    have hv_lo : -180 ≤ v := (abs_le.mp hv).1
    have him : 4419 ≤ u1.im := by linarith only [hu1_im, hv_lo]
    exact him.trans ((le_abs_self _).trans h1)
  have hu2_norm_ge : 4509 ≤ ‖u2‖ := by
    have h1 := Complex.abs_im_le_norm u2
    have him : 4509 ≤ u2.im := by linarith only [hu2_im]
    exact him.trans ((le_abs_self _).trans h1)
  have hu1_ne : u1 ≠ 0 := fun h ↦ by simp [h] at hu1_norm_ge; norm_num at hu1_norm_ge
  have hu2_ne : u2 ≠ 0 := fun h ↦ by simp [h] at hu2_norm_ge; norm_num at hu2_norm_ge
  have hrem_eq : ∀ u : ℂ, TauCeti.logGamma u - stirlingMain u = TauCeti.stirlingRemainder u :=
    fun u ↦ by rw [TauCeti.stirlingRemainder_def, stirlingMain]
  have hst1 : ‖TauCeti.logGamma u1 - stirlingMain u1‖ ≤ 2 / 4419 := by
    rw [hrem_eq]
    have h := TauCeti.norm_stirlingRemainder_lt_of_re_nonneg
      (by linarith only [hu1_re, hxa_lo]) hu1_ne
    have hle : 1 / (6 * ‖u1‖) ≤ 2 / 4419 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hu1_norm_ge]
    exact h.le.trans hle
  have hst2 : ‖TauCeti.logGamma u2 - stirlingMain u2‖ ≤ C0 / 4509 := by
    rw [hrem_eq]
    rcases hC0 with ⟨hx0, rfl⟩ | rfl
    · have h := TauCeti.norm_stirlingRemainder_lt_of_re_nonneg
        (by linarith only [hu2_re, hx0]) hu2_ne
      have hle : 1 / (6 * ‖u2‖) ≤ 2 / 4509 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hu2_norm_ge]
      exact h.le.trans hle
    · have harg : |u2.arg| ≤ π - π / 3 :=
        abs_arg_le_two_pi_div_three (by linarith only [hu2_re, hx_lo]) (by linarith only [hu2_im])
      have h := TauCeti.norm_stirlingRemainder_lt_of_abs_arg_le (by positivity) harg hu2_ne
      rw [show (π / 3 / 2 : ℝ) = π / 6 by ring, Real.sin_pi_div_six] at h
      have hle : 1 / (12 * (1 / 2) ^ 2 * ‖u2‖) ≤ 16 / 4509 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hu2_norm_ge]
      exact h.le.trans hle
  have hp_norm : ‖p‖ ≤ (x + a) / 2 + |v| / 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im p
    have hpre : p.re = (x + a) / 2 := by simp [p, u1, u0, z, w]
    have hpim : p.im = v / 2 := by simp [p, u1, u0, z, w]; ring
    rw [hpre, hpim, abs_of_nonneg (by linarith only [hxa_lo]), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    exact h1
  have hq_norm : ‖q‖ ≤ 1 := by
    have hq_eq : q = ((x / 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [q, u2, u0, z]
    rw [hq_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hx_lo, hx_hi]
  have hp100 : ‖p‖ ≤ 100 := by linarith only [hp_norm, hxa_hi, hv]
  have hq100 : ‖q‖ ≤ 100 := by linarith only [hq_norm]
  have hsp := norm_stirlingMain_diff_le hp100
  have hsq := norm_stirlingMain_diff_le hq100
  dsimp only at hsp hsq
  have hsp_le : ((81 / 40 : ℝ) * ‖p‖ ^ 2 + (41 / 80 : ℝ) * ‖p‖) / (9019 / 2) ≤
      ((81 / 40 : ℝ) * ((x + a) / 2 + |v| / 2) ^ 2 +
        (41 / 80 : ℝ) * ((x + a) / 2 + |v| / 2)) / (9019 / 2) := by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have hsq_p : ‖p‖ ^ 2 ≤ ((x + a) / 2 + |v| / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg p) hp_norm 2
    linarith only [hsq_p, hp_norm]
  have hsq_le : ((81 / 40 : ℝ) * ‖q‖ ^ 2 + (41 / 80 : ℝ) * ‖q‖) / (9019 / 2) ≤
      (81 / 40 + 41 / 80) / (9019 / 2) := by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have hsq_q : ‖q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q, hq_norm]
    linarith only [hsq_q, hq_norm]
  rw [hdecomp]
  have ht1 := norm_sub_le
    ((TauCeti.logGamma u1 - stirlingMain u1) - (TauCeti.logGamma u2 - stirlingMain u2) +
      (stirlingMain (u0 + p) - stirlingMain u0 - p * Complex.log u0))
    (stirlingMain (u0 + q) - stirlingMain u0 - q * Complex.log u0)
  have ht2 := norm_add_le
    ((TauCeti.logGamma u1 - stirlingMain u1) - (TauCeti.logGamma u2 - stirlingMain u2))
    (stirlingMain (u0 + p) - stirlingMain u0 - p * Complex.log u0)
  have ht3 := norm_sub_le
    (TauCeti.logGamma u1 - stirlingMain u1) (TauCeti.logGamma u2 - stirlingMain u2)
  have halg : ((81 / 40 : ℝ) * ((x + a) / 2 + |v| / 2) ^ 2 +
        (41 / 80 : ℝ) * ((x + a) / 2 + |v| / 2)) / (9019 / 2) +
      (81 / 40 + 41 / 80) / (9019 / 2) =
      ((81 / 40 : ℝ) * ((x + a) / 2 + |v| / 2) ^ 2 +
        (41 / 80 : ℝ) * ((x + a) / 2 + |v| / 2) + 81 / 40 + 41 / 80) / (9019 / 2) := by ring
  linarith only [ht1, ht2, ht3, hst1, hst2, hsp, hsp_le, hsq, hsq_le, halg]

/-- Uniform pointwise bounds on `‖ratKernel 8 (a + v * I)‖` when `1 / 2 ≤ a ≤ 2` or `a = 7`:
1. Everywhere `‖ratKernel 8 (a + v * I)‖ ≤ 12 / 5`.
2. For `8 / π ≤ |v|`, `‖ratKernel 8 (a + v * I)‖ ≤ 3 * (π / 8) * exp (-(π / 8) * |v|)`. -/
theorem norm_ratKernel_8_le {a v : ℝ} (ha : (1 / 2 ≤ a ∧ a ≤ 2) ∨ a = 7) :
    ‖ratKernel 8 ((a : ℂ) + (v : ℂ) * I)‖ ≤ 12 / 5 ∧
    (8 / π ≤ |v| →
      ‖ratKernel 8 ((a : ℂ) + (v : ℂ) * I)‖ ≤ 3 * (π / 8) * Real.exp (-(π / 8) * |v|)) := by
  set c : ℝ := π / 8
  have hc_pos : 0 < c := by positivity
  have harg_eq : ((c : ℂ) * ((a : ℂ) + (v : ℂ) * I)) =
      ((c * a : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * I := by
    push_cast; ring
  have hnorm_rat : ‖ratKernel 8 ((a : ℂ) + (v : ℂ) * I)‖ =
      c / ‖Complex.sin (((c * a : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * I)‖ := by
    rw [ratKernel_eq, harg_eq, norm_div]
    congr 1
    rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  have hsin_ge : (5 / 12 : ℝ) * c ≤ |Real.sin (c * a)| := by
    have hsin_pi16 : (5 / 12 : ℝ) * c ≤ Real.sin (π / 16) := by
      have hu_pos : (0 : ℝ) < π / 16 := by positivity
      have hu_le1 : π / 16 ≤ 1 := by linarith only [Real.pi_lt_d2]
      have hsin_cub : π / 16 - (π / 16) ^ 3 / 6 ≤ Real.sin (π / 16) :=
        (Real.sin_gt_sub_cube hu_pos).le
      have hpi_le : (π / 16) ^ 2 ≤ 1 / 4 := by
        have h1 : π / 16 ≤ 1 / 2 := by linarith only [Real.pi_lt_d2]
        nlinarith only [hu_pos, h1]
      have h56 : (5 / 6 : ℝ) * (π / 16) ≤ π / 16 - (π / 16) ^ 3 / 6 := by
        nlinarith only [hu_pos, hpi_le]
      have h512 : (5 / 12 : ℝ) * c = (5 / 6 : ℝ) * (π / 16) := by simp only [c]; ring
      linarith only [h512, h56, hsin_cub]
    rcases ha with ⟨ha1, ha2⟩ | rfl
    · have hlo : π / 16 ≤ c * a := by simp only [c]; nlinarith [Real.pi_pos]
      have hhi : c * a ≤ π / 4 := by simp only [c]; nlinarith [Real.pi_pos]
      have hmono := Real.strictMonoOn_sin.monotoneOn
        (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
          π / 16 ∈ Set.Icc (-(π / 2)) (π / 2))
        (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
          c * a ∈ Set.Icc (-(π / 2)) (π / 2))
        hlo
      have hpos : 0 ≤ Real.sin (c * a) :=
        Real.sin_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [abs_of_nonneg hpos]; linarith only [hsin_pi16, hmono]
    · have heq : Real.sin (c * 7) = Real.sin (π / 8) := by
        have : c * 7 = π - π / 8 := by simp only [c]; ring
        rw [this, Real.sin_pi_sub]
      rw [heq]
      have hmono := Real.strictMonoOn_sin.monotoneOn
        (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
          π / 16 ∈ Set.Icc (-(π / 2)) (π / 2))
        (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
          π / 8 ∈ Set.Icc (-(π / 2)) (π / 2))
        (by linarith [Real.pi_pos])
      have hpos : 0 ≤ Real.sin (π / 8) :=
        Real.sin_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [abs_of_nonneg hpos]; linarith only [hsin_pi16, hmono]
  constructor
  · rw [hnorm_rat]
    have hden := abs_sin_le_norm_sin_add_mul_I (c * a) (c * v)
    have hden_ge : (5 / 12 : ℝ) * c ≤ ‖Complex.sin (((c * a : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * I)‖ :=
      hsin_ge.trans hden
    calc c / ‖Complex.sin (((c * a : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * I)‖
        ≤ c / ((5 / 12 : ℝ) * c) := div_le_div_of_nonneg_left hc_pos.le (by positivity) hden_ge
      _ = 12 / 5 := by field_simp [hc_pos.ne']
  · intro hv
    rw [hnorm_rat]
    have hcv_ge1 : 1 ≤ c * |v| := by
      have : c * (8 / π) = 1 := by simp only [c]; field_simp [Real.pi_pos.ne']
      calc (1 : ℝ) = c * (8 / π) := this.symm
        _ ≤ c * |v| := mul_le_mul_of_nonneg_left hv hc_pos.le
    have hden : Real.sinh (c * |v|) ≤
        ‖Complex.sin (((c * a : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * I)‖ := by
      have h1 := abs_sinh_le_norm_sin_add_mul_I (c * a) (c * v)
      rwa [abs_sinh_eq_sinh_abs, abs_mul, abs_of_pos hc_pos] at h1
    have hsinh_pos : 0 < Real.sinh (c * |v|) := Real.sinh_pos_iff.mpr (by linarith only [hcv_ge1])
    calc c / ‖Complex.sin (((c * a : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * I)‖
        ≤ c / Real.sinh (c * |v|) := div_le_div_of_nonneg_left hc_pos.le hsinh_pos hden
      _ = c * (Real.sinh (c * |v|))⁻¹ := div_eq_mul_inv _ _
      _ ≤ c * (3 * Real.exp (-(c * |v|))) :=
          mul_le_mul_of_nonneg_left (inv_sinh_le_three_exp_neg hcv_ge1) hc_pos.le
      _ = 3 * c * Real.exp (-c * |v|) := by ring_nf

/-- Tail integral estimate for `r ≥ 180` against `3 * (π/8) * exp(-(π/8) * r)`:
`(1 / π) * ∫ r in Ioi 180, (20000 * exp 11 * (4600 + r)^4 + 1) * (3*(π/8)*exp(-(π/8)*r))` is
bounded by `1 / 10000`. -/
theorem horiz_large_v_tail_le :
    let c : ℝ := π / 8
    (1 / π) * ∫ r : ℝ in Ioi (180 : ℝ),
        (20000 * Real.exp 11 * (4600 + r) ^ 4 + 1) * (3 * c * Real.exp (-c * r)) ≤ 1 / 10000 := by
  intro c
  have hc_pos : 0 < c := by positivity
  have hc_lo : (3925 / 10000 : ℝ) ≤ c := by simp only [c]; linarith only [Real.pi_gt_d2]
  have h4600 : ∀ r : ℝ, 180 ≤ r →
      (20000 * Real.exp 11 * (4600 + r) ^ 4 + 1) * (3 * c * Real.exp (-c * r)) ≤
      (20000 * Real.exp 11 * 27 ^ 4 + 1) * (3 * c) * (r ^ 4 * Real.exp (-c * r)) := by
    intro r hr
    have hr1 : 1 ≤ r ^ 4 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ r)
    have hpow : (4600 + r) ^ 4 ≤ 27 ^ 4 * r ^ 4 := by
      have h := pow_le_pow_left₀ (by linarith) (by linarith : 4600 + r ≤ 27 * r) 4
      linarith only [h, show (27 * r) ^ 4 = 27 ^ 4 * r ^ 4 by ring]
    have hbig : 20000 * Real.exp 11 * (4600 + r) ^ 4 + 1 ≤
        (20000 * Real.exp 11 * 27 ^ 4 + 1) * r ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 20000 * Real.exp 11)
      linarith only [h1, hr1]
    have hmul := mul_le_mul_of_nonneg_right hbig (by positivity : 0 ≤ 3 * c * Real.exp (-c * r))
    linarith only [hmul, show (20000 * Real.exp 11 * 27 ^ 4 + 1) * r ^ 4 *
      (3 * c * Real.exp (-c * r)) =
      (20000 * Real.exp 11 * 27 ^ 4 + 1) * (3 * c) * (r ^ 4 * Real.exp (-c * r)) by ring]
  have hr4_exp : ∀ r : ℝ, 0 ≤ r →
      r ^ 4 * Real.exp (-c * r) ≤ 160 ^ 4 * Real.exp (-(365 / 1000 : ℝ) * r) := by
    intro r hr
    have hexp_ge : r / 160 ≤ Real.exp (r / 160) := by linarith only [Real.add_one_le_exp (r / 160)]
    have hpow4 : (r / 160) ^ 4 ≤ Real.exp (r / 160) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hexp_ge 4
    have hexp4 : Real.exp (r / 160) ^ 4 = Real.exp ((1 / 40 : ℝ) * r) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have hr4 : r ^ 4 ≤ 160 ^ 4 * Real.exp ((1 / 40 : ℝ) * r) := by
      rw [hexp4] at hpow4
      rw [show (r / 160) ^ 4 = r ^ 4 / 160 ^ 4 by ring, div_le_iff₀ (by positivity)] at hpow4
      linarith only [hpow4]
    calc r ^ 4 * Real.exp (-c * r)
        ≤ 160 ^ 4 * Real.exp ((1 / 40 : ℝ) * r) * Real.exp (-c * r) :=
          mul_le_mul_of_nonneg_right hr4 (Real.exp_pos _).le
      _ = 160 ^ 4 * Real.exp ((1 / 40 - c) * r) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 160 ^ 4 * Real.exp (-(365 / 1000 : ℝ) * r) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith only [hc_lo, hr]
  set K : ℝ := (20000 * Real.exp 11 * 27 ^ 4 + 1) * (3 * c) * 160 ^ 4
  have hint_dom : IntegrableOn (fun r : ℝ ↦ K * Real.exp (-(365 / 1000 : ℝ) * r))
      (Ioi 180) volume :=
    ((integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 365 / 1000)).integrableOn.congr_fun
      (fun r hr ↦ by simp [abs_of_pos (lt_trans (by norm_num) (hr : 180 < r))])
      measurableSet_Ioi).const_mul K
  have hpt : ∀ r : ℝ, 180 ≤ r →
      (20000 * Real.exp 11 * (4600 + r) ^ 4 + 1) * (3 * c * Real.exp (-c * r)) ≤
      K * Real.exp (-(365 / 1000 : ℝ) * r) := fun r hr ↦
    (h4600 r hr).trans (by
      have h := mul_le_mul_of_nonneg_left (hr4_exp r (by linarith)) (by positivity :
        0 ≤ (20000 * Real.exp 11 * 27 ^ 4 + 1) * (3 * c))
      linarith only [h, show K * Real.exp (-(365 / 1000 : ℝ) * r) =
        (20000 * Real.exp 11 * 27 ^ 4 + 1) * (3 * c) *
          (160 ^ 4 * Real.exp (-(365 / 1000 : ℝ) * r)) by simp only [K]; ring])
  have hint_lhs : IntegrableOn (fun r : ℝ ↦
      (20000 * Real.exp 11 * (4600 + r) ^ 4 + 1) * (3 * c * Real.exp (-c * r)))
      (Ioi 180) volume := by
    refine hint_dom.mono' ?_ ?_
    · exact (((continuous_const.add continuous_id).pow 4 |>.const_mul _ |>.add
        continuous_const).mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt r (le_of_lt hr)
  have hint_le : ∫ r : ℝ in Ioi (180 : ℝ),
        (20000 * Real.exp 11 * (4600 + r) ^ 4 + 1) * (3 * c * Real.exp (-c * r)) ≤
      K * (Real.exp (-(365 / 1000 : ℝ) * 180) / (365 / 1000)) := by
    calc ∫ r : ℝ in Ioi (180 : ℝ),
          (20000 * Real.exp 11 * (4600 + r) ^ 4 + 1) * (3 * c * Real.exp (-c * r))
        ≤ ∫ r : ℝ in Ioi (180 : ℝ), K * Real.exp (-(365 / 1000 : ℝ) * r) :=
          MeasureTheory.setIntegral_mono_on hint_lhs hint_dom measurableSet_Ioi
            fun r hr ↦ hpt r (le_of_lt hr)
      _ = K * ∫ r : ℝ in Ioi (180 : ℝ), Real.exp (-(365 / 1000 : ℝ) * r) :=
          MeasureTheory.integral_const_mul _ _
      _ = K * (Real.exp (-(365 / 1000 : ℝ) * 180) / (365 / 1000)) := by
          rw [integral_exp_neg_Ioi_tail (by norm_num : (0 : ℝ) < 365 / 1000)]
  have hexp3 : (20 : ℝ) ≤ Real.exp 3 := by
    have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h3]
    have hp := pow_le_pow_left₀ (by norm_num) he1 3
    linarith only [hp, show ((2718 / 1000 : ℝ) ^ 3) = 20079290232 / 1000000000 by norm_num]
  have hexp54 : (20 : ℝ) ^ 18 ≤ Real.exp 54 := by
    have h : Real.exp 54 = Real.exp 3 ^ 18 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h]; exact pow_le_pow_left₀ (by norm_num) hexp3 18
  have hexp_neg : Real.exp 11 * Real.exp (-(365 / 1000 : ℝ) * 180) ≤ 1 / (20 : ℝ) ^ 18 := by
    rw [← Real.exp_add]
    have h1 : Real.exp (11 + -(365 / 1000 : ℝ) * 180) ≤ Real.exp (-54) :=
      Real.exp_le_exp.mpr (by norm_num)
    rw [Real.exp_neg] at h1
    rw [← one_div] at h1; exact h1.trans (one_div_le_one_div_of_le (by positivity) hexp54)
  have h1_le_exp11 : (1 : ℝ) ≤ Real.exp 11 := Real.one_le_exp (by norm_num)
  have hK_le : (1 / π) * K ≤ (3 / 8) * (20000 * 27 ^ 4 + 1) * 160 ^ 4 * Real.exp 11 := by
    have hc_pi : (1 / π) * (3 * c) = 3 / 8 := by simp only [c]; field_simp [Real.pi_pos.ne']
    have hrew : (1 / π) * K = (3 / 8) * (20000 * Real.exp 11 * 27 ^ 4 + 1) * 160 ^ 4 := by
      simp only [K]; linear_combination (20000 * Real.exp 11 * 27 ^ 4 + 1) * 160 ^ 4 * hc_pi
    rw [hrew]
    nlinarith [h1_le_exp11]
  calc (1 / π) * ∫ r : ℝ in Ioi (180 : ℝ),
        (20000 * Real.exp 11 * (4600 + r) ^ 4 + 1) * (3 * c * Real.exp (-c * r))
      ≤ (1 / π) * (K * (Real.exp (-(365 / 1000 : ℝ) * 180) / (365 / 1000))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ((1 / π) * K) * Real.exp (-(365 / 1000 : ℝ) * 180) / (365 / 1000) := by ring
    _ ≤ ((3 / 8) * (20000 * 27 ^ 4 + 1) * 160 ^ 4 * Real.exp 11) *
          Real.exp (-(365 / 1000 : ℝ) * 180) / (365 / 1000) := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le) (by norm_num)
    _ = ((3 / 8) * (20000 * 27 ^ 4 + 1) * 160 ^ 4 / (365 / 1000)) *
          (Real.exp 11 * Real.exp (-(365 / 1000 : ℝ) * 180)) := by ring
    _ ≤ ((3 / 8) * (20000 * 27 ^ 4 + 1) * 160 ^ 4 / (365 / 1000)) * (1 / (20 : ℝ) ^ 18) :=
        mul_le_mul_of_nonneg_left hexp_neg (by positivity)
    _ ≤ 1 / 10000 := by norm_num

/-- Elementary exponential bound `1500 ≤ exp (37 / 5)`. -/
private lemma exp_37_div_5_ge : (1500 : ℝ) ≤ Real.exp (37 / 5) := by
  have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he7 : (1094 : ℝ) ≤ Real.exp 7 := by
    have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h7]
    have hp := pow_le_pow_left₀ (by norm_num) he1 7
    have hnum : (1094 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 7 := by norm_num
    linarith only [hp, hnum]
  have he25 : (7 / 5 : ℝ) ≤ Real.exp (2 / 5) := by linarith only [Real.add_one_le_exp (2 / 5 : ℝ)]
  have hsplit : Real.exp (37 / 5) = Real.exp 7 * Real.exp (2 / 5) := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  nlinarith only [he7, he25]

/-- Exact closed-form tail integrals `∫_{1/c}^∞ r^k exp (-c r) dr` for `k = 0, 1, 2`. -/
private lemma integral_pow_exp_neg_Ioi_inv_c {c : ℝ} (hc : 0 < c) :
    (∫ r : ℝ in Ioi (1 / c), Real.exp (-c * r)) = Real.exp (-1) / c ∧
    (∫ r : ℝ in Ioi (1 / c), r * Real.exp (-c * r)) = 2 * Real.exp (-1) / c ^ 2 ∧
    (∫ r : ℝ in Ioi (1 / c), r ^ 2 * Real.exp (-c * r)) = 5 * Real.exp (-1) / c ^ 3 := by
  have hc0 : c ≠ 0 := hc.ne'
  have h0 : (∫ r : ℝ in Ioi (1 / c), Real.exp (-c * r)) = Real.exp (-1) / c := by
    rw [integral_exp_neg_Ioi_tail hc]; congr 2; field_simp [hc0]
  have h2 : (∫ r : ℝ in Ioi (1 / c), r ^ 2 * Real.exp (-c * r)) = 5 * Real.exp (-1) / c ^ 3 := by
    rw [integral_sq_mul_exp_neg_Ioi_tail hc (by positivity : (0 : ℝ) ≤ 1 / c)]
    have hcm : -c * (1 / c) = -1 := by field_simp [hc0]
    rw [hcm]; field_simp [hc0]; ring
  have h1 : (∫ r : ℝ in Ioi (1 / c), r * Real.exp (-c * r)) = 2 * Real.exp (-1) / c ^ 2 := by
    let F : ℝ → ℝ := fun r ↦ -((c * r + 1) / c ^ 2) * Real.exp (-c * r)
    have hderiv : ∀ r ∈ Ici (1 / c), HasDerivAt F (r * Real.exp (-c * r)) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -((c * x + 1) / c ^ 2)) (-(1 / c)) r := by
        have ha : HasDerivAt (fun x : ℝ ↦ c * x + 1) c r := by
          simpa using (hasDerivAt_id r |>.const_mul c).add_const 1
        have hb := (ha.div_const (c ^ 2)).neg
        convert hb using 1; field_simp [hc0]
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x)) (Real.exp (-c * r) * (-c)) r := by
        have := (hasDerivAt_id r |>.const_mul (-c)).exp
        simpa [mul_comm] using this
      convert h1.mul h2 using 1; field_simp [hc0]; ring
    have htend : Tendsto F atTop (𝓝 0) := by
      have h0' : Tendsto (fun r : ℝ ↦ Real.exp (-c * r)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)))
      have h1' : Tendsto (fun r : ℝ ↦ r * Real.exp (-c * r)) atTop (𝓝 0) := by
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := h.comp (tendsto_id.const_mul_atTop hc)
        have heq : (fun r : ℝ ↦ r * Real.exp (-c * r)) =
            fun r : ℝ ↦ (1 / c) * ((c * r) ^ 1 * Real.exp (-(c * r))) := by
          ext r; rw [pow_one, neg_mul]; field_simp [hc0]
        rw [heq]; simpa using hcomp.const_mul (1 / c)
      have heqF : F = fun r : ℝ ↦
          (-(1 / c)) * (r * Real.exp (-c * r)) + (-(1 / c ^ 2)) * Real.exp (-c * r) := by
        ext r; simp only [F]; field_simp [hc0]; ring
      rw [heqF]
      have hlim := (h1'.const_mul (-(1 / c))).add (h0'.const_mul (-(1 / c ^ 2)))
      simpa only [mul_zero, add_zero] using hlim
    have hint : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-c * r)) (Ioi (1 / c)) volume := by
      have h := (integrable_add_abs_pow_mul_exp_neg hc
        (by norm_num : (0 : ℝ) ≤ 0) 1).integrableOn (s := Ioi (1 / c))
      refine h.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
      have hrp : 0 < r := lt_trans (by positivity) hr
      simp [abs_of_pos hrp]
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    rw [hval]
    simp only [F]
    have hcm : -c * (1 / c) = -1 := by field_simp [hc0]
    have hcc : c * (1 / c) = 1 := by field_simp [hc0]
    rw [hcm, hcc]; ring
  exact ⟨h0, h1, h2⟩

/-- Unified main-line error integral bound for `horizRatio z (a + v * I) - 1` when `z = x + 9019*I`,
`-1 ≤ x ≤ 2`, `1/2 ≤ a ≤ 2`, `1 ≤ x + a ≤ 5/2`, and `‖horizLogRem z (a + v*I)‖` satisfies a
quadratic upper bound on `|v| ≤ 180`. -/
theorem norm_horiz_main_err_le {x a y a1 a0 : ℝ}
    (hx_lo : -1 ≤ x) (hx_hi : x ≤ 2) (ha_lo : 1 / 2 ≤ a) (ha_hi : a ≤ 2)
    (hxa_lo : 1 ≤ x + a) (hxa_hi : x + a ≤ 5 / 2)
    (ha1_lo : 0 ≤ a1) (ha1_hi : a1 ≤ 3) (ha0_lo : 0 ≤ a0) (ha0_hi : a0 ≤ 23)
    (hR : ∀ v : ℝ, |v| ≤ 180 →
      ‖horizLogRem ((x : ℂ) + (9019 : ℂ) * I) ((a : ℂ) + (v : ℂ) * I)‖ ≤
        ((51 / 100 : ℝ) * |v| ^ 2 + a1 * |v| + a0) / 4500) :
    let z : ℂ := (x : ℂ) + (9019 : ℂ) * I
    let c : ℝ := π / 8
    ‖((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ,
        (horizRatio z ((a : ℂ) + (v : ℂ) * I) - 1) *
          Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
          ratKernel 8 ((a : ℂ) + (v : ℂ) * I)‖ ≤
      ((11 / 10 : ℝ) / (π * 4500) *
        ((12 / 5 : ℝ) * ((51 / 100 : ℝ) / (3 * c ^ 3) + a1 / (2 * c ^ 2) + a0 / c) +
          (111 / 100 : ℝ) * (5 * (51 / 100 : ℝ) / c ^ 2 + 2 * a1 / c + a0)) +
        16 / 10000) * Real.exp (y * a) := by
  intro z c
  have hc_pos : 0 < c := by positivity
  have hc_lo : (3925 / 10000 : ℝ) ≤ c := by simp only [c]; linarith only [Real.pi_gt_d2]
  have hinv_c : 1 / c = 8 / π := by simp only [c]; field_simp [Real.pi_pos.ne']
  -- Split majorant into three nonnegative even pieces p1, p2, p3 on r = |v| ≥ 0:
  let q : ℝ → ℝ := fun r ↦ ((51 / 100 : ℝ) * r ^ 2 + a1 * r + a0) / 4500
  let p1a : ℝ → ℝ := fun r ↦
    if r ≤ 1 / c then (11 / 10 : ℝ) * q r * (12 / 5) else 0
  let p1b : ℝ → ℝ := fun r ↦
    if 1 / c < r then (11 / 10 : ℝ) * q r * (3 * c * Real.exp (-c * r)) else 0
  let p2 : ℝ → ℝ := fun r ↦
    if 20 < r then 2 * (3 * c * Real.exp (-(37 / 100 : ℝ) * r)) else 0
  let p3 : ℝ → ℝ := fun r ↦
    if 180 < r then (20000 * Real.exp 11 * (4600 + r) ^ 4 + 1) * (3 * c * Real.exp (-c * r))
    else 0
  have hp_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ p1a r ∧ 0 ≤ p1b r ∧ 0 ≤ p2 r ∧ 0 ≤ p3 r := fun r hr ↦ by
    have hq_nn : 0 ≤ q r := by simp only [q]; positivity
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [p1a, p1b, p2, p3] <;> split_ifs <;> positivity
  -- Integrability of each piece composed with abs:
  have hint_p1a : Integrable (fun v : ℝ ↦ p1a |v|) volume := by
    have hsupp : ∀ v : ℝ, (1 / c) < |v| → p1a |v| = 0 := fun v hv ↦ by
      simp only [p1a, not_le.mpr hv, ↓reduceIte]
    have hdom : Integrable (fun v : ℝ ↦ (11 / 10 : ℝ) * q (1 / c) * (12 / 5) *
        Real.exp (-c * |v|) * Real.exp 1) volume :=
      (((integrable_exp_neg_mul_abs hc_pos).const_mul _).mul_const _)
    refine hdom.mono' ?_ ?_
    · have hmeas : Measurable (fun v : ℝ ↦ p1a |v|) :=
        Measurable.ite (measurableSet_Iic.preimage continuous_abs.measurable)
          (((continuous_abs.pow 2 |>.const_mul _ |>.add (continuous_abs.const_mul _) |>.add
            continuous_const).div_const _ |>.const_mul _ |>.mul_const _).measurable)
          measurable_const
      exact hmeas.aestronglyMeasurable
    · filter_upwards with v
      rw [Real.norm_of_nonneg (hp_nn |v| (abs_nonneg v)).1]
      by_cases h : |v| ≤ 1 / c
      · simp only [p1a, h, ↓reduceIte]
        have hqv : q |v| ≤ q (1 / c) := by
          simp only [q]
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          have hsq := pow_le_pow_left₀ (abs_nonneg v) h 2
          nlinarith only [hsq, h, ha1_lo]
        have hexp : 1 ≤ Real.exp (-c * |v|) * Real.exp 1 := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by
            have : c * |v| ≤ 1 := by
              have := mul_le_mul_of_nonneg_left h hc_pos.le
              rwa [mul_one_div_cancel hc_pos.ne'] at this
            linarith only [this])
        have h1 : (11 / 10 : ℝ) * q |v| * (12 / 5) ≤ (11 / 10 : ℝ) * q (1 / c) * (12 / 5) := by
          nlinarith only [hqv]
        have hnn : 0 ≤ (11 / 10 : ℝ) * q (1 / c) * (12 / 5) := by simp only [q]; positivity
        nlinarith only [h1, hexp, hnn]
      · simp only [p1a, h, ↓reduceIte]; simp only [q]; positivity
  have hint_pow : ∀ k : ℕ, Integrable (fun v : ℝ ↦ |v| ^ k * Real.exp (-c * |v|)) volume :=
    fun k ↦ by
      simpa using integrable_add_abs_pow_mul_exp_neg hc_pos (le_refl (0 : ℝ)) k
  have hint_p1b : Integrable (fun v : ℝ ↦ p1b |v|) volume := by
    have hdom : Integrable (fun v : ℝ ↦
        (11 / 10 : ℝ) * q |v| * (3 * c * Real.exp (-c * |v|))) volume := by
      have heq : (fun v : ℝ ↦ (11 / 10 : ℝ) * q |v| * (3 * c * Real.exp (-c * |v|))) =
          fun v : ℝ ↦
            ((11 / 10 : ℝ) * (51 / 100) / 4500 * (3 * c)) * (|v| ^ 2 * Real.exp (-c * |v|)) +
            ((11 / 10 : ℝ) * a1 / 4500 * (3 * c)) * (|v| ^ 1 * Real.exp (-c * |v|)) +
            ((11 / 10 : ℝ) * a0 / 4500 * (3 * c)) * (|v| ^ 0 * Real.exp (-c * |v|)) := by
        ext v; simp only [q, pow_zero, pow_one]; ring
      rw [heq]
      exact (((hint_pow 2).const_mul _).add ((hint_pow 1).const_mul _)).add
        ((hint_pow 0).const_mul _)
    refine hdom.mono' ?_ ?_
    · have hmeas : Measurable (fun v : ℝ ↦ p1b |v|) :=
        Measurable.ite (measurableSet_Ioi.preimage continuous_abs.measurable)
          (((continuous_abs.pow 2 |>.const_mul _ |>.add (continuous_abs.const_mul _) |>.add
            continuous_const).div_const _ |>.const_mul _ |>.mul
            ((Real.continuous_exp.comp (continuous_abs.const_mul (-c))).const_mul _)).measurable)
          measurable_const
      exact hmeas.aestronglyMeasurable
    · filter_upwards with v
      rw [Real.norm_of_nonneg (hp_nn |v| (abs_nonneg v)).2.1]
      dsimp only [p1b]; split_ifs
      · exact le_rfl
      · simp only [q]; positivity
  have hint_p2 : Integrable (fun v : ℝ ↦ p2 |v|) volume := by
    have hdom : Integrable (fun v : ℝ ↦ 2 * (3 * c * Real.exp (-(37 / 100 : ℝ) * |v|))) volume :=
      ((integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 37 / 100)).const_mul _).const_mul _
    refine hdom.mono' ?_ ?_
    · have hmeas : Measurable (fun v : ℝ ↦ p2 |v|) :=
        Measurable.ite (measurableSet_Ioi.preimage continuous_abs.measurable)
          (((Real.continuous_exp.comp
            (continuous_abs.const_mul (-(37 / 100 : ℝ)))).const_mul _ |>.const_mul _).measurable)
          measurable_const
      exact hmeas.aestronglyMeasurable
    · filter_upwards with v
      rw [Real.norm_of_nonneg (hp_nn |v| (abs_nonneg v)).2.2.1]
      dsimp only [p2]; split_ifs
      · exact le_rfl
      · positivity
  have hint_p3 : Integrable (fun v : ℝ ↦ p3 |v|) volume := by
    have hdom : Integrable (fun v : ℝ ↦
        (20000 * Real.exp 11 * (|v| + 4600) ^ 4 + 1) * (3 * c * Real.exp (-c * |v|))) volume := by
      have heq : (fun v : ℝ ↦
          (20000 * Real.exp 11 * (|v| + 4600) ^ 4 + 1) * (3 * c * Real.exp (-c * |v|))) =
          fun v : ℝ ↦
            (20000 * Real.exp 11 * (3 * c)) * ((|v| + 4600) ^ 4 * Real.exp (-c * |v|)) +
            (3 * c) * Real.exp (-c * |v|) := by ext v; ring
      rw [heq]
      exact ((integrable_add_abs_pow_mul_exp_neg hc_pos (by norm_num) 4).const_mul _).add
        ((integrable_exp_neg_mul_abs hc_pos).const_mul _)
    refine hdom.mono' ?_ ?_
    · have hmeas : Measurable (fun v : ℝ ↦ p3 |v|) :=
        Measurable.ite (measurableSet_Ioi.preimage continuous_abs.measurable)
          ((((continuous_const.add continuous_abs).pow 4 |>.const_mul _ |>.add
            continuous_const).mul
            ((Real.continuous_exp.comp (continuous_abs.const_mul (-c))).const_mul _)).measurable)
          measurable_const
      exact hmeas.aestronglyMeasurable
    · filter_upwards with v
      rw [Real.norm_of_nonneg (hp_nn |v| (abs_nonneg v)).2.2.2]
      dsimp only [p3]; split_ifs
      · simp [add_comm]
      · positivity
  -- Pointwise norm bound on the integrand:
  have hpoint : ∀ v : ℝ,
      ‖(horizRatio z ((a : ℂ) + (v : ℂ) * I) - 1) *
          Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
          ratKernel 8 ((a : ℂ) + (v : ℂ) * I)‖ ≤
        Real.exp (y * a) * (p1a |v| + p1b |v| + p2 |v| + p3 |v|) := by
    intro v
    set w : ℂ := (a : ℂ) + (v : ℂ) * I
    have hexp_ya : ‖Complex.exp ((y : ℂ) * w)‖ = Real.exp (y * a) := by
      rw [Complex.norm_exp]; congr 1; simp [w]
    rw [norm_mul, norm_mul, hexp_ya]
    have hnn := hp_nn |v| (abs_nonneg v)
    have hrat := norm_ratKernel_8_le (a := a) (v := v) (Or.inl ⟨ha_lo, ha_hi⟩)
    suffices hcore : ‖horizRatio z w - 1‖ * ‖ratKernel 8 w‖ ≤
        p1a |v| + p1b |v| + p2 |v| + p3 |v| by
      have := mul_le_mul_of_nonneg_left hcore (Real.exp_pos (y * a)).le
      linarith only [this, show ‖horizRatio z w - 1‖ * Real.exp (y * a) * ‖ratKernel 8 w‖ =
        Real.exp (y * a) * (‖horizRatio z w - 1‖ * ‖ratKernel 8 w‖) by ring]
    by_cases hv20 : |v| ≤ 20
    · have hv180 : |v| ≤ 180 := by linarith only [hv20]
      have hzw_slit : (z + w) / 2 ∈ Complex.slitPlane := Or.inl (by simp [z, w]; linarith)
      have hz_slit : z / 2 ∈ Complex.slitPlane := Or.inr (by simp [z])
      rw [horizRatio_eq_exp hzw_slit hz_slit]
      have hRbd := hR v hv180
      have hq_le : q |v| ≤ 1 / 10 := by
        simp only [q]
        have hsq : |v| ^ 2 ≤ 400 := by nlinarith [abs_nonneg v, hv20]
        nlinarith only [hsq, hv20, abs_nonneg v, ha1_hi, ha0_hi]
      have hR10 : ‖horizLogRem z w‖ ≤ 1 / 10 := by
        change ‖horizLogRem z w‖ ≤ q |v| at hRbd; linarith only [hRbd, hq_le]
      have hexp_sub : ‖Complex.exp (horizLogRem z w) - 1‖ ≤ (11 / 10 : ℝ) * q |v| := by
        have h1 := norm_exp_sub_one_sub_le (horizLogRem z w)
        have hre_le : max 0 (horizLogRem z w).re ≤ 1 / 10 := by
          refine max_le (by norm_num) ?_
          exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hR10
        have hexp2 : Real.exp (max 0 (horizLogRem z w).re) ≤ 2 := by
          have ha := Real.exp_le_exp.mpr hre_le
          have hb : Real.exp (1 / 10 : ℝ) ≤ 2 := by
            have h10 : Real.exp (1 / 10 : ℝ) ^ 10 = Real.exp 1 := by
              rw [← Real.exp_natCast_mul]; norm_num
            have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
            by_contra hlt; push Not at hlt
            have hp := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 10 ≠ 0)
            linarith only [hp, h10, he1, show (2 : ℝ) ^ 10 = 1024 by norm_num]
          linarith only [ha, hb]
        have h1' : ‖Complex.exp (horizLogRem z w) - 1 - horizLogRem z w‖ ≤
            ‖horizLogRem z w‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hexp2
            (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖horizLogRem z w‖ ^ 2)
          linarith only [h1, this]
        have h2 := norm_add_le (Complex.exp (horizLogRem z w) - 1 - horizLogRem z w)
          (horizLogRem z w)
        rw [sub_add_cancel] at h2
        have hsq : ‖horizLogRem z w‖ ^ 2 ≤ (1 / 10 : ℝ) * ‖horizLogRem z w‖ := by
          nlinarith [norm_nonneg (horizLogRem z w), hR10]
        have h3 : ‖Complex.exp (horizLogRem z w) - 1‖ ≤ (11 / 10 : ℝ) * ‖horizLogRem z w‖ := by
          linarith only [h1', h2, hsq]
        change ‖horizLogRem z w‖ ≤ q |v| at hRbd
        linarith only [h3, hRbd]
      by_cases hvc : |v| ≤ 1 / c
      · have hprod : ‖Complex.exp (horizLogRem z w) - 1‖ * ‖ratKernel 8 w‖ ≤ p1a |v| := by
          simp only [p1a, hvc, ↓reduceIte]
          exact mul_le_mul hexp_sub hrat.1 (norm_nonneg _) (by simp only [q]; positivity)
        linarith only [hprod, hnn.2.1, hnn.2.2.1, hnn.2.2.2]
      · have hvc_gt : 1 / c < |v| := not_le.mp hvc
        have hrat2 := hrat.2 (by linarith only [hvc_gt, hinv_c])
        have hprod : ‖Complex.exp (horizLogRem z w) - 1‖ * ‖ratKernel 8 w‖ ≤ p1b |v| := by
          simp only [p1b, hvc_gt, ↓reduceIte]
          exact mul_le_mul hexp_sub hrat2 (norm_nonneg _) (by simp only [q]; positivity)
        linarith only [hprod, hnn.1, hnn.2.2.1, hnn.2.2.2]
    · have hv20_gt : 20 < |v| := not_le.mp hv20
      have h8pi : 8 / π ≤ |v| := by
        have : 8 / π ≤ 3 := by rw [div_le_iff₀ Real.pi_pos]; linarith only [Real.pi_gt_d2]
        linarith only [this, hv20_gt]
      have hrat2 := hrat.2 h8pi
      by_cases hv180 : |v| ≤ 180
      · have hzw_slit : (z + w) / 2 ∈ Complex.slitPlane := Or.inl (by simp [z, w]; linarith)
        have hz_slit : z / 2 ∈ Complex.slitPlane := Or.inr (by simp [z])
        rw [horizRatio_eq_exp hzw_slit hz_slit]
        have hRbd := hR v hv180
        have hRlin : ‖horizLogRem z w‖ ≤ (22 / 1000 : ℝ) * |v| := by
          have hsq : |v| ^ 2 ≤ 180 * |v| := by nlinarith [abs_nonneg v, hv180]
          nlinarith only [hRbd, hsq, hv20_gt, ha1_hi, ha0_hi]
        have hexp_bd : ‖Complex.exp (horizLogRem z w) - 1‖ ≤
            2 * Real.exp ((22 / 1000 : ℝ) * |v|) := by
          have htri := norm_sub_le (Complex.exp (horizLogRem z w)) 1
          rw [Complex.norm_exp, norm_one] at htri
          have hre : (horizLogRem z w).re ≤ (22 / 1000 : ℝ) * |v| :=
            (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hRlin)
          have he1 : Real.exp (horizLogRem z w).re ≤ Real.exp ((22 / 1000 : ℝ) * |v|) :=
            Real.exp_le_exp.mpr hre
          have he2 : (1 : ℝ) ≤ Real.exp ((22 / 1000 : ℝ) * |v|) :=
            Real.one_le_exp (by positivity)
          linarith only [htri, he1, he2]
        have hprod : ‖Complex.exp (horizLogRem z w) - 1‖ * ‖ratKernel 8 w‖ ≤ p2 |v| := by
          simp only [p2, hv20_gt, ↓reduceIte]
          calc ‖Complex.exp (horizLogRem z w) - 1‖ * ‖ratKernel 8 w‖
              ≤ (2 * Real.exp ((22 / 1000 : ℝ) * |v|)) * (3 * c * Real.exp (-c * |v|)) :=
                mul_le_mul hexp_bd hrat2 (norm_nonneg _) (by positivity)
            _ = 2 * (3 * c * Real.exp (((22 / 1000 : ℝ) - c) * |v|)) := by
                have he : Real.exp ((22 / 1000 : ℝ) * |v|) * Real.exp (-c * |v|) =
                    Real.exp (((22 / 1000 : ℝ) - c) * |v|) := by
                  rw [← Real.exp_add]; congr 1; ring
                rw [show (2 * Real.exp ((22 / 1000 : ℝ) * |v|)) *
                  (3 * c * Real.exp (-c * |v|)) =
                  2 * (3 * c * (Real.exp ((22 / 1000 : ℝ) * |v|) *
                    Real.exp (-c * |v|))) by ring, he]
            _ ≤ 2 * (3 * c * Real.exp (-(37 / 100 : ℝ) * |v|)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr ?_) (by positivity)) (by norm_num)
                nlinarith only [hc_lo, abs_nonneg v]
        linarith only [hprod, hnn.1, hnn.2.1, hnn.2.2.2]
      · have hv180_gt : 180 < |v| := not_le.mp hv180
        have hcrude := norm_horizRatio_crude_le (x := x) (a := a) (v := v)
          hx_lo hx_hi (by linarith only [ha_lo]) hxa_lo (by linarith only [hxa_hi])
        dsimp only at hcrude
        have hsub1 : ‖horizRatio z w - 1‖ ≤ 20000 * Real.exp 11 * (4600 + |v|) ^ 4 + 1 := by
          have := norm_sub_le (horizRatio z w) 1
          rw [norm_one] at this; linarith only [this, hcrude]
        have hprod : ‖horizRatio z w - 1‖ * ‖ratKernel 8 w‖ ≤ p3 |v| := by
          simp only [p3, hv180_gt, ↓reduceIte]
          exact mul_le_mul hsub1 hrat2 (norm_nonneg _) (by positivity)
        linarith only [hprod, hnn.1, hnn.2.1, hnn.2.2.1]
  -- Apply norm_integral_le_of_norm_le and evaluate the 4 explicit integrals on (0, ∞):
  have hint_sum : Integrable (fun v : ℝ ↦
      Real.exp (y * a) * (p1a |v| + p1b |v| + p2 |v| + p3 |v|)) volume := by
    have h12 : Integrable (fun v : ℝ ↦ p1a |v| + p1b |v|) volume := hint_p1a.add hint_p1b
    have h123 : Integrable (fun v : ℝ ↦ p1a |v| + p1b |v| + p2 |v|) volume := h12.add hint_p2
    have h1234 : Integrable (fun v : ℝ ↦ p1a |v| + p1b |v| + p2 |v| + p3 |v|) volume :=
      h123.add hint_p3
    exact h1234.const_mul _
  have hnorm_int := MeasureTheory.norm_integral_le_of_norm_le hint_sum
    (Filter.Eventually.of_forall hpoint)
  have h2pi : ‖((2 * π : ℝ) : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, h2pi]
  have hsplit_int : ∫ v : ℝ, Real.exp (y * a) * (p1a |v| + p1b |v| + p2 |v| + p3 |v|) =
      Real.exp (y * a) * (2 * (∫ r : ℝ in Ioi (0 : ℝ), p1a r) +
        2 * (∫ r : ℝ in Ioi (0 : ℝ), p1b r) +
        2 * (∫ r : ℝ in Ioi (0 : ℝ), p2 r) +
        2 * (∫ r : ℝ in Ioi (0 : ℝ), p3 r)) := by
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have h12 : Integrable (fun v : ℝ ↦ p1a |v| + p1b |v|) volume := hint_p1a.add hint_p1b
    have h123 : Integrable (fun v : ℝ ↦ p1a |v| + p1b |v| + p2 |v|) volume := h12.add hint_p2
    rw [MeasureTheory.integral_add h123 hint_p3, MeasureTheory.integral_add h12 hint_p2,
      MeasureTheory.integral_add hint_p1a hint_p1b,
      integral_comp_abs, integral_comp_abs, integral_comp_abs, integral_comp_abs]
  -- Evaluate each of the 4 integrals on Ioi 0:
  have hI1a : (1 / π) * (∫ r : ℝ in Ioi (0 : ℝ), p1a r) =
      (11 / 10 : ℝ) / (π * 4500) *
        ((12 / 5 : ℝ) * ((51 / 100 : ℝ) / (3 * c ^ 3) + a1 / (2 * c ^ 2) + a0 / c)) := by
    have heq_set : ∫ r : ℝ in Ioi (0 : ℝ), p1a r =
        ∫ r : ℝ in (0 : ℝ)..(1 / c), (11 / 10 : ℝ) * q r * (12 / 5) := by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / c),
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      by_cases hr0 : 0 < r
      · by_cases hrc : r ≤ 1 / c
        · simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioc, hr0, hrc, and_self, ↓reduceIte, p1a]
        · simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioc, hr0, hrc, and_false, ↓reduceIte, p1a]
      · simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioc, hr0, false_and, ↓reduceIte]
    rw [heq_set]
    have hpoly : ∫ r : ℝ in (0 : ℝ)..(1 / c), (11 / 10 : ℝ) * q r * (12 / 5) =
        (11 / 10 : ℝ) / 4500 * (12 / 5) *
          ((51 / 100 : ℝ) / (3 * c ^ 3) + a1 / (2 * c ^ 2) + a0 / c) := by
      have hrew : (fun r : ℝ ↦ (11 / 10 : ℝ) * q r * (12 / 5)) =
          fun r : ℝ ↦ ((11 / 10 : ℝ) / 4500 * (12 / 5)) *
            ((51 / 100 : ℝ) * r ^ 2 + a1 * r + a0) := by
        ext r; simp only [q]; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      congr 1
      have hi2 : IntervalIntegrable (fun r : ℝ ↦ (51 / 100 : ℝ) * r ^ 2) volume 0 (1 / c) :=
        (continuous_id.pow 2 |>.const_mul _).intervalIntegrable _ _
      have hi1 : IntervalIntegrable (fun r : ℝ ↦ a1 * r) volume 0 (1 / c) :=
        (continuous_id.const_mul _).intervalIntegrable _ _
      have hi0 : IntervalIntegrable (fun _ : ℝ ↦ a0) volume 0 (1 / c) :=
        continuous_const.intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi2.add hi1) hi0,
        intervalIntegral.integral_add hi2 hi1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, integral_pow, integral_id]
      simp only [zero_pow (by norm_num : 2 + 1 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
        sub_zero, smul_eq_mul, div_pow, one_pow]
      field_simp [hc_pos.ne']
      ring
    rw [hpoly]; ring
  have hI1b : (1 / π) * (∫ r : ℝ in Ioi (0 : ℝ), p1b r) ≤
      (11 / 10 : ℝ) / (π * 4500) *
        ((111 / 100 : ℝ) * (5 * (51 / 100 : ℝ) / c ^ 2 + 2 * a1 / c + a0)) := by
    have heq_set : ∫ r : ℝ in Ioi (0 : ℝ), p1b r =
        ∫ r : ℝ in Ioi (1 / c), (11 / 10 : ℝ) * q r * (3 * c * Real.exp (-c * r)) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      by_cases hrc : 1 / c < r
      · have hr0 : 0 < r := lt_trans (by positivity) hrc
        simp only [Set.indicator, Set.mem_Ioi, hr0, hrc, ↓reduceIte, p1b]
      · simp only [Set.indicator, Set.mem_Ioi, hrc, ↓reduceIte, p1b, ite_self]
    rw [heq_set]
    have hIk : ∀ k : ℕ, IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-c * r))
        (Ioi (1 / c)) volume := fun k ↦
      (hint_pow k).integrableOn.congr_fun
        (fun r hr ↦ by simp [abs_of_pos (lt_trans (by positivity) (hr : 1 / c < r))])
        measurableSet_Ioi
    have hsplit_q : ∫ r : ℝ in Ioi (1 / c),
          (11 / 10 : ℝ) * q r * (3 * c * Real.exp (-c * r)) =
        (11 / 10 : ℝ) / 4500 * (3 * c) *
          ((51 / 100 : ℝ) * (∫ r : ℝ in Ioi (1 / c), r ^ 2 * Real.exp (-c * r)) +
            a1 * (∫ r : ℝ in Ioi (1 / c), r * Real.exp (-c * r)) +
            a0 * (∫ r : ℝ in Ioi (1 / c), Real.exp (-c * r))) := by
      let g2 : ℝ → ℝ := fun r ↦ (51 / 100 : ℝ) * (r ^ 2 * Real.exp (-c * r))
      let g1 : ℝ → ℝ := fun r ↦ a1 * (r ^ 1 * Real.exp (-c * r))
      let g0 : ℝ → ℝ := fun r ↦ a0 * (r ^ 0 * Real.exp (-c * r))
      have hg : (fun r : ℝ ↦ (11 / 10 : ℝ) * q r * (3 * c * Real.exp (-c * r))) =
          fun r : ℝ ↦ ((11 / 10 : ℝ) / 4500 * (3 * c)) * ((g2 r + g1 r) + g0 r) := by
        ext r; simp only [q, g2, g1, g0, pow_zero, pow_one]; ring
      have hg2 : IntegrableOn g2 (Ioi (1 / c)) volume := (hIk 2).const_mul _
      have hg1 : IntegrableOn g1 (Ioi (1 / c)) volume := (hIk 1).const_mul _
      have hg0 : IntegrableOn g0 (Ioi (1 / c)) volume := (hIk 0).const_mul _
      have hg21 : IntegrableOn (fun r ↦ g2 r + g1 r) (Ioi (1 / c)) volume := hg2.add hg1
      rw [hg, MeasureTheory.integral_const_mul, MeasureTheory.integral_add hg21 hg0,
        MeasureTheory.integral_add hg2 hg1]
      simp only [g2, g1, g0, pow_zero, pow_one, one_mul, MeasureTheory.integral_const_mul]
    rw [hsplit_q]
    have hvals := integral_pow_exp_neg_Ioi_inv_c hc_pos
    rw [hvals.1, hvals.2.1, hvals.2.2]
    have h3e : 3 * Real.exp (-1) ≤ 111 / 100 := by
      rw [Real.exp_neg]
      have he : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have hinv : (Real.exp 1)⁻¹ ≤ 100 / 271 := by
        rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith only [he]
      linarith only [hinv]
    have hrew : (1 / π) * ((11 / 10 : ℝ) / 4500 * (3 * c) *
        ((51 / 100 : ℝ) * (5 * Real.exp (-1) / c ^ 3) +
          a1 * (2 * Real.exp (-1) / c ^ 2) + a0 * (Real.exp (-1) / c))) =
        (11 / 10 : ℝ) / (π * 4500) *
          ((3 * Real.exp (-1)) * (5 * (51 / 100 : ℝ) / c ^ 2 + 2 * a1 / c + a0)) := by
      field_simp [hc_pos.ne', Real.pi_pos.ne']
    rw [hrew]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h3e (by positivity)) (by positivity)
  have hI2 : (1 / π) * (∫ r : ℝ in Ioi (0 : ℝ), p2 r) ≤ 15 / 10000 := by
    have heq_set : ∫ r : ℝ in Ioi (0 : ℝ), p2 r =
        ∫ r : ℝ in Ioi (20 : ℝ), 2 * (3 * c * Real.exp (-(37 / 100 : ℝ) * r)) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      by_cases h20 : 20 < r
      · have hr0 : 0 < r := lt_trans (by norm_num) h20
        simp [Set.indicator, hr0, h20, p2]
      · simp [Set.indicator, h20, p2]
    rw [heq_set]
    have hconst : (fun r : ℝ ↦ 2 * (3 * c * Real.exp (-(37 / 100 : ℝ) * r))) =
        fun r : ℝ ↦ (6 * c) * Real.exp (-(37 / 100 : ℝ) * r) := by ext r; ring
    rw [hconst, MeasureTheory.integral_const_mul,
      integral_exp_neg_Ioi_tail (by norm_num : (0 : ℝ) < 37 / 100)]
    have h6c : (1 / π) * (6 * c) = 3 / 4 := by simp only [c]; field_simp [Real.pi_pos.ne']; ring
    have hexp_inv : Real.exp (-(37 / 100 : ℝ) * 20) ≤ 1 / 1500 := by
      rw [show -(37 / 100 : ℝ) * 20 = -(37 / 5) by norm_num, Real.exp_neg]
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) exp_37_div_5_ge
    calc (1 / π) * (6 * c * (Real.exp (-(37 / 100 : ℝ) * 20) / (37 / 100)))
        = ((1 / π) * (6 * c)) * Real.exp (-(37 / 100 : ℝ) * 20) / (37 / 100) := by ring
      _ = (3 / 4) * Real.exp (-(37 / 100 : ℝ) * 20) / (37 / 100) := by rw [h6c]
      _ ≤ (3 / 4) * (1 / 1500) / (37 / 100) := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_inv (by norm_num)) (by norm_num)
      _ ≤ 15 / 10000 := by norm_num
  have hI3 : (1 / π) * (∫ r : ℝ in Ioi (0 : ℝ), p3 r) ≤ 1 / 10000 := by
    have heq_set : ∫ r : ℝ in Ioi (0 : ℝ), p3 r =
        ∫ r : ℝ in Ioi (180 : ℝ),
          (20000 * Real.exp 11 * (4600 + r) ^ 4 + 1) * (3 * c * Real.exp (-c * r)) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      by_cases h180 : 180 < r
      · have hr0 : 0 < r := lt_trans (by norm_num) h180
        simp [Set.indicator, hr0, h180, p3]
      · simp [Set.indicator, h180, p3]
    rw [heq_set]
    exact horiz_large_v_tail_le
  have htot : (2 * π)⁻¹ * (Real.exp (y * a) *
      (2 * (∫ r : ℝ in Ioi (0 : ℝ), p1a r) + 2 * (∫ r : ℝ in Ioi (0 : ℝ), p1b r) +
        2 * (∫ r : ℝ in Ioi (0 : ℝ), p2 r) + 2 * (∫ r : ℝ in Ioi (0 : ℝ), p3 r))) =
      ((1 / π) * (∫ r : ℝ in Ioi (0 : ℝ), p1a r) +
        (1 / π) * (∫ r : ℝ in Ioi (0 : ℝ), p1b r) +
        (1 / π) * (∫ r : ℝ in Ioi (0 : ℝ), p2 r) +
        (1 / π) * (∫ r : ℝ in Ioi (0 : ℝ), p3 r)) * Real.exp (y * a) := by
    field_simp [Real.pi_pos.ne']
  calc (2 * π)⁻¹ * ‖∫ v : ℝ, (horizRatio z ((a : ℂ) + (v : ℂ) * I) - 1) *
          Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
          ratKernel 8 ((a : ℂ) + (v : ℂ) * I)‖
      ≤ (2 * π)⁻¹ * ∫ v : ℝ, Real.exp (y * a) * (p1a |v| + p1b |v| + p2 |v| + p3 |v|) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = ((1 / π) * (∫ r : ℝ in Ioi (0 : ℝ), p1a r) +
          (1 / π) * (∫ r : ℝ in Ioi (0 : ℝ), p1b r) +
          (1 / π) * (∫ r : ℝ in Ioi (0 : ℝ), p2 r) +
          (1 / π) * (∫ r : ℝ in Ioi (0 : ℝ), p3 r)) * Real.exp (y * a) := by
        rw [hsplit_int, htot]
    _ ≤ ((11 / 10 : ℝ) / (π * 4500) *
          ((12 / 5 : ℝ) * ((51 / 100 : ℝ) / (3 * c ^ 3) + a1 / (2 * c ^ 2) + a0 / c) +
            (111 / 100 : ℝ) * (5 * (51 / 100 : ℝ) / c ^ 2 + 2 * a1 / c + a0)) +
          16 / 10000) * Real.exp (y * a) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        linarith only [hI1a, hI1b, hI2, hI3]


end

end ExplicitPrimeAbundancy
