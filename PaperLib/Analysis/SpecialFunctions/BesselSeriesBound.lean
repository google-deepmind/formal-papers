module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Gamma Monotonicity, Pointwise Bessel Bounds, and Shifted Bessel–Fourier Series

This file develops elementary monotonicity and factorial-shift inequalities for `Real.Gamma`,
pointwise norm estimates and branch-cut connection identities relating `Complex.besselJ`,
`Complex.besselI`, and `Real.besselI 0`, summability and explicit exponential bounds for shifted
integer-lattice Gamma-weighted exponential series, and the analytic and continuity theory of the
shifted Bessel–Fourier series
`Complex.besselShiftSeries ξ α z = ∑' n : ℤ, exp (i n α) i^{-|n - ξ|} J_{|n - ξ|}(z)`.

## Main declarations

* `Real.Gamma_monotoneOn_Ici_two`, `Real.one_le_Gamma_of_two_le`,
  `Real.one_half_le_Gamma_of_mem_Icc`, `Real.factorial_mul_Gamma_le_Gamma_add`,
  `Real.Gamma_three_halves_lt_Gamma_one`: elementary Gamma monotonicity on `[2, ∞)`, lower bounds
  on `[1, 2]` and `[2, ∞)`, factorial-shift lower bound `l! Γ(α + 1) ≤ Γ(α + 1 + l)`, and the
  sharpness witness `Γ(3 / 2) < Γ(1)`.
* `Real.besselI_zero_le_cosh`, `Real.besselI_zero_le_exp`,
  `Complex.norm_besselJ_le_besselI_zero`, `Complex.norm_besselI_le_besselI_zero`,
  `Complex.norm_besselJ_le_exp`, `Complex.norm_besselI_le_exp`: hyperbolic-cosine and exponential
  upper bounds for `Real.besselI 0`, and pointwise norm bounds for `Complex.besselJ` and
  `Complex.besselI` of arbitrary nonnegative real order.
* `Complex.besselI_div_I_eq_cpow_mul_besselJ`:
  complex-order connection identity between `Complex.besselI` and `Complex.besselJ` respecting the
  principal complex power branch cut.
* `Real.summable_rpow_abs_sub_div_Gamma`, `Real.tsum_rpow_abs_sub_div_Gamma_le`,
  `Real.tsum_rpow_abs_sub_div_Gamma_le_linear_exp`: summability and explicit exponential bounds for
  the shifted integer-lattice series `∑' n : ℤ, x ^ |n - ξ| / Γ(|n - ξ| + 1)`.
* `Complex.besselShiftSeries`, `Complex.besselShiftSeries_def`,
  `Complex.summable_norm_besselShiftSeries`, `Complex.summable_besselShiftSeries`,
  `Complex.norm_besselShiftSeries_le`, `Complex.besselShiftSeries_eq_tsum_besselI`,
  `Complex.continuousOn_besselShiftSeries`, `Complex.continuousOn_besselShiftSeries_re_nonneg`,
  `Complex.continuousOn_besselShiftSeries_prod_re_nonneg`,
  `Complex.differentiableOn_besselShiftSeries`, `Complex.besselShiftSeries_zero`,
  `Complex.besselShiftSeries_zero_zero_zero`: shifted Bessel–Fourier series, uniform exponential
  bound, modified-Bessel rewriting, continuity on `slitPlane ∪ {0}` and jointly on
  `ℝ × {z | 0 ≤ z.re}`, holomorphy on `Complex.slitPlane`, and Jacobi–Anger specialization at
  `ξ = 0`.

## References

* Fabrizio Colombo, Elodie Pozzi, Irene Sabadini, Brett D. Wick, *Aharonov-Bohm effect and
  superoscillations*, arXiv:2404.17828 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology Real

/-! ### Elementary Gamma monotonicity and factorial bounds -/

namespace Real

/-- `Real.Gamma` is monotone on `[2, ∞)`. -/
theorem Gamma_monotoneOn_Ici_two : MonotoneOn Gamma (Ici (2 : ℝ)) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hx0 : 0 < x := by linarith [mem_Ici.mp hx]
  have hy0 : 0 < y := by linarith
  have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
  have h2 : (2 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
  have hx_mem : x ∈ Ioi (0 : ℝ) := hx0
  have hy_mem : y ∈ Ioi (0 : ℝ) := hy0
  have h1x : (1 : ℝ) < x := by linarith [mem_Ici.mp hx]
  have h2y : (2 : ℝ) < y := by linarith [mem_Ici.mp hx]
  have h01 : ((log ∘ Gamma) 2 - (log ∘ Gamma) 1) / (2 - 1) = 0 := by
    simp [Gamma_one]
  have hsec1 : ((log ∘ Gamma) 2 - (log ∘ Gamma) 1) / (2 - 1) ≤
      ((log ∘ Gamma) y - (log ∘ Gamma) 1) / (y - 1) :=
    convexOn_log_Gamma.secant_mono h1 h2 hy_mem (by norm_num) (by linarith) h2y.le
  have hsec2 : ((log ∘ Gamma) 1 - (log ∘ Gamma) y) / (1 - y) ≤
      ((log ∘ Gamma) x - (log ∘ Gamma) y) / (x - y) :=
    convexOn_log_Gamma.secant_mono hy_mem h1 hx_mem (by linarith) hlt.ne h1x.le
  have hcomm1 : ((log ∘ Gamma) y - (log ∘ Gamma) 1) / (y - 1) =
      ((log ∘ Gamma) 1 - (log ∘ Gamma) y) / (1 - y) := by
    have hne : y - 1 ≠ 0 := by linarith
    have hne' : 1 - y ≠ 0 := by linarith
    field_simp [hne, hne']
    ring
  have hcomm2 : ((log ∘ Gamma) x - (log ∘ Gamma) y) / (x - y) =
      ((log ∘ Gamma) y - (log ∘ Gamma) x) / (y - x) := by
    have hne : x - y ≠ 0 := by linarith
    have hne' : y - x ≠ 0 := by linarith
    field_simp [hne, hne']
    ring
  have hnonneg : 0 ≤ (log (Gamma y) - log (Gamma x)) / (y - x) := by
    simpa [Function.comp_apply] using h01.symm.le.trans (hsec1.trans (hcomm1.trans_le
      (hsec2.trans_eq hcomm2)))
  have hsub : 0 ≤ log (Gamma y) - log (Gamma x) := by
    have := mul_nonneg hnonneg (sub_pos.mpr hlt).le
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at this
  exact (log_le_log_iff (Gamma_pos_of_pos hx0) (Gamma_pos_of_pos hy0)).mp (by linarith)

/-- For every `x ≥ 2`, `1 ≤ Real.Gamma x`. -/
theorem one_le_Gamma_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Gamma x := by
  simpa [Gamma_two] using Gamma_monotoneOn_Ici_two (by simp : (2 : ℝ) ∈ Ici 2) hx hx

/-- For every `x ∈ [1, 2]`, `1 / 2 ≤ Real.Gamma x`. -/
theorem one_half_le_Gamma_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    (1 / 2 : ℝ) ≤ Gamma x := by
  have hx_pos : 0 < x := by linarith [hx.1]
  have h1 : 1 ≤ Gamma (x + 1) := one_le_Gamma_of_two_le (by linarith [hx.1])
  rw [Gamma_add_one hx_pos.ne'] at h1
  nlinarith [hx.2, Gamma_pos_of_pos hx_pos]

/-- Factorial-shift lower bound: for `0 ≤ α` and `l : ℕ`, `l! * Γ(α + 1) ≤ Γ(α + 1 + l)`. -/
theorem factorial_mul_Gamma_le_Gamma_add {α : ℝ} (hα : 0 ≤ α) :
    ∀ l : ℕ, (l.factorial : ℝ) * Gamma (α + 1) ≤ Gamma (α + 1 + l)
  | 0 => by simp
  | l + 1 => by
    have ih := factorial_mul_Gamma_le_Gamma_add hα l
    have hpos : 0 < α + 1 + (l : ℝ) := by positivity
    have hstep : ((l + 1 : ℕ) : ℝ) ≤ α + 1 + (l : ℝ) := by push_cast; linarith
    have hGpos : 0 ≤ Gamma (α + 1 + (l : ℝ)) := (Gamma_pos_of_pos hpos).le
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc,
      show α + 1 + ((l + 1 : ℕ) : ℝ) = (α + 1 + (l : ℝ)) + 1 by push_cast; ring,
      Gamma_add_one hpos.ne']
    calc ((l + 1 : ℕ) : ℝ) * ((l.factorial : ℝ) * Gamma (α + 1))
        ≤ ((l + 1 : ℕ) : ℝ) * Gamma (α + 1 + (l : ℝ)) := by gcongr
      _ ≤ (α + 1 + (l : ℝ)) * Gamma (α + 1 + (l : ℝ)) := by gcongr

/-- Sharpness witness: `Γ(3 / 2) < Γ(1)`, showing that `1 ≤ Γ(x)` fails on `[1, 2]`. -/
theorem Gamma_three_halves_lt_Gamma_one : Gamma (3 / 2) < Gamma 1 := by
  simpa [Gamma_one] using Gamma_three_div_two_lt_one

/-! ### Hyperbolic-cosine and exponential upper bounds for `Real.besselI 0` -/

/-- For every real `x`, `Real.besselI 0 x ≤ Real.cosh x`. -/
theorem besselI_zero_le_cosh (x : ℝ) : besselI 0 x ≤ cosh x := by
  have hI : HasSum (fun l : ℕ ↦ (x / 2) ^ (2 * l) / ((l.factorial : ℝ) * l.factorial))
      (besselI 0 x) := by
    simpa using hasSum_besselI_natCast 0 x
  have hC := hasSum_cosh x
  rw [← hI.tsum_eq, ← hC.tsum_eq]
  refine hI.summable.tsum_le_tsum (fun l ↦ ?_) hC.summable
  have hdiv : (x / 2) ^ (2 * l) = x ^ (2 * l) / (4 : ℝ) ^ l := by
    rw [div_pow, pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hfac_nat : (2 * l).factorial = (2 * l).choose l * (l.factorial * l.factorial) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ 2 * l)
    rw [show 2 * l - l = l by omega, mul_assoc] at h
    exact h.symm
  have hchoose : (2 * l).choose l ≤ 4 ^ l := by
    calc (2 * l).choose l ≤ 2 ^ (2 * l) := Nat.choose_le_two_pow (2 * l) l
      _ = 4 ^ l := by rw [pow_mul]; norm_num
  have hfac_le : ((2 * l).factorial : ℝ) ≤ (4 : ℝ) ^ l * ((l.factorial : ℝ) * l.factorial) := by
    have hnat : (2 * l).factorial ≤ 4 ^ l * (l.factorial * l.factorial) := by
      rw [hfac_nat]
      exact Nat.mul_le_mul_right _ hchoose
    exact_mod_cast hnat
  have hx_nonneg : 0 ≤ x ^ (2 * l) := by
    rw [pow_mul]; positivity
  rw [hdiv, div_div]
  exact div_le_div_of_nonneg_left hx_nonneg (by positivity) hfac_le

/-- For every real `x`, `Real.besselI 0 x ≤ Real.exp |x|`. -/
theorem besselI_zero_le_exp (x : ℝ) : besselI 0 x ≤ exp |x| := by
  refine (besselI_zero_le_cosh x).trans ?_
  rw [cosh_eq]
  have h1 : exp x ≤ exp |x| := exp_le_exp.mpr (le_abs_self x)
  have h2 : exp (-x) ≤ exp |x| := exp_le_exp.mpr (neg_le_abs x)
  linarith

end Real

/-! ### Pointwise norm bounds and complex connection identities for Bessel functions -/

namespace Complex

private lemma norm_bessel_series_term_le {α : ℝ} (hα : 0 ≤ α) (z : ℂ) (l : ℕ) :
    ‖(z / 2) ^ (2 * (l : ℂ) + (α : ℂ)) /
        ((l.factorial : ℂ) * Gamma ((l : ℂ) + (α : ℂ) + 1))‖ ≤
      ((‖z‖ / 2) ^ α / Real.Gamma (α + 1)) *
        ((‖z‖ / 2) ^ (2 * l) / ((l.factorial : ℝ) * l.factorial)) := by
  have hpow_cast : 2 * (l : ℂ) + (α : ℂ) = ((2 * (l : ℝ) + α : ℝ) : ℂ) := by push_cast; ring
  have hgam_cast : (l : ℂ) + (α : ℂ) + 1 = ((α + 1 + (l : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hG_pos : 0 < Real.Gamma (α + 1 + (l : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  have hG0_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hnorm_pow : ‖(z / 2) ^ (2 * (l : ℂ) + (α : ℂ))‖ =
      (‖z‖ / 2) ^ α * (‖z‖ / 2) ^ (2 * l) := by
    rw [hpow_cast, norm_cpow_real, norm_div, Complex.norm_ofNat]
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [norm_zero, zero_div]
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · rcases Nat.eq_zero_or_pos l with rfl | hl
        · simp
        · have h2l : (2 * (l : ℝ) + 0 : ℝ) ≠ 0 := by positivity
          rw [Real.zero_rpow h2l, Real.rpow_zero, one_mul, zero_pow (by omega)]
      · have h2l : (2 * (l : ℝ) + α : ℝ) ≠ 0 := by positivity
        rw [Real.zero_rpow h2l, Real.zero_rpow hα_pos.ne', zero_mul]
    · have hz2 : 0 < ‖z‖ / 2 := half_pos (norm_pos_iff.mpr hz)
      rw [show 2 * (l : ℝ) + α = α + ((2 * l : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add hz2, Real.rpow_natCast]
  rw [norm_div, hnorm_pow, norm_mul, Complex.norm_natCast, hgam_cast, Gamma_ofReal,
    norm_real, Real.norm_eq_abs, abs_of_pos hG_pos]
  have hfac := Real.factorial_mul_Gamma_le_Gamma_add hα l
  have hden : (l.factorial : ℝ) * ((l.factorial : ℝ) * Real.Gamma (α + 1)) ≤
      (l.factorial : ℝ) * Real.Gamma (α + 1 + (l : ℝ)) :=
    mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
  have hnum_nonneg : 0 ≤ (‖z‖ / 2) ^ α * (‖z‖ / 2) ^ (2 * l) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
  calc (‖z‖ / 2) ^ α * (‖z‖ / 2) ^ (2 * l) / ((l.factorial : ℝ) * Real.Gamma (α + 1 + l))
      ≤ (‖z‖ / 2) ^ α * (‖z‖ / 2) ^ (2 * l) /
          ((l.factorial : ℝ) * ((l.factorial : ℝ) * Real.Gamma (α + 1))) :=
        div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden
    _ = ((‖z‖ / 2) ^ α / Real.Gamma (α + 1)) *
          ((‖z‖ / 2) ^ (2 * l) / ((l.factorial : ℝ) * l.factorial)) := by ring

/-- Pointwise norm bound `‖J_α(z)‖ ≤ ((‖z‖ / 2)^α / Γ(α + 1)) * I_0(‖z‖)` for `0 ≤ α`. -/
theorem norm_besselJ_le_besselI_zero {α : ℝ} (hα : 0 ≤ α) (z : ℂ) :
    ‖besselJ (α : ℂ) z‖ ≤ ((‖z‖ / 2) ^ α / Real.Gamma (α + 1)) * Real.besselI 0 ‖z‖ := by
  have hI0 : HasSum (fun l : ℕ ↦ (‖z‖ / 2) ^ (2 * l) / ((l.factorial : ℝ) * l.factorial))
      (Real.besselI 0 ‖z‖) := by
    simpa using Real.hasSum_besselI_natCast 0 ‖z‖
  have hmaj := hI0.mul_left ((‖z‖ / 2) ^ α / Real.Gamma (α + 1))
  have hJ := hasSum_besselJ (α : ℂ) z
  have hterm : ∀ l : ℕ,
      ‖(-1 : ℂ) ^ l * (z / 2) ^ (2 * (l : ℂ) + (α : ℂ)) /
          ((l.factorial : ℂ) * Gamma ((l : ℂ) + (α : ℂ) + 1))‖ ≤
        ((‖z‖ / 2) ^ α / Real.Gamma (α + 1)) *
          ((‖z‖ / 2) ^ (2 * l) / ((l.factorial : ℝ) * l.factorial)) := fun l ↦ by
    rw [mul_div_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_bessel_series_term_le hα z l
  have hsum_norm : Summable fun l : ℕ ↦
      ‖(-1 : ℂ) ^ l * (z / 2) ^ (2 * (l : ℂ) + (α : ℂ)) /
        ((l.factorial : ℂ) * Gamma ((l : ℂ) + (α : ℂ) + 1))‖ :=
    hmaj.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [← hJ.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm hmaj.summable).trans hmaj.tsum_eq.le)

/-- Pointwise norm bound `‖I_α(z)‖ ≤ ((‖z‖ / 2)^α / Γ(α + 1)) * I_0(‖z‖)` for `0 ≤ α`. -/
theorem norm_besselI_le_besselI_zero {α : ℝ} (hα : 0 ≤ α) (z : ℂ) :
    ‖besselI (α : ℂ) z‖ ≤ ((‖z‖ / 2) ^ α / Real.Gamma (α + 1)) * Real.besselI 0 ‖z‖ := by
  have hI0 : HasSum (fun l : ℕ ↦ (‖z‖ / 2) ^ (2 * l) / ((l.factorial : ℝ) * l.factorial))
      (Real.besselI 0 ‖z‖) := by
    simpa using Real.hasSum_besselI_natCast 0 ‖z‖
  have hmaj := hI0.mul_left ((‖z‖ / 2) ^ α / Real.Gamma (α + 1))
  have hI := hasSum_besselI (α : ℂ) z
  have hsum_norm : Summable fun l : ℕ ↦
      ‖(z / 2) ^ (2 * (l : ℂ) + (α : ℂ)) /
        ((l.factorial : ℂ) * Gamma ((l : ℂ) + (α : ℂ) + 1))‖ :=
    hmaj.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_bessel_series_term_le hα z)
  rw [← hI.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum (norm_bessel_series_term_le hα z) hmaj.summable).trans hmaj.tsum_eq.le)

/-- Exponential pointwise norm bound for `Complex.besselJ` of nonnegative real order `α`. -/
theorem norm_besselJ_le_exp {α : ℝ} (hα : 0 ≤ α) (z : ℂ) :
    ‖besselJ (α : ℂ) z‖ ≤ ((‖z‖ / 2) ^ α / Real.Gamma (α + 1)) * Real.exp ‖z‖ := by
  have hpref : 0 ≤ (‖z‖ / 2) ^ α / Real.Gamma (α + 1) :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.Gamma_pos_of_pos (by positivity)).le
  refine (norm_besselJ_le_besselI_zero hα z).trans ?_
  have hI0 : Real.besselI 0 ‖z‖ ≤ Real.exp ‖z‖ := by
    simpa [abs_of_nonneg (norm_nonneg z)] using Real.besselI_zero_le_exp ‖z‖
  exact mul_le_mul_of_nonneg_left hI0 hpref

/-- Exponential pointwise norm bound for `Complex.besselI` of nonnegative real order `α`. -/
theorem norm_besselI_le_exp {α : ℝ} (hα : 0 ≤ α) (z : ℂ) :
    ‖besselI (α : ℂ) z‖ ≤ ((‖z‖ / 2) ^ α / Real.Gamma (α + 1)) * Real.exp ‖z‖ := by
  have hpref : 0 ≤ (‖z‖ / 2) ^ α / Real.Gamma (α + 1) :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.Gamma_pos_of_pos (by positivity)).le
  refine (norm_besselI_le_besselI_zero hα z).trans ?_
  have hI0 : Real.besselI 0 ‖z‖ ≤ Real.exp ‖z‖ := by
    simpa [abs_of_nonneg (norm_nonneg z)] using Real.besselI_zero_le_exp ‖z‖
  exact mul_le_mul_of_nonneg_left hI0 hpref

private lemma log_div_I_eq {w : ℂ} (hw : w ≠ 0) (harg : -(Real.pi / 2) < w.arg) :
    log (w / I) = log w - log I := by
  have h1 : -(Real.pi : ℝ) < (log w - log I).im := by
    simp only [sub_im, log_im, log_I, mul_im, div_ofNat_re, ofReal_re, I_im, mul_one,
      div_ofNat_im, ofReal_im, zero_div, I_re, mul_zero, add_zero]
    linarith
  have h2 : (log w - log I).im ≤ Real.pi := by
    simp only [sub_im, log_im, log_I, mul_im, div_ofNat_re, ofReal_re, I_im, mul_one,
      div_ofNat_im, ofReal_im, zero_div, I_re, mul_zero, add_zero]
    linarith [arg_le_pi w, Real.pi_pos]
  rw [← log_exp h1 h2, exp_sub, exp_log hw, exp_log I_ne_zero]

private lemma arg_div_two (z : ℂ) : (z / 2).arg = z.arg := by
  rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num]
  exact arg_mul_ofReal z (by norm_num : (0 : ℝ) < 2⁻¹)

/-- Connection identity `I_α(z / i) = i^(-α) * J_α(z)` valid whenever `-π / 2 < arg z` (in
particular whenever `0 < z.re` or `z = 0`). -/
theorem besselI_div_I_eq_cpow_mul_besselJ (α : ℂ) {z : ℂ}
    (hz : -(Real.pi / 2) < z.arg) :
    besselI α (z / I) = I ^ (-α) * besselJ α z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [zero_div, besselI_zero, besselJ_zero]
    split_ifs with hα
    · simp [hα]
    · simp
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
  have hsq : (z / I / 2) ^ 2 = -(z / 2) ^ 2 := by
    rw [div_eq_mul_inv z I, inv_I, show z * -I / 2 = (-I) * (z / 2) by ring, mul_pow,
      neg_sq, I_sq, neg_one_mul]
  have hpow : (z / I / 2) ^ α = I ^ (-α) * (z / 2) ^ α := by
    rw [show z / I / 2 = (z / 2) / I by ring,
      cpow_def_of_ne_zero (div_ne_zero hz2 I_ne_zero),
      cpow_def_of_ne_zero I_ne_zero, cpow_def_of_ne_zero hz2,
      log_div_I_eq hz2 (by rwa [arg_div_two]), ← exp_add]
    congr 1
    ring
  rw [besselI_def, besselJ_def]
  dsimp only
  rw [hsq, hpow, mul_assoc]

end Complex

/-! ### Shifted integer-lattice Gamma-weighted exponential series -/

namespace Real

private lemma rpow_le_one_add_of_mem_Icc {x α : ℝ} (hx : 0 ≤ x) (hα : α ∈ Icc (0 : ℝ) 1) :
    x ^ α ≤ 1 + x := by
  rcases le_total x 1 with hx1 | hx1
  · exact (rpow_le_one hx hx1 hα.1).trans (by linarith)
  · exact (rpow_le_self_of_one_le hx1 hα.2).trans (by linarith)

private lemma hasSum_shifted_rpow_div_factorial (x δ : ℝ) :
    HasSum (fun k : ℕ ↦ 2 * (x ^ δ * (x ^ k / k.factorial))) (2 * x ^ δ * exp x) := by
  have hexp : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (exp x) := by
    simpa [exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have h1 := (hexp.mul_left (x ^ δ)).mul_left 2
  simpa only [mul_assoc] using h1

private lemma rpow_add_nat_div_Gamma_le {x δ : ℝ} (hx : 0 ≤ x) (hδ : δ ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    x ^ (δ + k) / Gamma (δ + k + 1) ≤ 2 * (x ^ δ * (x ^ k / k.factorial)) := by
  have hpow : x ^ (δ + (k : ℝ)) = x ^ δ * x ^ k := by
    rcases hx.eq_or_lt with rfl | hx_pos
    · rcases eq_or_lt_of_le hδ.1 with rfl | hδ_pos
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · simp [hk.ne']
      · have hpos : δ + (k : ℝ) ≠ 0 := by positivity
        rw [zero_rpow hpos, zero_rpow hδ_pos.ne', zero_mul]
    · rw [rpow_add hx_pos, rpow_natCast]
  have hG_half : (1 / 2 : ℝ) ≤ Gamma (δ + 1) :=
    one_half_le_Gamma_of_mem_Icc ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hfac : (k.factorial : ℝ) * (1 / 2) ≤ Gamma (δ + k + 1) := by
    have h1 := factorial_mul_Gamma_le_Gamma_add hδ.1 k
    rw [show δ + (k : ℝ) + 1 = δ + 1 + (k : ℝ) by ring]
    exact (mul_le_mul_of_nonneg_left hG_half (Nat.cast_nonneg _)).trans h1
  have hnum_nonneg : 0 ≤ x ^ δ * x ^ k := mul_nonneg (rpow_nonneg hx _) (pow_nonneg hx _)
  rw [hpow]
  calc x ^ δ * x ^ k / Gamma (δ + k + 1)
      ≤ x ^ δ * x ^ k / ((k.factorial : ℝ) * (1 / 2)) :=
        div_le_div_of_nonneg_left hnum_nonneg (by positivity) hfac
    _ = 2 * (x ^ δ * (x ^ k / k.factorial)) := by ring

private lemma summable_shifted_nat_right {x : ℝ} (hx : 0 ≤ x) (ξ : ℝ) :
    Summable fun k : ℕ ↦
      x ^ |(((⌊ξ⌋ + 1 + (k : ℤ) : ℤ) : ℝ) - ξ)| /
        Gamma (|(((⌊ξ⌋ + 1 + (k : ℤ) : ℤ) : ℝ) - ξ)| + 1) := by
  set δ : ℝ := 1 - Int.fract ξ
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [Int.fract_lt_one ξ], by linarith [Int.fract_nonneg ξ]⟩
  refine (hasSum_shifted_rpow_div_factorial x δ).summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (rpow_nonneg hx _) (Gamma_pos_of_pos (by positivity)).le) fun k ↦ ?_
  have habs : |(((⌊ξ⌋ + 1 + (k : ℤ) : ℤ) : ℝ) - ξ)| = δ + (k : ℝ) := by
    have h : (((⌊ξ⌋ + 1 + (k : ℤ) : ℤ) : ℝ) - ξ) = δ + (k : ℝ) := by
      simp only [δ, Int.fract]; push_cast; ring
    rw [h, abs_of_nonneg (by linarith [hδ.1, Nat.cast_nonneg (α := ℝ) k])]
  rw [habs]
  exact rpow_add_nat_div_Gamma_le hx hδ k

private lemma summable_shifted_nat_left {x : ℝ} (hx : 0 ≤ x) (ξ : ℝ) :
    Summable fun k : ℕ ↦
      x ^ |(((⌊ξ⌋ - (k : ℤ) : ℤ) : ℝ) - ξ)| /
        Gamma (|(((⌊ξ⌋ - (k : ℤ) : ℤ) : ℝ) - ξ)| + 1) := by
  set δ : ℝ := Int.fract ξ
  have hδ : δ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg ξ, (Int.fract_lt_one ξ).le⟩
  refine (hasSum_shifted_rpow_div_factorial x δ).summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (rpow_nonneg hx _) (Gamma_pos_of_pos (by positivity)).le) fun k ↦ ?_
  have habs : |(((⌊ξ⌋ - (k : ℤ) : ℤ) : ℝ) - ξ)| = δ + (k : ℝ) := by
    have h : (((⌊ξ⌋ - (k : ℤ) : ℤ) : ℝ) - ξ) = -(δ + (k : ℝ)) := by
      simp only [δ, Int.fract]; push_cast; ring
    rw [h, abs_neg, abs_of_nonneg (by linarith [hδ.1, Nat.cast_nonneg (α := ℝ) k])]
  rw [habs]
  exact rpow_add_nat_div_Gamma_le hx hδ k

private def intSplitEquiv (m : ℤ) : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl k => m - k
    | Sum.inr k => m + 1 + k
  invFun n :=
    if n ≤ m then Sum.inl (m - n).toNat else Sum.inr (n - m - 1).toNat
  left_inv x := by
    cases x with
    | inl k =>
      simp only [show m - (k : ℤ) ≤ m by omega, ↓reduceIte, sub_sub_cancel, Int.toNat_natCast]
    | inr k =>
      simp only [show ¬(m + 1 + (k : ℤ) ≤ m) by omega, ↓reduceIte,
        show m + 1 + (k : ℤ) - m - 1 = k by omega, Int.toNat_natCast]
  right_inv n := by
    by_cases h : n ≤ m
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega

/-- Summability of the shifted integer-lattice Gamma-weighted exponential series
`∑' n : ℤ, x ^ |n - ξ| / Γ(|n - ξ| + 1)` for every `ξ : ℝ` and `0 ≤ x`. -/
theorem summable_rpow_abs_sub_div_Gamma {x : ℝ} (hx : 0 ≤ x) (ξ : ℝ) :
    Summable fun n : ℤ ↦ x ^ |(n : ℝ) - ξ| / Gamma (|(n : ℝ) - ξ| + 1) := by
  rw [← (intSplitEquiv ⌊ξ⌋).summable_iff]
  exact Summable.sum _ (summable_shifted_nat_left hx ξ) (summable_shifted_nat_right hx ξ)

/-- Explicit exponential upper bound for the shifted integer-lattice Gamma-weighted series in terms
of the fractional part `Int.fract ξ`. -/
theorem tsum_rpow_abs_sub_div_Gamma_le {x : ℝ} (hx : 0 ≤ x) (ξ : ℝ) :
    (∑' n : ℤ, x ^ |(n : ℝ) - ξ| / Gamma (|(n : ℝ) - ξ| + 1)) ≤
      2 * (x ^ Int.fract ξ + x ^ (1 - Int.fract ξ)) * exp x := by
  set f : ℤ → ℝ := fun n ↦ x ^ |(n : ℝ) - ξ| / Gamma (|(n : ℝ) - ξ| + 1)
  have hL_sum : Summable ((f ∘ intSplitEquiv ⌊ξ⌋) ∘ Sum.inl) := summable_shifted_nat_left hx ξ
  have hR_sum : Summable ((f ∘ intSplitEquiv ⌊ξ⌋) ∘ Sum.inr) := summable_shifted_nat_right hx ξ
  have heq : (∑' n : ℤ, f n) = (∑' k : ℕ, f (⌊ξ⌋ - k)) + ∑' k : ℕ, f (⌊ξ⌋ + 1 + k) := by
    rw [← (intSplitEquiv ⌊ξ⌋).tsum_eq]
    simpa [intSplitEquiv] using Summable.tsum_sum hL_sum hR_sum
  have hL_le : (∑' k : ℕ, f (⌊ξ⌋ - k)) ≤ 2 * x ^ Int.fract ξ * exp x := by
    set δ : ℝ := Int.fract ξ
    have hδ : δ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg ξ, (Int.fract_lt_one ξ).le⟩
    have hmaj := hasSum_shifted_rpow_div_factorial x δ
    refine (hL_sum.tsum_le_tsum (fun k ↦ ?_) hmaj.summable).trans hmaj.tsum_eq.le
    have habs : |(((⌊ξ⌋ - (k : ℤ) : ℤ) : ℝ) - ξ)| = δ + (k : ℝ) := by
      have h : (((⌊ξ⌋ - (k : ℤ) : ℤ) : ℝ) - ξ) = -(δ + (k : ℝ)) := by
        simp only [δ, Int.fract]; push_cast; ring
      rw [h, abs_neg, abs_of_nonneg (by linarith [hδ.1, Nat.cast_nonneg (α := ℝ) k])]
    simpa only [f, intSplitEquiv, Function.comp_apply, Equiv.coe_fn_mk, habs] using
      rpow_add_nat_div_Gamma_le hx hδ k
  have hR_le : (∑' k : ℕ, f (⌊ξ⌋ + 1 + k)) ≤ 2 * x ^ (1 - Int.fract ξ) * exp x := by
    set δ : ℝ := 1 - Int.fract ξ
    have hδ : δ ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [Int.fract_lt_one ξ], by linarith [Int.fract_nonneg ξ]⟩
    have hmaj := hasSum_shifted_rpow_div_factorial x δ
    refine (hR_sum.tsum_le_tsum (fun k ↦ ?_) hmaj.summable).trans hmaj.tsum_eq.le
    have habs : |(((⌊ξ⌋ + 1 + (k : ℤ) : ℤ) : ℝ) - ξ)| = δ + (k : ℝ) := by
      have h : (((⌊ξ⌋ + 1 + (k : ℤ) : ℤ) : ℝ) - ξ) = δ + (k : ℝ) := by
        simp only [δ, Int.fract]; push_cast; ring
      rw [h, abs_of_nonneg (by linarith [hδ.1, Nat.cast_nonneg (α := ℝ) k])]
    simpa only [f, intSplitEquiv, Function.comp_apply, Equiv.coe_fn_mk, habs] using
      rpow_add_nat_div_Gamma_le hx hδ k
  change (∑' n : ℤ, f n) ≤ _
  rw [heq]
  linarith

/-- Uniform-in-`ξ` linear-times-exponential upper bound for the shifted integer-lattice
Gamma-weighted exponential series:
`∑' n : ℤ, x ^ |n - ξ| / Γ(|n - ξ| + 1) ≤ 4 * (1 + x) * exp x`. -/
theorem tsum_rpow_abs_sub_div_Gamma_le_linear_exp {x : ℝ} (hx : 0 ≤ x) (ξ : ℝ) :
    (∑' n : ℤ, x ^ |(n : ℝ) - ξ| / Gamma (|(n : ℝ) - ξ| + 1)) ≤ 4 * (1 + x) * exp x := by
  have h1 : x ^ Int.fract ξ ≤ 1 + x :=
    rpow_le_one_add_of_mem_Icc hx ⟨Int.fract_nonneg ξ, (Int.fract_lt_one ξ).le⟩
  have h2 : x ^ (1 - Int.fract ξ) ≤ 1 + x :=
    rpow_le_one_add_of_mem_Icc hx
      ⟨by linarith [Int.fract_lt_one ξ], by linarith [Int.fract_nonneg ξ]⟩
  calc (∑' n : ℤ, x ^ |(n : ℝ) - ξ| / Gamma (|(n : ℝ) - ξ| + 1))
      ≤ 2 * (x ^ Int.fract ξ + x ^ (1 - Int.fract ξ)) * exp x :=
        tsum_rpow_abs_sub_div_Gamma_le hx ξ
    _ ≤ 2 * ((1 + x) + (1 + x)) * exp x := by gcongr
    _ = 4 * (1 + x) * exp x := by ring

end Real

/-! ### Shifted Bessel–Fourier series `Complex.besselShiftSeries` -/

namespace Complex

/-- The shifted Bessel–Fourier series
`besselShiftSeries ξ α z = ∑' n : ℤ, exp (i n α) * i^(-|n - ξ|) * J_{|n - ξ|}(z)`. -/
def besselShiftSeries (ξ α : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, exp (I * (n : ℂ) * (α : ℂ)) * I ^ (-((|(n : ℝ) - ξ| : ℝ) : ℂ)) *
    besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) z

/-- Unfolds `Complex.besselShiftSeries` to its defining two-sided series. -/
theorem besselShiftSeries_def (ξ α : ℝ) (z : ℂ) :
    besselShiftSeries ξ α z =
      ∑' n : ℤ, exp (I * (n : ℂ) * (α : ℂ)) * I ^ (-((|(n : ℝ) - ξ| : ℝ) : ℂ)) *
        besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) z := by
  rfl

private lemma norm_exp_I_int_mul_ofReal (n : ℤ) (α : ℝ) :
    ‖exp (I * (n : ℂ) * (α : ℂ))‖ = 1 := by
  rw [show I * (n : ℂ) * (α : ℂ) = (((n : ℝ) * α : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

private lemma norm_I_cpow_ofReal (r : ℝ) : ‖I ^ (r : ℂ)‖ = 1 := by
  rw [norm_cpow_real, norm_I, Real.one_rpow]

private lemma norm_besselShiftSeries_term_le (ξ α : ℝ) (z : ℂ) (n : ℤ) :
    ‖exp (I * (n : ℂ) * (α : ℂ)) * I ^ (-((|(n : ℝ) - ξ| : ℝ) : ℂ)) *
        besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) z‖ ≤
      ((‖z‖ / 2) ^ |(n : ℝ) - ξ| / Real.Gamma (|(n : ℝ) - ξ| + 1)) * Real.exp ‖z‖ := by
  rw [norm_mul, norm_mul, norm_exp_I_int_mul_ofReal, one_mul,
    show -((|(n : ℝ) - ξ| : ℝ) : ℂ) = ((-(|(n : ℝ) - ξ|) : ℝ) : ℂ) by push_cast; ring,
    norm_I_cpow_ofReal, one_mul]
  exact norm_besselJ_le_exp (abs_nonneg _) z

private lemma norm_besselShiftSeries_term_le_of_norm_le {R : ℝ} (hR : 0 ≤ R) (ξ α : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ R) (n : ℤ) :
    ‖exp (I * (n : ℂ) * (α : ℂ)) * I ^ (-((|(n : ℝ) - ξ| : ℝ) : ℂ)) *
        besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) z‖ ≤
      ((R / 2) ^ |(n : ℝ) - ξ| / Real.Gamma (|(n : ℝ) - ξ| + 1)) * Real.exp R := by
  refine (norm_besselShiftSeries_term_le ξ α z n).trans ?_
  have hG : 0 < Real.Gamma (|(n : ℝ) - ξ| + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpow : (‖z‖ / 2) ^ |(n : ℝ) - ξ| ≤ (R / 2) ^ |(n : ℝ) - ξ| :=
    Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg _)
  have hexp : Real.exp ‖z‖ ≤ Real.exp R := Real.exp_le_exp.mpr hz
  exact mul_le_mul (div_le_div_of_nonneg_right hpow hG.le) hexp (Real.exp_pos _).le
    (div_nonneg (Real.rpow_nonneg (by positivity) _) hG.le)

/-- Absolute summability of the defining series of `Complex.besselShiftSeries`. -/
theorem summable_norm_besselShiftSeries (ξ α : ℝ) (z : ℂ) :
    Summable fun n : ℤ ↦
      ‖exp (I * (n : ℂ) * (α : ℂ)) * I ^ (-((|(n : ℝ) - ξ| : ℝ) : ℂ)) *
        besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) z‖ := by
  refine ((Real.summable_rpow_abs_sub_div_Gamma (by positivity : 0 ≤ ‖z‖ / 2) ξ).mul_right
    (Real.exp ‖z‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_besselShiftSeries_term_le ξ α z)

/-- Summability of the defining series of `Complex.besselShiftSeries`. -/
theorem summable_besselShiftSeries (ξ α : ℝ) (z : ℂ) :
    Summable fun n : ℤ ↦
      exp (I * (n : ℂ) * (α : ℂ)) * I ^ (-((|(n : ℝ) - ξ| : ℝ) : ℂ)) *
        besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) z :=
  (summable_norm_besselShiftSeries ξ α z).of_norm

/-- Uniform exponential norm bound
`‖besselShiftSeries ξ α z‖ ≤ 4 * (1 + ‖z‖ / 2) * exp ((3 / 2) * ‖z‖)`
valid for all `ξ, α : ℝ` and all `z : ℂ`. -/
theorem norm_besselShiftSeries_le (ξ α : ℝ) (z : ℂ) :
    ‖besselShiftSeries ξ α z‖ ≤ 4 * (1 + ‖z‖ / 2) * Real.exp ((3 / 2) * ‖z‖) := by
  have hsum_maj : Summable fun n : ℤ ↦
      ((‖z‖ / 2) ^ |(n : ℝ) - ξ| / Real.Gamma (|(n : ℝ) - ξ| + 1)) * Real.exp ‖z‖ :=
    (Real.summable_rpow_abs_sub_div_Gamma (by positivity : 0 ≤ ‖z‖ / 2) ξ).mul_right
      (Real.exp ‖z‖)
  rw [besselShiftSeries_def]
  calc ‖∑' n : ℤ, exp (I * (n : ℂ) * (α : ℂ)) * I ^ (-((|(n : ℝ) - ξ| : ℝ) : ℂ)) *
          besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) z‖
      ≤ ∑' n : ℤ, ‖exp (I * (n : ℂ) * (α : ℂ)) * I ^ (-((|(n : ℝ) - ξ| : ℝ) : ℂ)) *
          besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) z‖ :=
        norm_tsum_le_tsum_norm (summable_norm_besselShiftSeries ξ α z)
    _ ≤ ∑' n : ℤ, ((‖z‖ / 2) ^ |(n : ℝ) - ξ| / Real.Gamma (|(n : ℝ) - ξ| + 1)) *
          Real.exp ‖z‖ :=
        (summable_norm_besselShiftSeries ξ α z).tsum_le_tsum
          (norm_besselShiftSeries_term_le ξ α z) hsum_maj
    _ = (∑' n : ℤ, (‖z‖ / 2) ^ |(n : ℝ) - ξ| / Real.Gamma (|(n : ℝ) - ξ| + 1)) *
          Real.exp ‖z‖ := tsum_mul_right
    _ ≤ (4 * (1 + ‖z‖ / 2) * Real.exp (‖z‖ / 2)) * Real.exp ‖z‖ := by
        gcongr
        exact Real.tsum_rpow_abs_sub_div_Gamma_le_linear_exp (by positivity) ξ
    _ = 4 * (1 + ‖z‖ / 2) * Real.exp ((3 / 2) * ‖z‖) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- Rewriting `Complex.besselShiftSeries` in terms of `Complex.besselI` whenever `-π / 2 < z.arg`
(in particular whenever `0 < z.re` or `z = 0`). -/
theorem besselShiftSeries_eq_tsum_besselI (ξ α : ℝ) {z : ℂ}
    (hz : -(Real.pi / 2) < z.arg) :
    besselShiftSeries ξ α z =
      ∑' n : ℤ, exp (I * (n : ℂ) * (α : ℂ)) * besselI ((|(n : ℝ) - ξ| : ℝ) : ℂ) (z / I) := by
  rw [besselShiftSeries_def]
  congr 1
  ext n
  rw [mul_assoc, ← besselI_div_I_eq_cpow_mul_besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) hz]

private lemma continuousAt_besselJ_of_nonneg {r : ℝ} (hr : 0 ≤ r) {z : ℂ}
    (hz : z ∈ slitPlane ∪ {0}) :
    ContinuousAt (besselJ (r : ℂ)) z := by
  rcases hz with hz_slit | rfl
  · exact (analyticAt_besselJ (r : ℂ) hz_slit).continuousAt
  · rcases hr.eq_or_lt with rfl | hr_pos
    · simpa only [ofReal_zero, Int.cast_zero] using (analyticAt_besselJ_int 0 0).continuousAt
    · have hpow : ContinuousAt (fun w : ℂ ↦ (w / 2) ^ (r : ℂ)) 0 := by
        have h1 : ContinuousAt (fun w : ℂ ↦ w ^ (r : ℂ)) ((0 : ℂ) / 2) := by
          rw [zero_div]
          exact continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) (by simpa using hr_pos)
        exact ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (r : ℂ)) (f := fun w : ℂ ↦ w / 2) h1
          ((continuous_id (X := ℂ)).div_const (2 : ℂ)).continuousAt
      have hreg : ContinuousAt
          (fun w : ℂ ↦ regularizedHGFun 0 {(r : ℂ) + 1} (-(w / 2) ^ 2)) 0 := by
        fun_prop
      have heq : besselJ (r : ℂ) =
          fun w ↦ (w / 2) ^ (r : ℂ) * regularizedHGFun 0 {(r : ℂ) + 1} (-(w / 2) ^ 2) :=
        funext fun w ↦ by simp [besselJ_def]
      rw [heq]
      exact hpow.mul hreg

private lemma re_nonneg_subset_slitPlane_union_zero :
    {z : ℂ | 0 ≤ z.re} ⊆ slitPlane ∪ {0} := fun z hz ↦ by
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ z.re from hz) with hre0 | hre_pos
  · rcases eq_or_ne z.im 0 with him0 | him_ne
    · exact Or.inr (by simp [Complex.ext_iff, hre0.symm, him0])
    · exact Or.inl (mem_slitPlane_iff.mpr (Or.inr him_ne))
  · exact Or.inl (mem_slitPlane_iff.mpr (Or.inl hre_pos))

/-- Continuity of `z ↦ Complex.besselShiftSeries ξ α z` on `Complex.slitPlane ∪ {0}`. -/
theorem continuousOn_besselShiftSeries (ξ α : ℝ) :
    ContinuousOn (besselShiftSeries ξ α) (slitPlane ∪ {0}) := by
  intro z₀ hz₀
  set R : ℝ := ‖z₀‖ + 1
  have hR : 0 ≤ R := by positivity
  have hball_nhds : Metric.closedBall (0 : ℂ) R ∈ 𝓝 z₀ := by
    refine Metric.closedBall_mem_nhds_of_mem ?_
    simp only [Metric.mem_ball, dist_zero_right, R]
    linarith
  have hcont_ball : ContinuousOn (besselShiftSeries ξ α)
      ((slitPlane ∪ {0}) ∩ Metric.closedBall 0 R) := by
    rw [show besselShiftSeries ξ α = fun z ↦
        ∑' n : ℤ, exp (I * (n : ℂ) * (α : ℂ)) * I ^ (-((|(n : ℝ) - ξ| : ℝ) : ℂ)) *
          besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) z from funext (besselShiftSeries_def ξ α)]
    refine continuousOn_tsum
      (u := fun n : ℤ ↦ ((R / 2) ^ |(n : ℝ) - ξ| / Real.Gamma (|(n : ℝ) - ξ| + 1)) * Real.exp R)
      (fun n ↦ ?_)
      ((Real.summable_rpow_abs_sub_div_Gamma (by positivity) ξ).mul_right (Real.exp R))
      (fun n w hw ↦ norm_besselShiftSeries_term_le_of_norm_le hR ξ α (by simpa using hw.2) n)
    intro w hw
    exact (continuousAt_const.mul
      (continuousAt_besselJ_of_nonneg (abs_nonneg _) hw.1)).continuousWithinAt
  have hsub : ((slitPlane ∪ {0}) ∩ Metric.closedBall 0 R) ∈ 𝓝[slitPlane ∪ {0}] z₀ :=
    inter_mem_nhdsWithin _ hball_nhds
  exact (hcont_ball z₀ ⟨hz₀, by simp [R]⟩).mono_of_mem_nhdsWithin hsub

/-- Continuity of `z ↦ Complex.besselShiftSeries ξ α z` on the closed right half-plane
`{z : ℂ | 0 ≤ z.re}`. -/
theorem continuousOn_besselShiftSeries_re_nonneg (ξ α : ℝ) :
    ContinuousOn (besselShiftSeries ξ α) {z : ℂ | 0 ≤ z.re} :=
  (continuousOn_besselShiftSeries ξ α).mono re_nonneg_subset_slitPlane_union_zero

/-- Joint continuity of `(α, z) ↦ Complex.besselShiftSeries ξ α z` on
`ℝ × {z : ℂ | 0 ≤ z.re}`. -/
theorem continuousOn_besselShiftSeries_prod_re_nonneg (ξ : ℝ) :
    ContinuousOn (fun p : ℝ × ℂ ↦ besselShiftSeries ξ p.1 p.2)
      (univ ×ˢ {z : ℂ | 0 ≤ z.re}) := by
  rintro ⟨α₀, z₀⟩ ⟨_, hz₀⟩
  set R : ℝ := ‖z₀‖ + 1
  have hR : 0 ≤ R := by positivity
  have hcont_prod : ContinuousOn (fun p : ℝ × ℂ ↦ besselShiftSeries ξ p.1 p.2)
      (univ ×ˢ ({z : ℂ | 0 ≤ z.re} ∩ Metric.closedBall 0 R)) := by
    rw [show (fun p : ℝ × ℂ ↦ besselShiftSeries ξ p.1 p.2) = fun p ↦
        ∑' n : ℤ, exp (I * (n : ℂ) * (p.1 : ℂ)) * I ^ (-((|(n : ℝ) - ξ| : ℝ) : ℂ)) *
          besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) p.2
      from funext fun p ↦ besselShiftSeries_def ξ p.1 p.2]
    refine continuousOn_tsum
      (u := fun n : ℤ ↦ ((R / 2) ^ |(n : ℝ) - ξ| / Real.Gamma (|(n : ℝ) - ξ| + 1)) * Real.exp R)
      (fun n ↦ ?_)
      ((Real.summable_rpow_abs_sub_div_Gamma (by positivity) ξ).mul_right (Real.exp R))
      (fun n p hp ↦ norm_besselShiftSeries_term_le_of_norm_le hR ξ p.1 (by simpa using hp.2.2) n)
    rintro ⟨α, z⟩ ⟨_, hz_re, _⟩
    have h1 : ContinuousAt (fun p : ℝ × ℂ ↦
        exp (I * (n : ℂ) * (p.1 : ℂ)) * I ^ (-((|(n : ℝ) - ξ| : ℝ) : ℂ))) (α, z) := by
      fun_prop
    have h2 : ContinuousAt (fun p : ℝ × ℂ ↦
        besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) p.2) (α, z) :=
      (continuousAt_besselJ_of_nonneg (abs_nonneg _)
        (re_nonneg_subset_slitPlane_union_zero hz_re)).comp continuous_snd.continuousAt
    exact (h1.mul h2).continuousWithinAt
  have hball_nhds : Metric.closedBall (0 : ℂ) R ∈ 𝓝 z₀ := by
    refine Metric.closedBall_mem_nhds_of_mem ?_
    simp only [Metric.mem_ball, dist_zero_right, R]
    linarith
  have hnhds : (univ ×ˢ Metric.closedBall (0 : ℂ) R) ∈ 𝓝 (α₀, z₀) :=
    prod_mem_nhds Filter.univ_mem hball_nhds
  have hsub : (univ ×ˢ ({z : ℂ | 0 ≤ z.re} ∩ Metric.closedBall 0 R)) ∈
      𝓝[univ ×ˢ {z : ℂ | 0 ≤ z.re}] (α₀, z₀) := by
    rw [show univ ×ˢ ({z : ℂ | 0 ≤ z.re} ∩ Metric.closedBall 0 R) =
        (univ ×ˢ {z : ℂ | 0 ≤ z.re}) ∩ (univ ×ˢ Metric.closedBall 0 R) by
          ext ⟨a, b⟩; simp]
    exact inter_mem_nhdsWithin _ hnhds
  exact (hcont_prod (α₀, z₀) ⟨trivial, hz₀, by simp [R]⟩).mono_of_mem_nhdsWithin hsub

/-- Holomorphy of `z ↦ Complex.besselShiftSeries ξ α z` on `Complex.slitPlane`. -/
theorem differentiableOn_besselShiftSeries (ξ α : ℝ) :
    DifferentiableOn ℂ (besselShiftSeries ξ α) slitPlane := by
  intro z₀ hz₀
  set R : ℝ := ‖z₀‖ + 1
  have hR : 0 ≤ R := by positivity
  set U : Set ℂ := slitPlane ∩ Metric.ball 0 R
  have hU_open : IsOpen U := isOpen_slitPlane.inter Metric.isOpen_ball
  have hz₀_mem : z₀ ∈ U := ⟨hz₀, by simp [R]⟩
  have hdiffU : DifferentiableOn ℂ (besselShiftSeries ξ α) U := by
    rw [show besselShiftSeries ξ α = fun z ↦
        ∑' n : ℤ, exp (I * (n : ℂ) * (α : ℂ)) * I ^ (-((|(n : ℝ) - ξ| : ℝ) : ℂ)) *
          besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) z from funext (besselShiftSeries_def ξ α)]
    refine differentiableOn_tsum_of_summable_norm
      (u := fun n : ℤ ↦ ((R / 2) ^ |(n : ℝ) - ξ| / Real.Gamma (|(n : ℝ) - ξ| + 1)) * Real.exp R)
      ((Real.summable_rpow_abs_sub_div_Gamma (by positivity) ξ).mul_right (Real.exp R))
      (fun n ↦ ?_) hU_open
      (fun n w hw ↦ norm_besselShiftSeries_term_le_of_norm_le hR ξ α
        (le_of_lt (by simpa using hw.2)) n)
    intro w hw
    exact ((analyticAt_besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) hw.1).differentiableAt.const_mul
      _).differentiableWithinAt
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hz₀_mem)).differentiableWithinAt

/-- Jacobi–Anger specialization at `ξ = 0`:
`Complex.besselShiftSeries 0 α z = exp (-I * z * cos α)`. -/
@[simp, grind =]
theorem besselShiftSeries_zero (α : ℝ) (z : ℂ) :
    besselShiftSeries 0 α z = exp (-I * z * Real.cos α) := by
  have hJA := hasSum_jacobiAnger z (α - Real.pi / 2)
  have hexp_rhs : exp (I * z * Real.sin (α - Real.pi / 2)) = exp (-I * z * Real.cos α) := by
    rw [Real.sin_sub_pi_div_two, ofReal_neg]
    congr 1
    ring
  have hterm : ∀ n : ℤ,
      exp (I * (n : ℂ) * (α : ℂ)) * I ^ (-((|(n : ℝ) - 0| : ℝ) : ℂ)) *
          besselJ ((|(n : ℝ) - 0| : ℝ) : ℂ) z =
        besselJ (n : ℂ) z * exp (I * (n : ℂ) * ((α - Real.pi / 2 : ℝ) : ℂ)) := by
    intro n
    have hIJ : I ^ (-((|(n : ℝ) - 0| : ℝ) : ℂ)) * besselJ ((|(n : ℝ) - 0| : ℝ) : ℂ) z =
        I ^ (-n) * besselJ (n : ℂ) z := by
      rw [sub_zero]
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m), ofReal_natCast,
          show -(m : ℂ) = ((-((m : ℤ)) : ℤ) : ℂ) by push_cast; ring, cpow_intCast,
          Int.cast_natCast]
      · rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg m),
          ofReal_natCast, neg_neg,
          show -(m : ℂ) = ((-((m : ℤ)) : ℤ) : ℂ) by push_cast; ring, cpow_intCast,
          Int.cast_neg, besselJ_neg_int (m : ℤ) z, Int.cast_natCast,
          zpow_neg, zpow_natCast, zpow_natCast,
          ← mul_assoc, ← inv_pow, inv_I, ← mul_pow, show I * (-1 : ℂ) = -I by ring]
    have hexp_shift : exp (I * (n : ℂ) * ((α - Real.pi / 2 : ℝ) : ℂ)) =
        exp (I * (n : ℂ) * (α : ℂ)) * I ^ (-n) := by
      have harg : I * (n : ℂ) * ((α - Real.pi / 2 : ℝ) : ℂ) =
          I * (n : ℂ) * (α : ℂ) + (-n : ℤ) * (Real.pi / 2 * I) := by
        push_cast; ring
      rw [harg, exp_add, exp_intCast_mul, exp_pi_div_two_mul_I]
    rw [mul_assoc, hIJ, hexp_shift]
    ring
  rw [besselShiftSeries_def]
  have hsum : HasSum (fun n : ℤ ↦
      exp (I * (n : ℂ) * (α : ℂ)) * I ^ (-((|(n : ℝ) - 0| : ℝ) : ℂ)) *
        besselJ ((|(n : ℝ) - 0| : ℝ) : ℂ) z) (exp (-I * z * Real.cos α)) := by
    rw [← hexp_rhs]
    exact hJA.congr_fun fun n ↦ hterm n
  exact hsum.tsum_eq

/-- Origin evaluation witness `Complex.besselShiftSeries 0 0 0 = 1`. -/
theorem besselShiftSeries_zero_zero_zero : besselShiftSeries 0 0 0 = 1 := by
  simp

end Complex

end
