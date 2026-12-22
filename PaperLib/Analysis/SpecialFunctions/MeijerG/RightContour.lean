module

public import PaperLib.Analysis.SpecialFunctions.MeijerG.ContourShift

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Right-Contour Residue Expansion of the Meijer $G$-Function $G^{4,1}_{4,4}$

This module establishes the right-contour residue expansion of
`MeasureTheory.holomorphicMellinInv c (Complex.meijerGKernel 4 1 α β) w` for real parameter
vectors $\alpha, \beta \in \mathbb{R}^4$ with $\alpha_0 = 0$, decay exponent
$\sum_{j=0}^3 \beta_j - \sum_{i=1}^3 \alpha_i < -1$, contour abscissa $\max_j (-\beta_j) < c < 1$,
and all $w \in \mathbb{C}$ satisfying $1 < \|w\|$ (including the negative real branch cut ray
$w < -1$ where $\arg w = \pi$).

Shifting the vertical contour $\mathrm{Re}(u) = c$ rightward through $\sigma_N = N + \frac{3}{2}$
across the simple poles $u = n + 1$ ($n \in \mathbb{N}$) of $\Gamma(1 - u)$ yields the partial-sum
residue identity. On $\sigma_N + i t$, Euler's reflection formula on $\Gamma(1 - u)$ combines with
quantitative Stirling estimates on $\mathrm{Re}(s) \ge 1$ (via
`TauCeti.norm_stirlingRemainder_lt_of_re_nonneg` and `TauCeti.stirlingRemainder_re`) so that the
$(\cosh \pi t)^{-1}$ reflection factor dominates $e^{t \arg w}$ uniformly up to $2$, while all
$e^{\sigma_N}$ and $\|\sigma_N + i t\|^{\sigma_N}$ factors cancel between the four numerator and
four denominator Gamma factors, giving a uniform $N$-independent integrable majorant
$C (1 + |t|)^{E_0}$ ($E_0 < -1$) times $\|w\|^{-\sigma_N} \to 0$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Complex.holomorphicMellinInv_meijerGKernel_four_one_eq_tsum`: convergent inverse-power
  residue expansion of `MeasureTheory.holomorphicMellinInv c (meijerGKernel 4 1 α β) w` for all
  `1 < ‖w‖` (including `w < -1`).
* `Complex.exists_holomorphicMellinInv_meijerGKernel_four_one_witness`: explicit non-vacuity
  witness on the negative real branch ray `w = -2`.
* `Complex.not_integrable_meijerGKernel_four_one_of_sum_eq_neg_one`: boundary-exponent sharpness
  showing non-integrability of the Mellin-inversion integrand at `c = 1 / 2` and `w = -2` when
  $\sum_{j=0}^3 \beta_j - \sum_{i=1}^3 \alpha_i = -1$.

## References

* K. A. Penson, K. Górska, A. Horzela, G. H. E. Duchamp, *Hausdorff moment problem for
  combinatorial numbers of Brown and Tutte: exact solution*, arXiv:2209.06574 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Complex
open scoped Topology Interval

namespace Complex

/-! ### 1. Right-half-plane Stirling, reflection, and branch-cut helpers -/

private lemma abs_im_mul_arg_sub_of_re_pos {x₁ x₂ t : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    |t * ((x₁ : ℂ) + (t : ℂ) * I).arg - t * ((x₂ : ℂ) + (t : ℂ) * I).arg| ≤ |x₁ - x₂| := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · have harg_form : ∀ x : ℝ, 0 < x →
        t * ((x : ℂ) + (t : ℂ) * I).arg = |t| * (Real.pi / 2 - Real.arctan (x / |t|)) := by
      intro x hx
      rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
      · have hpos : 0 < -t := neg_pos.mpr ht_neg
        have hconj : (x : ℂ) + (t : ℂ) * I =
            starRingEnd ℂ ((x : ℂ) + ((-t : ℝ) : ℂ) * I) := by
          apply Complex.ext <;> simp
        have harg_val : ((x : ℂ) + ((-t : ℝ) : ℂ) * I).arg =
            Real.pi / 2 - Real.arctan (x / (-t)) :=
          Complex.arg_add_mul_I_of_pos hpos
        have harg_ne_pi : ((x : ℂ) + ((-t : ℝ) : ℂ) * I).arg ≠ Real.pi := by
          rw [harg_val]
          linarith [(Real.arctan_mem_Ioo (x / (-t))).1]
        rw [hconj, Complex.arg_conj, ite_eq_right_iff.mpr (fun h ↦ absurd h harg_ne_pi),
          harg_val, abs_of_neg ht_neg]
        ring
      · rw [Complex.arg_add_mul_I_of_pos ht_pos, abs_of_pos ht_pos]
    rw [harg_form x₁ hx₁, harg_form x₂ hx₂, ← mul_sub, abs_mul, abs_abs,
      show Real.pi / 2 - Real.arctan (x₁ / |t|) - (Real.pi / 2 - Real.arctan (x₂ / |t|)) =
        Real.arctan (x₂ / |t|) - Real.arctan (x₁ / |t|) by ring]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.arctan) (f' := fun y ↦ (1 + y ^ 2)⁻¹) (C := 1)
      (fun y _ ↦ by simpa only [one_div] using (Real.hasDerivAt_arctan y).hasDerivWithinAt)
      (fun y _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg y]))
      convex_univ (mem_univ (x₁ / |t|)) (mem_univ (x₂ / |t|))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, ← sub_div, abs_div, abs_abs] at hmv
    calc |t| * |Real.arctan (x₂ / |t|) - Real.arctan (x₁ / |t|)|
        ≤ |t| * (|x₂ - x₁| / |t|) := mul_le_mul_of_nonneg_left hmv (abs_nonneg t)
      _ = |x₁ - x₂| := by rw [mul_div_cancel₀ _ (abs_ne_zero.mpr ht0), abs_sub_comm]

private lemma norm_Gamma_of_one_le_re_bounds {s : ℂ} (hs1 : 1 ≤ s.re) :
    Real.exp (-2) * Real.sqrt (2 * Real.pi) *
        Real.exp ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re) ≤ ‖Complex.Gamma s‖ ∧
      ‖Complex.Gamma s‖ ≤
        Real.exp 2 * Real.sqrt (2 * Real.pi) *
          Real.exp ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re) := by
  have hs_pos : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
  have hnorm1 : 1 ≤ ‖s‖ := hs1.trans ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
  have hst : |Real.log ‖Complex.Gamma s‖ - ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re +
      Real.log (2 * Real.pi) / 2)| < 1 / (6 * ‖s‖) := by
    rw [← TauCeti.stirlingRemainder_re (Complex.mem_slitPlane_iff.mpr (Or.inl hs_pos))]
    exact (Complex.abs_re_le_norm _).trans_lt
      (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hs_pos.le hs0)
  have herr : 1 / (6 * ‖s‖) ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  have ⟨hlo, hhi⟩ := abs_le.mp hst.le
  have hgn_pos : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs_pos)
  have hsqrt : Real.exp (Real.log (2 * Real.pi) / 2) = Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), mul_comm,
      div_eq_mul_inv, one_div]
  refine ⟨?_, ?_⟩
  · have h := Real.exp_le_exp.mpr (show ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re) +
        Real.log (2 * Real.pi) / 2 + (-2) ≤ Real.log ‖Complex.Gamma s‖ by linarith)
    rw [Real.exp_log hgn_pos, Real.exp_add, Real.exp_add, hsqrt] at h
    linarith
  · have h := Real.exp_le_exp.mpr (show Real.log ‖Complex.Gamma s‖ ≤
        ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re) +
          Real.log (2 * Real.pi) / 2 + 2 by linarith)
    rw [Real.exp_log hgn_pos, Real.exp_add, Real.exp_add, hsqrt] at h
    linarith

private lemma norm_Gamma_neg_nat_sub_half_sub_mul_I (N : ℕ) (t : ℝ) :
    ‖Complex.Gamma (-(N : ℂ) - 1 / 2 - (t : ℂ) * I)‖ =
      Real.pi /
        (Real.cosh (Real.pi * t) * ‖Complex.Gamma ((N : ℂ) + 3 / 2 + (t : ℂ) * I)‖) := by
  let s : ℂ := -(N : ℂ) - 1 / 2 - (t : ℂ) * I
  have h1s : 1 - s = (N : ℂ) + 3 / 2 + (t : ℂ) * I := by dsimp only [s]; ring
  have hrefl := Complex.Gamma_mul_Gamma_one_sub s
  rw [h1s] at hrefl
  have hsin_eq : Complex.sin ((Real.pi : ℂ) * s) =
      (-1 : ℂ) ^ (N + 1) * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) := by
    have harg : (Real.pi : ℂ) * s =
        -(((Real.pi : ℂ) / 2 + (Real.pi : ℂ) * (t : ℂ) * I) + (N : ℂ) * (Real.pi : ℂ)) := by
      dsimp only [s]; ring
    have hcos_pi : Complex.cos ((N : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ N := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
        Real.cos_nat_mul_pi]
      push_cast; rfl
    rw [harg, Complex.sin_neg, Complex.sin_add, Complex.sin_nat_mul_pi, mul_zero, add_zero,
      Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, zero_mul, add_zero,
      one_mul, Complex.cos_mul_I, hcos_pi, pow_succ]
    ring
  have hsin_norm : ‖Complex.sin ((Real.pi : ℂ) * s)‖ = Real.cosh (Real.pi * t) := by
    rw [hsin_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  have hnorm_prod := congrArg norm hrefl
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    hsin_norm] at hnorm_prod
  have hG_ne : ‖Complex.Gamma ((N : ℂ) + 3 / 2 + (t : ℂ) * I)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by
      simp; linarith [Nat.cast_nonneg (α := ℝ) N]))
  rw [eq_div_iff (mul_ne_zero (Real.cosh_pos _).ne' hG_ne)]
  calc ‖Complex.Gamma s‖ *
        (Real.cosh (Real.pi * t) * ‖Complex.Gamma ((N : ℂ) + 3 / 2 + (t : ℂ) * I)‖)
      = (‖Complex.Gamma s‖ * ‖Complex.Gamma ((N : ℂ) + 3 / 2 + (t : ℂ) * I)‖) *
          Real.cosh (Real.pi * t) := by ring
    _ = Real.pi := by rw [hnorm_prod, div_mul_cancel₀ _ (Real.cosh_pos _).ne']

private lemma norm_exp_neg_mul_log_eq {w u : ℂ} (hw : w ≠ 0) :
    ‖Complex.exp (-u * Complex.log w)‖ = ‖w‖ ^ (-u.re) * Real.exp (u.im * w.arg) := by
  have hn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [Complex.norm_exp]
  have hre : (-u * Complex.log w).re = -u.re * Real.log ‖w‖ + u.im * w.arg := by
    simp only [mul_re, neg_re, neg_im, Complex.log_re, Complex.log_im]; ring
  rw [hre, Real.exp_add, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log ‖w‖) (-u.re)]

private lemma exp_mul_arg_div_cosh_le (w : ℂ) (t : ℝ) :
    Real.exp (t * w.arg) / Real.cosh (Real.pi * t) ≤ 2 := by
  have hcosh_ge : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
    rw [Real.cosh_eq]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      linarith [Real.exp_pos (-(Real.pi * t))]
    · rw [abs_of_nonpos ht, mul_neg]
      linarith [Real.exp_pos (Real.pi * t)]
  have hexp_le : Real.exp (t * w.arg) ≤ Real.exp (Real.pi * |t|) := by
    refine Real.exp_le_exp.mpr ?_
    calc t * w.arg ≤ |t * w.arg| := le_abs_self _
      _ = |w.arg| * |t| := by rw [abs_mul, mul_comm]
      _ ≤ Real.pi * |t| := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi w) (abs_nonneg t)
  rw [div_le_iff₀ (Real.cosh_pos _)]
  linarith

/-! ### 2. Uniform large-contour Stirling quotient bound -/

private def stirlingLog (z : ℂ) : ℝ :=
  (z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re

private lemma abs_stirlingLog_shift_sub_le {σ x t M : ℝ}
    (hM : 0 ≤ M) (hxM : |x| ≤ M) (hσ : 2 * M + 2 ≤ σ) :
    |stirlingLog (((σ + x : ℝ) : ℂ) + (t : ℂ) * I) -
        (stirlingLog ((σ : ℂ) + (t : ℂ) * I) + x * Real.log ‖(σ : ℂ) + (t : ℂ) * I‖)| ≤
      6 * M := by
  let s₀ : ℂ := (σ : ℂ) + (t : ℂ) * I
  let sx : ℂ := ((σ + x : ℝ) : ℂ) + (t : ℂ) * I
  have hσ_pos : 0 < σ := by linarith
  have hσx_pos : 0 < σ + x := by linarith [(abs_le.mp hxM).1]
  have hs₀_ge_σ : σ ≤ ‖s₀‖ := by
    simpa [s₀, abs_of_pos hσ_pos] using Complex.abs_re_le_norm s₀
  have hs₀_pos : 0 < ‖s₀‖ := lt_of_lt_of_le hσ_pos hs₀_ge_σ
  have hdiff_norm : |‖sx‖ - ‖s₀‖| ≤ |x| := by
    have h1 := abs_norm_sub_norm_le sx s₀
    have hsub : sx - s₀ = (x : ℂ) := by
      dsimp only [sx, s₀]; push_cast; ring
    simpa [hsub, Complex.norm_real, Real.norm_eq_abs] using h1
  have hsx_lo : ‖s₀‖ / 2 ≤ ‖sx‖ := by
    have h1 := (abs_le.mp hdiff_norm).1
    linarith
  have hsx_hi : ‖sx‖ ≤ 3 * ‖s₀‖ / 2 := by
    have h1 := (abs_le.mp hdiff_norm).2
    linarith
  have hsx_pos : 0 < ‖sx‖ := by linarith
  have hlog_sub : |Real.log ‖sx‖ - Real.log ‖s₀‖| ≤ 2 * |x| / ‖s₀‖ := by
    rw [abs_le]
    constructor
    · have h1 : Real.log ‖s₀‖ - Real.log ‖sx‖ = Real.log (‖s₀‖ / ‖sx‖) :=
        (Real.log_div hs₀_pos.ne' hsx_pos.ne').symm
      have h2 : Real.log (‖s₀‖ / ‖sx‖) ≤ ‖s₀‖ / ‖sx‖ - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hs₀_pos hsx_pos)
      have h3 : ‖s₀‖ / ‖sx‖ - 1 = (‖s₀‖ - ‖sx‖) / ‖sx‖ := by field_simp [hsx_pos.ne']
      have h4 : (‖s₀‖ - ‖sx‖) / ‖sx‖ ≤ |x| / (‖s₀‖ / 2) :=
        div_le_div₀ (abs_nonneg x) (by linarith [(abs_le.mp hdiff_norm).1])
          (by positivity) hsx_lo
      linarith [show |x| / (‖s₀‖ / 2) = 2 * |x| / ‖s₀‖ by ring]
    · have h1 : Real.log ‖sx‖ - Real.log ‖s₀‖ = Real.log (‖sx‖ / ‖s₀‖) :=
        (Real.log_div hsx_pos.ne' hs₀_pos.ne').symm
      have h2 : Real.log (‖sx‖ / ‖s₀‖) ≤ ‖sx‖ / ‖s₀‖ - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hsx_pos hs₀_pos)
      have h3 : ‖sx‖ / ‖s₀‖ - 1 = (‖sx‖ - ‖s₀‖) / ‖s₀‖ := by field_simp [hs₀_pos.ne']
      have h4 : (‖sx‖ - ‖s₀‖) / ‖s₀‖ ≤ |x| / ‖s₀‖ :=
        div_le_div_of_nonneg_right (by linarith [(abs_le.mp hdiff_norm).2]) hs₀_pos.le
      have h5 : |x| / ‖s₀‖ ≤ 2 * |x| / ‖s₀‖ :=
        div_le_div_of_nonneg_right (by linarith [abs_nonneg x]) hs₀_pos.le
      linarith
  have hre_le : |σ + x - 1 / 2| ≤ 2 * ‖s₀‖ := by
    rw [abs_of_pos (by linarith [(abs_le.mp hxM).1])]
    linarith [(abs_le.mp hxM).2]
  have hterm1 : |(σ + x - 1 / 2) * (Real.log ‖sx‖ - Real.log ‖s₀‖)| ≤ 4 * M := by
    rw [abs_mul]
    calc |σ + x - 1 / 2| * |Real.log ‖sx‖ - Real.log ‖s₀‖|
        ≤ (2 * ‖s₀‖) * (2 * |x| / ‖s₀‖) :=
          mul_le_mul hre_le hlog_sub (abs_nonneg _) (by positivity)
      _ = 4 * |x| := by field_simp [hs₀_pos.ne']; ring
      _ ≤ 4 * M := by linarith
  have hterm2 : |t * sx.arg - t * s₀.arg| ≤ M := by
    have h1 := abs_im_mul_arg_sub_of_re_pos (t := t) hσx_pos hσ_pos
    have hx_diff : |(σ + x) - σ| ≤ M := by simpa using hxM
    simpa [sx, s₀] using h1.trans hx_diff
  have heq : stirlingLog sx - (stirlingLog s₀ + x * Real.log ‖s₀‖) =
      (σ + x - 1 / 2) * (Real.log ‖sx‖ - Real.log ‖s₀‖) - (t * sx.arg - t * s₀.arg) - x := by
    have hsx_re : sx.re = σ + x := by simp [sx]
    have hsx_im : sx.im = t := by simp [sx]
    have hs₀_re : s₀.re = σ := by simp [s₀]
    have hs₀_im : s₀.im = t := by simp [s₀]
    dsimp only [stirlingLog]
    rw [hsx_re, hsx_im, hs₀_re, hs₀_im]
    ring
  rw [show (((σ + x : ℝ) : ℂ) + (t : ℂ) * I) = sx from rfl,
    show ((σ : ℂ) + (t : ℂ) * I) = s₀ from rfl, heq]
  have htri1 := abs_sub ((σ + x - 1 / 2) * (Real.log ‖sx‖ - Real.log ‖s₀‖) -
    (t * sx.arg - t * s₀.arg)) x
  have htri2 := abs_sub ((σ + x - 1 / 2) * (Real.log ‖sx‖ - Real.log ‖s₀‖))
    (t * sx.arg - t * s₀.arg)
  linarith

private lemma norm_meijerGKernel_four_one_prod_div_le (α β : Fin 4 → ℝ) (hα0 : α 0 = 0) :
    let M : ℝ := 1 + (∑ j : Fin 4, |β j|) + (∑ i : Fin 4, |α i|)
    let E₀ : ℝ := (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i)
    ∃ C : ℝ, 0 < C ∧ ∀ (σ t : ℝ), 2 * M + 2 ≤ σ →
      (∏ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + ((σ : ℂ) + (t : ℂ) * I))‖) /
        (∏ i : Fin 4, ‖Complex.Gamma ((α i : ℂ) + ((σ : ℂ) + (t : ℂ) * I))‖) ≤
      C * ‖(σ : ℂ) + (t : ℂ) * I‖ ^ E₀ := by
  intro M E₀
  have hM_nn : 0 ≤ M := by
    dsimp only [M]
    positivity
  refine ⟨Real.exp (16 + 48 * M), Real.exp_pos _, fun σ t hσ ↦ ?_⟩
  let s₀ : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hσ_pos : 0 < σ := by linarith
  have hs₀_pos : 0 < ‖s₀‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp [s₀] at hre
    linarith
  have hβ_mem : ∀ j : Fin 4, |β j| ≤ M := fun j ↦ by
    have h1 := Finset.single_le_sum (s := Finset.univ) (f := fun k ↦ |β k|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ i : Fin 4, |α i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [M]
    linarith
  have hα_mem : ∀ i : Fin 4, |α i| ≤ M := fun i ↦ by
    have h1 := Finset.single_le_sum (s := Finset.univ) (f := fun k ↦ |α k|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j : Fin 4, |β j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [M]
    linarith
  have hre_ge1 : ∀ x : ℝ, |x| ≤ M → 1 ≤ (((σ + x : ℝ) : ℂ) + (t : ℂ) * I).re := fun x hx ↦ by
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    linarith [(abs_le.mp hx).1]
  have hnum_prod : (∏ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + s₀)‖) ≤
      (Real.exp 2 * Real.sqrt (2 * Real.pi)) ^ 4 *
        Real.exp (∑ j : Fin 4, stirlingLog (((σ + β j : ℝ) : ℂ) + (t : ℂ) * I)) := by
    have hle : ∀ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + s₀)‖ ≤
        (Real.exp 2 * Real.sqrt (2 * Real.pi)) *
          Real.exp (stirlingLog (((σ + β j : ℝ) : ℂ) + (t : ℂ) * I)) := fun j ↦ by
      rw [show (β j : ℂ) + s₀ = ((σ + β j : ℝ) : ℂ) + (t : ℂ) * I by
        dsimp only [s₀]; push_cast; ring]
      exact (norm_Gamma_of_one_le_re_bounds (hre_ge1 (β j) (hβ_mem j))).2
    calc (∏ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + s₀)‖)
        ≤ ∏ j : Fin 4, ((Real.exp 2 * Real.sqrt (2 * Real.pi)) *
            Real.exp (stirlingLog (((σ + β j : ℝ) : ℂ) + (t : ℂ) * I))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hle j
      _ = (Real.exp 2 * Real.sqrt (2 * Real.pi)) ^ 4 *
            Real.exp (∑ j : Fin 4, stirlingLog (((σ + β j : ℝ) : ℂ) + (t : ℂ) * I)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Real.exp_sum]
  have hden_prod : (Real.exp (-2) * Real.sqrt (2 * Real.pi)) ^ 4 *
        Real.exp (∑ i : Fin 4, stirlingLog (((σ + α i : ℝ) : ℂ) + (t : ℂ) * I)) ≤
      ∏ i : Fin 4, ‖Complex.Gamma ((α i : ℂ) + s₀)‖ := by
    have hle : ∀ i : Fin 4, (Real.exp (-2) * Real.sqrt (2 * Real.pi)) *
          Real.exp (stirlingLog (((σ + α i : ℝ) : ℂ) + (t : ℂ) * I)) ≤
        ‖Complex.Gamma ((α i : ℂ) + s₀)‖ := fun i ↦ by
      rw [show (α i : ℂ) + s₀ = ((σ + α i : ℝ) : ℂ) + (t : ℂ) * I by
        dsimp only [s₀]; push_cast; ring]
      exact (norm_Gamma_of_one_le_re_bounds (hre_ge1 (α i) (hα_mem i))).1
    calc (Real.exp (-2) * Real.sqrt (2 * Real.pi)) ^ 4 *
          Real.exp (∑ i : Fin 4, stirlingLog (((σ + α i : ℝ) : ℂ) + (t : ℂ) * I))
        = ∏ i : Fin 4, ((Real.exp (-2) * Real.sqrt (2 * Real.pi)) *
            Real.exp (stirlingLog (((σ + α i : ℝ) : ℂ) + (t : ℂ) * I))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Real.exp_sum]
      _ ≤ ∏ i : Fin 4, ‖Complex.Gamma ((α i : ℂ) + s₀)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hle i
  have hsum_α : (∑ i : Fin 4, α i) = ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i := by
    have hsplit : (Finset.univ : Finset (Fin 4)) = insert 0 ({1, 2, 3} : Finset (Fin 4)) := by
      decide
    have hnotmem : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)) := by decide
    rw [hsplit, Finset.sum_insert hnotmem, hα0, zero_add]
  have hexp_diff :
      (∑ j : Fin 4, stirlingLog (((σ + β j : ℝ) : ℂ) + (t : ℂ) * I)) -
        (∑ i : Fin 4, stirlingLog (((σ + α i : ℝ) : ℂ) + (t : ℂ) * I)) ≤
      48 * M + E₀ * Real.log ‖s₀‖ := by
    have hb_sum : (∑ j : Fin 4, (stirlingLog (((σ + β j : ℝ) : ℂ) + (t : ℂ) * I) -
        (stirlingLog s₀ + β j * Real.log ‖s₀‖))) ≤ 24 * M := by
      have h1 : (∑ j : Fin 4, (stirlingLog (((σ + β j : ℝ) : ℂ) + (t : ℂ) * I) -
          (stirlingLog s₀ + β j * Real.log ‖s₀‖))) ≤ ∑ _ : Fin 4, (6 * M) :=
        Finset.sum_le_sum fun j _ ↦
          (le_abs_self _).trans (abs_stirlingLog_shift_sub_le hM_nn (hβ_mem j) hσ)
      exact h1.trans_eq (by simp; ring)
    have ha_sum : (∑ i : Fin 4, -(stirlingLog (((σ + α i : ℝ) : ℂ) + (t : ℂ) * I) -
        (stirlingLog s₀ + α i * Real.log ‖s₀‖))) ≤ 24 * M := by
      have h1 : (∑ i : Fin 4, -(stirlingLog (((σ + α i : ℝ) : ℂ) + (t : ℂ) * I) -
          (stirlingLog s₀ + α i * Real.log ‖s₀‖))) ≤ ∑ _ : Fin 4, (6 * M) :=
        Finset.sum_le_sum fun i _ ↦
          (neg_le_abs _).trans (abs_stirlingLog_shift_sub_le hM_nn (hα_mem i) hσ)
      exact h1.trans_eq (by simp; ring)
    have hid : (∑ j : Fin 4, stirlingLog (((σ + β j : ℝ) : ℂ) + (t : ℂ) * I)) -
        (∑ i : Fin 4, stirlingLog (((σ + α i : ℝ) : ℂ) + (t : ℂ) * I)) =
        (∑ j : Fin 4, (stirlingLog (((σ + β j : ℝ) : ℂ) + (t : ℂ) * I) -
          (stirlingLog s₀ + β j * Real.log ‖s₀‖))) +
        (∑ i : Fin 4, -(stirlingLog (((σ + α i : ℝ) : ℂ) + (t : ℂ) * I) -
          (stirlingLog s₀ + α i * Real.log ‖s₀‖))) + E₀ * Real.log ‖s₀‖ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, hsum_α]
      dsimp only [E₀]
      ring
    linarith
  have hden_pos : 0 < (Real.exp (-2) * Real.sqrt (2 * Real.pi)) ^ 4 *
      Real.exp (∑ i : Fin 4, stirlingLog (((σ + α i : ℝ) : ℂ) + (t : ℂ) * I)) := by
    positivity
  calc (∏ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + s₀)‖) /
        (∏ i : Fin 4, ‖Complex.Gamma ((α i : ℂ) + s₀)‖)
      ≤ ((Real.exp 2 * Real.sqrt (2 * Real.pi)) ^ 4 *
          Real.exp (∑ j : Fin 4, stirlingLog (((σ + β j : ℝ) : ℂ) + (t : ℂ) * I))) /
          ((Real.exp (-2) * Real.sqrt (2 * Real.pi)) ^ 4 *
            Real.exp (∑ i : Fin 4, stirlingLog (((σ + α i : ℝ) : ℂ) + (t : ℂ) * I))) :=
        div_le_div₀ (by positivity) hnum_prod hden_pos hden_prod
    _ = Real.exp 16 * Real.exp
          ((∑ j : Fin 4, stirlingLog (((σ + β j : ℝ) : ℂ) + (t : ℂ) * I)) -
            (∑ i : Fin 4, stirlingLog (((σ + α i : ℝ) : ℂ) + (t : ℂ) * I))) := by
        have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
        rw [mul_div_mul_comm, ← Real.exp_sub, mul_pow, mul_pow,
          mul_div_mul_right _ _ (pow_ne_zero 4 hsqrt_ne),
          ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_sub]
        congr 2; push_cast; ring
    _ ≤ Real.exp 16 * Real.exp (48 * M + E₀ * Real.log ‖s₀‖) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_diff) (Real.exp_pos _).le
    _ = Real.exp (16 + 48 * M) * ‖s₀‖ ^ E₀ := by
        rw [Real.exp_add, Real.exp_add, Real.rpow_def_of_pos hs₀_pos, mul_comm (Real.log ‖s₀‖) E₀]
        ring

/-! ### 3. Holomorphicity, vertical integrability, and contour-shift ingredients -/

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (u : ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) u) :
    DifferentiableAt ℂ (fun z ↦ ∏ i ∈ s, f i z) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma four_one_stirling_exponent_eq (α β : Fin 4 → ℝ) (hα0 : α 0 = 0) (σ : ℝ) :
    ((∑ j : Fin 4,
        if j.val < 4 then ((β j : ℂ)).re + σ - 1 / 2
        else -((1 - (β j : ℂ)).re - σ - 1 / 2)) +
      ∑ i : Fin 4,
        if i.val < 1 then (1 - (α i : ℂ)).re - σ - 1 / 2
        else -(((α i : ℂ)).re + σ - 1 / 2)) =
      (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i) := by
  have hb : (∑ j : Fin 4, if j.val < 4 then ((β j : ℂ)).re + σ - 1 / 2
      else -((1 - (β j : ℂ)).re - σ - 1 / 2)) = ∑ j : Fin 4, (β j + σ - 1 / 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd j.isLt h)]
    simp
  have ha : (∑ i : Fin 4, if i.val < 1 then (1 - (α i : ℂ)).re - σ - 1 / 2
      else -(((α i : ℂ)).re + σ - 1 / 2)) =
      (1 - σ - 1 / 2) + ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), -(α i + σ - 1 / 2) := by
    rw [Fin.sum_univ_four]
    have hs123 : ({1, 2, 3} : Finset (Fin 4)) = insert 1 (insert 2 {3}) := rfl
    rw [hs123, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp [hα0]
    ring
  rw [hb, ha]
  have hs123 : ({1, 2, 3} : Finset (Fin 4)) = insert 1 (insert 2 {3}) := rfl
  rw [hs123, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp_rw [Fin.sum_univ_four]
  ring

private lemma differentiableAt_meijerGKernel_four_one (α β : Fin 4 → ℝ) (hα0 : α 0 = 0)
    {c : ℝ} (hc_lo : ∀ j : Fin 4, -β j < c) {u : ℂ}
    (hu_re : c ≤ u.re) (hu_ne : ∀ m : ℕ, u ≠ ((m + 1 : ℕ) : ℂ)) :
    DifferentiableAt ℂ
      (meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))) u := by
  have hK : meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) =
      fun z ↦ Gamma (1 - z) *
        ((∏ j : Fin 4, Gamma ((β j : ℂ) + z)) *
          (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), (Gamma ((α i : ℂ) + z))⁻¹)) := by
    ext z
    rw [meijerGKernel_four_one_eq α β hα0 z, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  rw [hK]
  refine DifferentiableAt.mul ?_ (DifferentiableAt.mul ?_ ?_)
  · refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp u
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
    exact hu_ne m (by push_cast; linear_combination -hm)
  · refine differentiableAt_finset_prod Finset.univ _ u fun j _ ↦ ?_
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp u
      ((differentiableAt_const (β j : ℂ)).add differentiableAt_id)
    have hre := congrArg Complex.re hm
    simp only [add_re, ofReal_re, neg_re, natCast_re] at hre
    linarith [hc_lo j, Nat.cast_nonneg (α := ℝ) m]
  · refine differentiableAt_finset_prod ({1, 2, 3} : Finset (Fin 4)) _ u fun i _ ↦ ?_
    exact Complex.differentiable_one_div_Gamma.differentiableAt.comp u
      ((differentiableAt_const (α i : ℂ)).add differentiableAt_id)

private lemma integrable_meijerGKernel_four_one_vertical (α β : Fin 4 → ℝ) (hα0 : α 0 = 0)
    (hsum : (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i) < -1)
    {σ : ℝ} (hσ_lo : ∀ j : Fin 4, -β j < σ) (hσ_ne : ∀ m : ℕ, σ ≠ (m + 1 : ℝ))
    {w : ℂ} (hw : w ≠ 0) :
    Integrable (fun t : ℝ ↦
      Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * Complex.log w) *
        meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
          ((σ : ℂ) + (t : ℂ) * I)) volume := by
  let E₀ : ℝ := (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i)
  let F : ℝ → ℂ := fun t ↦
    Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * Complex.log w) *
      meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) ((σ : ℂ) + (t : ℂ) * I)
  have hcont : Continuous F := by
    refine Continuous.mul (by fun_prop) ?_
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hd : DifferentiableAt ℂ
        (meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)))
        ((σ : ℂ) + (t : ℂ) * I) :=
      differentiableAt_meijerGKernel_four_one α β hα0 hσ_lo (by simp) fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, natCast_re] at hre
        push_cast at hre
        exact hσ_ne m hre
    have harg_cont : Continuous (fun s : ℝ ↦ (σ : ℂ) + (s : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact ContinuousAt.comp
      (g := meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)))
      (f := fun s : ℝ ↦ (σ : ℂ) + (s : ℂ) * I)
      hd.continuousAt harg_cont.continuousAt
  obtain ⟨C, T₀, hC, hT₀, hbd⟩ := exists_vertical_strip_meijerGKernel_bounds
    (m := 4) (n := 1) (p := 4) (q := 4) le_rfl (by decide)
    (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) σ σ
  obtain ⟨t_max, _, ht_max⟩ := (isCompact_Icc (a := -T₀) (b := T₀)).exists_isMaxOn
    ⟨0, ⟨by linarith, by linarith⟩⟩ (hcont.norm.continuousOn)
  let K₀ : ℝ := max (‖F t_max‖ * (1 + T₀) ^ (-E₀)) (‖w‖ ^ (-σ) * C * (2 : ℝ) ^ (-E₀))
  have hE₀_neg : E₀ < 0 := by dsimp only [E₀]; linarith
  have h_gt : 1 < -E₀ := by dsimp only [E₀]; linarith
  have hint_maj : Integrable (fun t : ℝ ↦ K₀ * (1 + |t|) ^ E₀) volume := by
    have h1 := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := -E₀)
      (by simpa [Module.finrank_self] using h_gt)).const_mul K₀
    simpa [Real.norm_eq_abs, neg_neg] using h1
  refine hint_maj.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rcases le_or_gt T₀ |t| with ht_ge | ht_lt
  · have ht1 : 1 ≤ |t| := hT₀.trans ht_ge
    have hre_σ : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    have him_t : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
    have hK_t := hbd σ (left_mem_Icc.mpr le_rfl) t ht_ge
    rw [four_one_stirling_exponent_eq α β hα0 σ,
      show -Real.pi / 2 * (2 * (((4 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) -
        (((4 : ℕ) : ℝ) + ((4 : ℕ) : ℝ))) * |t| = -Real.pi * |t| by push_cast; ring] at hK_t
    have hexp_le : Real.exp (t * w.arg) * Real.exp (-Real.pi * |t|) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]
      refine Real.exp_le_exp.mpr ?_
      have h1 : t * w.arg ≤ |t| * |w.arg| :=
        (le_abs_self _).trans (by rw [abs_mul, mul_comm])
      nlinarith [Complex.abs_arg_le_pi w, abs_nonneg t]
    have hpow_le : |t| ^ E₀ ≤ (2 : ℝ) ^ (-E₀) * (1 + |t|) ^ E₀ := by
      have hhalf : (1 + |t|) / 2 ≤ |t| := by linarith
      calc |t| ^ E₀ ≤ ((1 + |t|) / 2) ^ E₀ :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hhalf hE₀_neg.le
        _ = (2 : ℝ) ^ (-E₀) * (1 + |t|) ^ E₀ := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), mul_comm]
    calc ‖F t‖
        = ‖Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * Complex.log w)‖ *
            ‖meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
              ((σ : ℂ) + (t : ℂ) * I)‖ := by dsimp only [F]; rw [norm_mul]
      _ = ‖w‖ ^ (-σ) * Real.exp (t * w.arg) *
            ‖meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
              ((σ : ℂ) + (t : ℂ) * I)‖ := by rw [norm_exp_neg_mul_log_eq hw, hre_σ, him_t]
      _ ≤ ‖w‖ ^ (-σ) * Real.exp (t * w.arg) * (C * |t| ^ E₀ * Real.exp (-Real.pi * |t|)) :=
          mul_le_mul_of_nonneg_left hK_t (by positivity)
      _ = ‖w‖ ^ (-σ) * C * |t| ^ E₀ * (Real.exp (t * w.arg) * Real.exp (-Real.pi * |t|)) := by
          ring
      _ ≤ ‖w‖ ^ (-σ) * C * |t| ^ E₀ * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ ‖w‖ ^ (-σ) * C * ((2 : ℝ) ^ (-E₀) * (1 + |t|) ^ E₀) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (‖w‖ ^ (-σ) * C * (2 : ℝ) ^ (-E₀)) * (1 + |t|) ^ E₀ := by ring
      _ ≤ K₀ * (1 + |t|) ^ E₀ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  · have hmem : t ∈ Icc (-T₀) T₀ := abs_le.mp ht_lt.le
    have hft : ‖F t‖ ≤ ‖F t_max‖ := ht_max hmem
    have h1t : 1 ≤ (1 + T₀) ^ (-E₀) * (1 + |t|) ^ E₀ := by
      have hle : 1 + |t| ≤ 1 + T₀ := by linarith
      have hpow : (1 + T₀) ^ E₀ ≤ (1 + |t|) ^ E₀ :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle hE₀_neg.le
      have hmul :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by linarith : 0 ≤ 1 + T₀) (-E₀))
      rwa [← Real.rpow_add (by linarith : 0 < 1 + T₀), neg_add_cancel, Real.rpow_zero] at hmul
    calc ‖F t‖ ≤ ‖F t_max‖ * 1 := by linarith
      _ ≤ ‖F t_max‖ * ((1 + T₀) ^ (-E₀) * (1 + |t|) ^ E₀) :=
          mul_le_mul_of_nonneg_left h1t (norm_nonneg _)
      _ = (‖F t_max‖ * (1 + T₀) ^ (-E₀)) * (1 + |t|) ^ E₀ := by ring
      _ ≤ K₀ * (1 + |t|) ^ E₀ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)

private lemma meijerGKernel_four_one_residue (α β : Fin 4 → ℝ) (hα0 : α 0 = 0)
    {c : ℝ} (hc_lo : ∀ j : Fin 4, -β j < c) (hc_hi : c < 1) (n : ℕ) :
    ∃ L : ℂ, Tendsto
      (fun u : ℂ ↦
        meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) u -
          (((((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) : ℝ) : ℂ) *
            ((((∏ j : Fin 4, Real.Gamma (β j + ((n + 1 : ℕ) : ℝ))) /
              (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)),
                Real.Gamma (α i + ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ)))) *
            (u - ((n + 1 : ℕ) : ℂ))⁻¹)
      (𝓝[≠] ((n + 1 : ℕ) : ℂ)) (𝓝 L) := by
  let G_reg : ℂ → ℂ := fun u ↦
    (∏ j : Fin 4, Gamma ((β j : ℂ) + u)) *
      (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), (Gamma ((α i : ℂ) + u))⁻¹)
  have hG_diff : DifferentiableAt ℂ G_reg ((n + 1 : ℕ) : ℂ) := by
    refine DifferentiableAt.mul
      (differentiableAt_finset_prod Finset.univ _ ((n + 1 : ℕ) : ℂ) fun j _ ↦ ?_)
      (differentiableAt_finset_prod ({1, 2, 3} : Finset (Fin 4)) _ ((n + 1 : ℕ) : ℂ) fun i _ ↦ ?_)
    · refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp ((n + 1 : ℕ) : ℂ)
        ((differentiableAt_const (β j : ℂ)).add differentiableAt_id)
      have hre := congrArg Complex.re hm
      simp only [add_re, ofReal_re, natCast_re, neg_re] at hre
      push_cast at hre
      linarith [hc_lo j, hc_hi, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    · exact Complex.differentiable_one_div_Gamma.differentiableAt.comp ((n + 1 : ℕ) : ℂ)
        ((differentiableAt_const (α i : ℂ)).add differentiableAt_id)
  obtain ⟨L₀, hL₀⟩ := Complex.tendsto_gamma_one_sub_sub_residue_nat_succ n
  obtain ⟨L, hL⟩ := Complex.tendsto_mul_holomorphic_sub_residue hL₀ hG_diff
  have hK_eq : meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) =
      fun u ↦ Gamma (1 - u) * G_reg u := by
    ext u
    rw [meijerGKernel_four_one_eq α β hα0 u, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  have hres_eq :
      (((-1 : ℂ) ^ (n + 1) / (n.factorial : ℂ)) * G_reg ((n + 1 : ℕ) : ℂ)) =
        ((((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) : ℝ) : ℂ) *
          ((((∏ j : Fin 4, Real.Gamma (β j + ((n + 1 : ℕ) : ℝ))) /
            (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)),
              Real.Gamma (α i + ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ))) := by
    dsimp only [G_reg]
    rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
    simp_rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.Gamma_ofReal]
    push_cast
    rfl
  refine ⟨L, ?_⟩
  rwa [hK_eq, ← hres_eq]

private lemma meijerGKernel_four_one_partial_sum (α β : Fin 4 → ℝ) (hα0 : α 0 = 0)
    (hsum : (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i) < -1)
    {c : ℝ} (hc_lo : ∀ j : Fin 4, -β j < c) (hc_hi : c < 1)
    {w : ℂ} (hw : w ≠ 0) (N : ℕ) :
    MeasureTheory.holomorphicMellinInv ((N : ℝ) + 3 / 2)
        (meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))) w -
      MeasureTheory.holomorphicMellinInv c
        (meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))) w =
      ∑ n ∈ Finset.range (N + 1),
        (((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) : ℝ) : ℂ) *
          ((((∏ j : Fin 4, Real.Gamma (β j + ((n + 1 : ℕ) : ℝ))) /
            (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)),
              Real.Gamma (α i + ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ)) *
          w ^ (-((n + 1 : ℕ) : ℤ)) := by
  let σN : ℝ := (N : ℝ) + 3 / 2
  have hc_lt : c < σN := by dsimp only [σN]; linarith [Nat.cast_nonneg (α := ℝ) N]
  let p : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ)
  let r : ℕ → ℂ := fun n ↦
    (((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) : ℝ) : ℂ) *
      ((((∏ j : Fin 4, Real.Gamma (β j + ((n + 1 : ℕ) : ℝ))) /
        (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)),
          Real.Gamma (α i + ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ))
  have hres : ∀ n : ℕ, ∃ L : ℂ, Tendsto
      (fun u : ℂ ↦
        meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) u - r n * (u - p n)⁻¹)
      (𝓝[≠] (p n)) (𝓝 L) := fun n ↦ meijerGKernel_four_one_residue α β hα0 hc_lo hc_hi n
  choose L hL using hres
  have hint₁ := integrable_meijerGKernel_four_one_vertical α β hα0 hsum hc_lo
    (fun m heq ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) hw
  have hint₂ := integrable_meijerGKernel_four_one_vertical α β hα0 hsum
    (fun j ↦ by linarith [hc_lo j, Nat.cast_nonneg (α := ℝ) N])
    (fun m (heq : σN = (m : ℝ) + 1) ↦ by
      dsimp only [σN] at heq
      have h2 : (2 * N + 3 : ℤ) = 2 * m + 2 := by
        exact_mod_cast (by linarith : 2 * (N : ℝ) + 3 = 2 * (m : ℝ) + 2)
      omega)
    hw
  let E₀ : ℝ := (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i)
  have hE₀_neg : E₀ < 0 := by dsimp only [E₀]; linarith
  obtain ⟨C, T₀, hC, hT₀, hbd⟩ := exists_vertical_strip_meijerGKernel_bounds
    (m := 4) (n := 1) (p := 4) (q := 4) le_rfl (by decide)
    (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) c σN
  have hhoriz : ∀ ε > 0, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ |R| → ∀ σ ∈ Icc c σN,
      ‖Complex.exp (-((σ : ℂ) + (R : ℂ) * I) * Complex.log w) *
        meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
          ((σ : ℂ) + (R : ℂ) * I)‖ ≤ ε := by
    intro ε hε
    let M_w : ℝ := max (‖w‖ ^ (-c)) (‖w‖ ^ (-σN))
    have hM_w : 0 < M_w := lt_max_of_lt_left (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) _)
    have hlim : Tendsto (fun x : ℝ ↦ M_w * C * x ^ E₀) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (show 0 < -E₀ by linarith)).const_mul (M_w * C)
      simpa [neg_neg, mul_zero] using h1
    obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨max R₁ T₀, by positivity, fun R hR σ hσ ↦ ?_⟩
    have hR_ge_T₀ : T₀ ≤ |R| := (le_max_right R₁ T₀).trans hR
    have hR_ge_R₁ : R₁ ≤ |R| := (le_max_left R₁ T₀).trans hR
    have hre_σ : ((σ : ℂ) + (R : ℂ) * I).re = σ := by simp
    have him_R : ((σ : ℂ) + (R : ℂ) * I).im = R := by simp
    have hpow_w : ‖w‖ ^ (-σ) ≤ M_w := by
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      rcases le_or_gt 1 ‖w‖ with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hσ.1)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hwn h1.le (neg_le_neg hσ.2)).trans
          (le_max_right _ _)
    have hK_R := hbd σ hσ R hR_ge_T₀
    rw [four_one_stirling_exponent_eq α β hα0 σ,
      show -Real.pi / 2 * (2 * (((4 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) -
        (((4 : ℕ) : ℝ) + ((4 : ℕ) : ℝ))) * |R| = -Real.pi * |R| by push_cast; ring] at hK_R
    have hexp_le : Real.exp (R * w.arg) * Real.exp (-Real.pi * |R|) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]
      refine Real.exp_le_exp.mpr ?_
      have h1 : R * w.arg ≤ |R| * |w.arg| :=
        (le_abs_self _).trans (by rw [abs_mul, mul_comm])
      nlinarith [Complex.abs_arg_le_pi w, abs_nonneg R]
    have hdist := (hR₁ |R| hR_ge_R₁).le
    rw [dist_zero_right, Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg hM_w.le hC.le) (Real.rpow_nonneg (by linarith) _))] at hdist
    calc ‖Complex.exp (-((σ : ℂ) + (R : ℂ) * I) * Complex.log w) *
            meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
              ((σ : ℂ) + (R : ℂ) * I)‖
        = ‖w‖ ^ (-σ) * Real.exp (R * w.arg) *
            ‖meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
              ((σ : ℂ) + (R : ℂ) * I)‖ := by
          rw [norm_mul, norm_exp_neg_mul_log_eq hw, hre_σ, him_R]
      _ ≤ M_w * Real.exp (R * w.arg) * (C * |R| ^ E₀ * Real.exp (-Real.pi * |R|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpow_w (Real.exp_pos _).le) hK_R
            (norm_nonneg _) (by positivity)
      _ = M_w * C * |R| ^ E₀ * (Real.exp (R * w.arg) * Real.exp (-Real.pi * |R|)) := by ring
      _ ≤ M_w * C * |R| ^ E₀ * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ ε := by simpa only [mul_one] using hdist
  have hshift := MeasureTheory.holomorphicMellinInv_sub_eq_of_simple_poles
    (c₁ := c) (c₂ := σN) hc_lt
    (φ := meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)))
    (w := w) (Finset.range (N + 1)) p r L
    (fun n hn ↦ by
      have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hp_re : (p n).re = (n : ℝ) + 1 := by simp [p]
      rw [mem_Ioo, hp_re]
      constructor
      · linarith [Nat.cast_nonneg (α := ℝ) n]
      · have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
        dsimp only [σN]; linarith)
    (fun m _ n _ hmn ↦ by
      have h1 : m + 1 = n + 1 := Nat.cast_injective hmn
      omega)
    (fun u hu hne ↦ differentiableAt_meijerGKernel_four_one α β hα0 hc_lo hu.1 fun m hm ↦ by
      have hm_le : m ≤ N := by
        have hre : u.re = (m : ℝ) + 1 := by simp [hm]
        have : (m : ℝ) + 1 ≤ σN := hre ▸ hu.2
        have : (m : ℝ) ≤ (N : ℝ) + 1 / 2 := by dsimp only [σN] at this; linarith
        exact Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (m : ℝ) < (N : ℝ) + 1))
      exact hne m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)) hm)
    (fun n _ ↦ hL n) hint₁ hint₂ hhoriz
  rw [hshift]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp_pow : Complex.exp (-p n * Complex.log w) = w ^ (-((n + 1 : ℕ) : ℤ)) := by
    have hcast : (Int.cast (-((n + 1 : ℕ) : ℤ)) : ℂ) = -p n := by
      dsimp only [p]; push_cast; rfl
    rw [← hcast, exp_intCast_mul, Complex.exp_log hw]
  rw [hexp_pow, mul_comm]

/-! ### 4. Right-contour tail vanishing and residue summability -/

private lemma tendsto_holomorphicMellinInv_meijerGKernel_four_one_right
    (α β : Fin 4 → ℝ) (hα0 : α 0 = 0)
    (hsum : (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i) < -1)
    {w : ℂ} (hw : 1 < ‖w‖) :
    Tendsto
      (fun N : ℕ ↦
        MeasureTheory.holomorphicMellinInv ((N : ℝ) + 3 / 2)
          (meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))) w)
      atTop (𝓝 0) := by
  let M : ℝ := 1 + (∑ j : Fin 4, |β j|) + (∑ i : Fin 4, |α i|)
  let E₀ : ℝ := (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i)
  obtain ⟨C, hC, hdiv⟩ := norm_meijerGKernel_four_one_prod_div_le α β hα0
  have hE₀_neg : E₀ < 0 := by dsimp only [E₀]; linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have h_gt : 1 < -E₀ := by dsimp only [E₀]; linarith
  have hint_E₀ : Integrable (fun t : ℝ ↦ (1 + |t|) ^ E₀) volume := by
    have h1 := integrable_one_add_norm (E := ℝ) (μ := volume) (r := -E₀)
      (by simpa [Module.finrank_self] using h_gt)
    simpa [Real.norm_eq_abs, neg_neg] using h1
  let I₀ : ℝ := ∫ t : ℝ, (1 + |t|) ^ E₀
  let C_fin : ℝ := C * Real.sqrt 2 ^ (-E₀) * I₀ * ‖w‖ ^ (-(3 / 2 : ℝ))
  let N₀ : ℕ := ⌈2 * M + 2⌉₊
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖MeasureTheory.holomorphicMellinInv ((N : ℝ) + 3 / 2)
        (meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))) w‖ ≤
        C_fin * (‖w‖⁻¹) ^ N := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    let σN : ℝ := (N : ℝ) + 3 / 2
    have hσN : 2 * M + 2 ≤ σN := by
      have h1 : 2 * M + 2 ≤ (N₀ : ℝ) := Nat.le_ceil _
      have h2 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [σN]; linarith
    have hint_t : Integrable (fun t : ℝ ↦
        (2 * Real.pi * C * Real.sqrt 2 ^ (-E₀) * ‖w‖ ^ (-σN)) * (1 + |t|) ^ E₀) volume :=
      hint_E₀.const_mul _
    have hpt : ∀ t : ℝ,
        ‖Complex.exp (-((σN : ℂ) + (t : ℂ) * I) * Complex.log w) *
          meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
            ((σN : ℂ) + (t : ℂ) * I)‖ ≤
          (2 * Real.pi * C * Real.sqrt 2 ^ (-E₀) * ‖w‖ ^ (-σN)) * (1 + |t|) ^ E₀ := by
      intro t
      let u : ℂ := (σN : ℂ) + (t : ℂ) * I
      have hu_re : u.re = σN := by simp [u]
      have hu_im : u.im = t := by simp [u]
      have h1u : 1 - u = -(N : ℂ) - 1 / 2 - (t : ℂ) * I := by
        dsimp only [u, σN]; push_cast; ring
      have hprod_α : ‖Complex.Gamma u‖ *
          (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), ‖Complex.Gamma ((α i : ℂ) + u)‖) =
          ∏ i : Fin 4, ‖Complex.Gamma ((α i : ℂ) + u)‖ := by
        have hsplit : (Finset.univ : Finset (Fin 4)) =
            insert 0 ({1, 2, 3} : Finset (Fin 4)) := by decide
        have hnotmem : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)) := by decide
        rw [hsplit, Finset.prod_insert hnotmem, hα0, ofReal_zero, zero_add]
      have hK_norm :
          ‖meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) u‖ =
            (Real.pi / Real.cosh (Real.pi * t)) *
              ((∏ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + u)‖) /
                (∏ i : Fin 4, ‖Complex.Gamma ((α i : ℂ) + u)‖)) := by
        rw [meijerGKernel_four_one_eq α β hα0 u, norm_mul, norm_div, norm_prod, norm_prod, h1u,
          norm_Gamma_neg_nat_sub_half_sub_mul_I N t,
          show (N : ℂ) + 3 / 2 + (t : ℂ) * I = u by dsimp only [u, σN]; push_cast; ring,
          ← hprod_α]
        ring
      have hnorm_u_ge : (1 + |t|) / Real.sqrt 2 ≤ ‖u‖ := by
        have hσN_sq : 1 ≤ σN ^ 2 := by
          dsimp only [σN]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
        have h1 : (1 + |t|) ^ 2 ≤ 2 * (σN ^ 2 + t ^ 2) := by
          nlinarith [sq_abs t, sq_nonneg (|t| - 1), hσN_sq]
        have h2 : 1 + |t| ≤ Real.sqrt 2 * Real.sqrt (σN ^ 2 + t ^ 2) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + |t|), ← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt h1
        have hnorm_u : ‖u‖ = Real.sqrt (σN ^ 2 + t ^ 2) := by
          simpa [u] using Complex.norm_add_mul_I σN t
        rw [hnorm_u, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        linarith
      have hrpow_u : ‖u‖ ^ E₀ ≤ Real.sqrt 2 ^ (-E₀) * (1 + |t|) ^ E₀ := by
        have hs2 : (0 : ℝ) ≤ Real.sqrt 2 := (Real.sqrt_pos.mpr (by norm_num)).le
        calc ‖u‖ ^ E₀ ≤ ((1 + |t|) / Real.sqrt 2) ^ E₀ :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_u_ge hE₀_neg.le
          _ = Real.sqrt 2 ^ (-E₀) * (1 + |t|) ^ E₀ := by
              rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
                Real.inv_rpow hs2, ← Real.rpow_neg hs2, mul_comm]
      calc ‖Complex.exp (-u * Complex.log w) *
              meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) u‖
          = ‖w‖ ^ (-σN) * Real.exp (t * w.arg) *
              ‖meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) u‖ := by
            rw [norm_mul, norm_exp_neg_mul_log_eq hw_ne, hu_re, hu_im]
        _ = ‖w‖ ^ (-σN) * Real.pi * (Real.exp (t * w.arg) / Real.cosh (Real.pi * t)) *
              ((∏ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + u)‖) /
                (∏ i : Fin 4, ‖Complex.Gamma ((α i : ℂ) + u)‖)) := by
            rw [hK_norm]; ring
        _ ≤ ‖w‖ ^ (-σN) * Real.pi * 2 * (C * ‖u‖ ^ E₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (exp_mul_arg_div_cosh_le w t) (by positivity))
              (hdiv σN t hσN) (by positivity) (by positivity)
        _ ≤ ‖w‖ ^ (-σN) * Real.pi * 2 * (C * (Real.sqrt 2 ^ (-E₀) * (1 + |t|) ^ E₀)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_u hC.le) (by positivity)
        _ = (2 * Real.pi * C * Real.sqrt 2 ^ (-E₀) * ‖w‖ ^ (-σN)) * (1 + |t|) ^ E₀ := by ring
    have hw_pow : ‖w‖ ^ (-σN) = ‖w‖ ^ (-(3 / 2 : ℝ)) * (‖w‖⁻¹) ^ N := by
      dsimp only [σN]
      rw [neg_add, Real.rpow_add hw_pos, Real.rpow_neg hw_pos.le, Real.rpow_natCast,
        inv_pow, mul_comm]
    have hM_val : M = 1 + (∑ j : Fin 4, |β j|) + (∑ i : Fin 4, |α i|) := rfl
    have hσN_lo : ∀ j : Fin 4, -β j < σN := fun j ↦ by
      have hj : |β j| ≤ M := by
        have h1 := Finset.single_le_sum (s := Finset.univ) (f := fun k ↦ |β k|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
        have h2 : 0 ≤ ∑ i : Fin 4, |α i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      linarith [(abs_le.mp hj).1, abs_nonneg (β j)]
    have hσN_ne : ∀ m : ℕ, σN ≠ (m : ℝ) + 1 := fun m heq ↦ by
      dsimp only [σN] at heq
      have h2 : (2 * N + 3 : ℤ) = 2 * m + 2 := by
        exact_mod_cast (by linarith : 2 * (N : ℝ) + 3 = 2 * (m : ℝ) + 2)
      omega
    have hint_u : Integrable (fun t : ℝ ↦
        Complex.exp (-((σN : ℂ) + (t : ℂ) * I) * Complex.log w) *
          meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
            ((σN : ℂ) + (t : ℂ) * I)) volume :=
      integrable_meijerGKernel_four_one_vertical α β hα0 hsum hσN_lo hσN_ne hw_ne
    have hpi_norm : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [MeasureTheory.holomorphicMellinInv_apply, norm_smul, norm_inv, hpi_norm]
    have hint_le : ‖∫ t : ℝ, Complex.exp (-((σN : ℂ) + (t : ℂ) * I) * Complex.log w) •
        meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
          ((σN : ℂ) + (t : ℂ) * I)‖ ≤
        (2 * Real.pi * C * Real.sqrt 2 ^ (-E₀) * ‖w‖ ^ (-σN)) * I₀ := by
      calc ‖∫ t : ℝ, _‖ ≤ ∫ t : ℝ, ‖Complex.exp (-((σN : ℂ) + (t : ℂ) * I) * Complex.log w) *
              meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
                ((σN : ℂ) + (t : ℂ) * I)‖ := by
            simpa only [smul_eq_mul] using norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, (2 * Real.pi * C * Real.sqrt 2 ^ (-E₀) * ‖w‖ ^ (-σN)) * (1 + |t|) ^ E₀ :=
            integral_mono hint_u.norm hint_t hpt
        _ = (2 * Real.pi * C * Real.sqrt 2 ^ (-E₀) * ‖w‖ ^ (-σN)) * I₀ :=
            integral_const_mul _ _
    calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, _‖
        ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi * C * Real.sqrt 2 ^ (-E₀) * ‖w‖ ^ (-σN)) * I₀) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = C * Real.sqrt 2 ^ (-E₀) * I₀ * ‖w‖ ^ (-σN) := by field_simp [Real.pi_ne_zero]
      _ = C_fin * (‖w‖⁻¹) ^ N := by rw [hw_pow]; dsimp only [C_fin]; ring
  refine squeeze_zero_norm' hbound ?_
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hw_pos.le)
    (inv_lt_one_of_one_lt₀ hw)).const_mul C_fin
  simpa using hlim

private lemma summable_meijerGKernel_four_one_residue (α β : Fin 4 → ℝ) (hα0 : α 0 = 0)
    (hsum : (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i) < -1)
    {w : ℂ} (hw : 1 < ‖w‖) :
    Summable fun n : ℕ ↦
      (((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) : ℝ) : ℂ) *
        ((((∏ j : Fin 4, Real.Gamma (β j + ((n + 1 : ℕ) : ℝ))) /
          (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)),
            Real.Gamma (α i + ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ)) *
        w ^ (-((n + 1 : ℕ) : ℤ)) := by
  let M : ℝ := 1 + (∑ j : Fin 4, |β j|) + (∑ i : Fin 4, |α i|)
  let E₀ : ℝ := (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i)
  obtain ⟨C, hC, hdiv⟩ := norm_meijerGKernel_four_one_prod_div_le α β hα0
  have hE₀_neg : E₀ < 0 := by dsimp only [E₀]; linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  have hgeom : Summable fun n : ℕ ↦ (C * ‖w‖⁻¹) * (‖w‖⁻¹) ^ n :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hw_pos.le)
      (inv_lt_one_of_one_lt₀ hw)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  let N₀ : ℕ := ⌈2 * M + 2⌉₊
  filter_upwards [eventually_ge_atTop N₀] with n hn
  let σn : ℝ := (n : ℝ) + 1
  have hσn : 2 * M + 2 ≤ σn := by
    have h1 : 2 * M + 2 ≤ (N₀ : ℝ) := Nat.le_ceil _
    have h2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [σn]; linarith
  have hσn1 : 1 ≤ σn := by dsimp only [σn]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdiv_n :
      (∏ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + (σn : ℂ))‖) /
        (∏ i : Fin 4, ‖Complex.Gamma ((α i : ℂ) + (σn : ℂ))‖) ≤
      C * ‖(σn : ℂ)‖ ^ E₀ := by
    simpa only [ofReal_zero, zero_mul, add_zero] using hdiv σn 0 hσn
  have hnorm_σn : ‖(σn : ℂ)‖ = σn := by
    simp [Real.norm_of_nonneg (by linarith : 0 ≤ σn)]
  have hpow_le : ‖(σn : ℂ)‖ ^ E₀ ≤ 1 := by
    rw [hnorm_σn]
    exact Real.rpow_le_one_of_one_le_of_nonpos hσn1 hE₀_neg.le
  have hprod_eq :
      (n.factorial : ℝ)⁻¹ *
        ((∏ j : Fin 4, |Real.Gamma (β j + ((n + 1 : ℕ) : ℝ))|) /
          (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), |Real.Gamma (α i + ((n + 1 : ℕ) : ℝ))|)) =
      (∏ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + (σn : ℂ))‖) /
        (∏ i : Fin 4, ‖Complex.Gamma ((α i : ℂ) + (σn : ℂ))‖) := by
    have hfac : ‖Complex.Gamma ((α 0 : ℂ) + (σn : ℂ))‖ = (n.factorial : ℝ) := by
      rw [hα0, ofReal_zero, zero_add]
      have hcast : (σn : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := rfl
      rw [hcast, Complex.Gamma_ofReal, Complex.norm_real, Real.Gamma_nat_eq_factorial,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hsplit : (Finset.univ : Finset (Fin 4)) = insert 0 ({1, 2, 3} : Finset (Fin 4)) := by
      decide
    have hnotmem : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)) := by decide
    have hb_eq : ∀ j : Fin 4,
        |Real.Gamma (β j + ((n + 1 : ℕ) : ℝ))| =
          ‖Complex.Gamma ((β j : ℂ) + (σn : ℂ))‖ := fun j ↦ by
      rw [show (σn : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by dsimp only [σn]; push_cast; rfl,
        ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs]
    have ha_eq : ∀ i : Fin 4,
        |Real.Gamma (α i + ((n + 1 : ℕ) : ℝ))| =
          ‖Complex.Gamma ((α i : ℂ) + (σn : ℂ))‖ := fun i ↦ by
      rw [show (σn : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by dsimp only [σn]; push_cast; rfl,
        ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs]
    have hden_split : (∏ i : Fin 4, ‖Complex.Gamma ((α i : ℂ) + (σn : ℂ))‖) =
        ‖Complex.Gamma ((α 0 : ℂ) + (σn : ℂ))‖ *
          ∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), ‖Complex.Gamma ((α i : ℂ) + (σn : ℂ))‖ := by
      rw [hsplit, Finset.prod_insert hnotmem]
    simp_rw [hb_eq, ha_eq]
    rw [hden_split, hfac]
    ring
  have hnorm_term :
      ‖(((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) : ℝ) : ℂ) *
          ((((∏ j : Fin 4, Real.Gamma (β j + ((n + 1 : ℕ) : ℝ))) /
            (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)),
              Real.Gamma (α i + ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ)) *
          w ^ (-((n + 1 : ℕ) : ℤ))‖ =
        ((∏ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + (σn : ℂ))‖) /
          (∏ i : Fin 4, ‖Complex.Gamma ((α i : ℂ) + (σn : ℂ))‖)) *
          (‖w‖⁻¹ * (‖w‖⁻¹) ^ n) := by
    have h1 : ‖(((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) : ℝ) : ℂ)‖ = (n.factorial : ℝ)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (Nat.cast_nonneg _), one_div]
    have h2 : ‖((((∏ j : Fin 4, Real.Gamma (β j + ((n + 1 : ℕ) : ℝ))) /
        (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)),
          Real.Gamma (α i + ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ))‖ =
        (∏ j : Fin 4, |Real.Gamma (β j + ((n + 1 : ℕ) : ℝ))|) /
          (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), |Real.Gamma (α i + ((n + 1 : ℕ) : ℝ))|) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, Finset.abs_prod, Finset.abs_prod]
    have h3 : ‖w ^ (-((n + 1 : ℕ) : ℤ))‖ = ‖w‖⁻¹ * (‖w‖⁻¹) ^ n := by
      rw [norm_zpow, zpow_neg, zpow_natCast, pow_succ', mul_inv, ← inv_pow]
    rw [norm_mul, norm_mul, h1, h2, h3, ← mul_assoc, ← hprod_eq, mul_assoc]
  rw [hnorm_term]
  calc ((∏ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + (σn : ℂ))‖) /
          (∏ i : Fin 4, ‖Complex.Gamma ((α i : ℂ) + (σn : ℂ))‖)) *
        (‖w‖⁻¹ * (‖w‖⁻¹) ^ n)
      ≤ (C * ‖(σn : ℂ)‖ ^ E₀) * (‖w‖⁻¹ * (‖w‖⁻¹) ^ n) :=
        mul_le_mul_of_nonneg_right hdiv_n (by positivity)
    _ ≤ (C * 1) * (‖w‖⁻¹ * (‖w‖⁻¹) ^ n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC.le) (by positivity)
    _ = (C * ‖w‖⁻¹) * (‖w‖⁻¹) ^ n := by ring

/-! ### 5. Right-contour residue expansion of $G^{4,1}_{4,4}$ and sharpness witnesses -/

/-- **Right-contour residue expansion of $G^{4,1}_{4,4}$**: for real parameter vectors
$\alpha, \beta \in \mathbb{R}^4$ with $\alpha_0 = 0$, vertical decay exponent
$\sum_{j=0}^3 \beta_j - \sum_{i \in \{1,2,3\}} \alpha_i < -1$, contour abscissa
$\max_j (-\beta_j) < c < 1$, and all $w \in \mathbb{C}$ with $1 < \|w\|$ (including the negative
real branch cut ray $w < -1$), shifting the vertical contour rightward across the simple poles
$u = n + 1$ ($n \in \mathbb{N}$) of $\Gamma(1 - u)$ yields the convergent inverse-power series
expansion of `MeasureTheory.holomorphicMellinInv c (Complex.meijerGKernel 4 1 α β) w`. -/
theorem holomorphicMellinInv_meijerGKernel_four_one_eq_tsum
    (α β : Fin 4 → ℝ) (hα0 : α 0 = 0)
    (hsum : (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i) < -1)
    {c : ℝ} (hc_lo : ∀ j : Fin 4, -β j < c) (hc_hi : c < 1)
    {w : ℂ} (hw : 1 < ‖w‖) :
    MeasureTheory.holomorphicMellinInv c
        (meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))) w =
      - ∑' n : ℕ, (((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) : ℝ) : ℂ) *
        ((((∏ j : Fin 4, Real.Gamma (β j + ((n + 1 : ℕ) : ℝ))) /
          (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), Real.Gamma (α i + ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ)) *
        w ^ (-((n + 1 : ℕ) : ℤ)) := by
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
  let term : ℕ → ℂ := fun n ↦
    (((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) : ℝ) : ℂ) *
      ((((∏ j : Fin 4, Real.Gamma (β j + ((n + 1 : ℕ) : ℝ))) /
        (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), Real.Gamma (α i + ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ)) *
      w ^ (-((n + 1 : ℕ) : ℤ))
  have hs : Summable term := summable_meijerGKernel_four_one_residue α β hα0 hsum hw
  have hlim_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), term n) atTop
      (𝓝 (∑' n : ℕ, term n)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hs.hasSum.tendsto_sum_nat
  have hlim_contour : Tendsto
      (fun N : ℕ ↦
        MeasureTheory.holomorphicMellinInv ((N : ℝ) + 3 / 2)
          (meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))) w -
        MeasureTheory.holomorphicMellinInv c
          (meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))) w)
      atTop
      (𝓝 (- MeasureTheory.holomorphicMellinInv c
        (meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))) w)) := by
    have htail := tendsto_holomorphicMellinInv_meijerGKernel_four_one_right α β hα0 hsum hw
    simpa using htail.sub_const _
  have hlim_eq : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), term n) atTop
      (𝓝 (- MeasureTheory.holomorphicMellinInv c
        (meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))) w)) :=
    hlim_contour.congr fun N ↦
      meijerGKernel_four_one_partial_sum α β hα0 hsum hc_lo hc_hi hw_ne N
  have heq := tendsto_nhds_unique hlim_sum hlim_eq
  exact neg_eq_iff_eq_neg.mp (by rw [← heq])

/-- Non-vacuity witness on the negative real branch cut ray $w = -2$: there exist valid parameter
vectors $\alpha, \beta \in \mathbb{R}^4$ and a contour abscissa $c$ satisfying all hypotheses of
`Complex.holomorphicMellinInv_meijerGKernel_four_one_eq_tsum` with $w = -2$ ($1 < \|w\|$). -/
theorem exists_holomorphicMellinInv_meijerGKernel_four_one_witness :
    ∃ (α β : Fin 4 → ℝ) (c : ℝ) (w : ℂ),
      w = -2 ∧ α 0 = 0 ∧
      (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i) < -1 ∧
      (∀ j : Fin 4, -β j < c) ∧ c < 1 ∧ 1 < ‖w‖ ∧
      MeasureTheory.holomorphicMellinInv c
          (meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))) w =
        - ∑' n : ℕ, (((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) : ℝ) : ℂ) *
          ((((∏ j : Fin 4, Real.Gamma (β j + ((n + 1 : ℕ) : ℝ))) /
            (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)),
              Real.Gamma (α i + ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ)) *
          w ^ (-((n + 1 : ℕ) : ℤ)) := by
  let α : Fin 4 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let β : Fin 4 → ℝ := fun _ ↦ 0
  have hα0 : α 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hsum : (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i) < -1 := by
    have hβ0 : ∑ j : Fin 4, β j = 0 := Finset.sum_const_zero
    have hα_on : ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i =
        ∑ _ ∈ ({1, 2, 3} : Finset (Fin 4)), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> decide
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hi0
    have hcard3 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
    rw [hβ0, hα_on, Finset.sum_const, nsmul_eq_mul, hcard3]
    norm_num
  have hc_lo : ∀ j : Fin 4, -β j < (1 / 2 : ℝ) := fun _ ↦ by
    dsimp only [β]; norm_num
  have hc_hi : (1 / 2 : ℝ) < 1 := by norm_num
  have hw : 1 < ‖(-2 : ℂ)‖ := by norm_num
  exact ⟨α, β, 1 / 2, -2, rfl, hα0, hsum, hc_lo, hc_hi, hw,
    holomorphicMellinInv_meijerGKernel_four_one_eq_tsum α β hα0 hsum hc_lo hc_hi hw⟩

/-- Boundary-exponent sharpness witness on $w = -2$ and $c = 1 / 2$: when
$\sum_{j=0}^3 \beta_j - \sum_{i \in \{1,2,3\}} \alpha_i = -1$ and $\alpha_0 = 0$, the Mellin
inversion integrand along $\mathrm{Re}(u) = 1 / 2$ fails to be integrable on $\mathbb{R}$. -/
theorem not_integrable_meijerGKernel_four_one_of_sum_eq_neg_one
    (α β : Fin 4 → ℝ) (hα0 : α 0 = 0)
    (hsum : (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i) = -1) :
    ¬ MeasureTheory.Integrable (fun t : ℝ ↦
      Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) * Complex.log (-2)) *
        meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) volume := by
  intro hint
  obtain ⟨l₀, _, hl₀_pos, _, hl₀⟩ := exists_vertical_Gamma_bounds (1 - 1 / 2)
  choose l u hl_pos hu_pos hβ_bd using fun j : Fin 4 ↦ exists_vertical_Gamma_bounds (β j + 1 / 2)
  choose l' u' hl'_pos hu'_pos hα_bd using fun i : Fin 4 ↦ exists_vertical_Gamma_bounds (α i +
    1 / 2)
  let C₀ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) * l₀ * (∏ j : Fin 4, l j) *
    (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), (u' i)⁻¹)
  have hC₀_pos : 0 < C₀ :=
    mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hl₀_pos)
      (Finset.prod_pos fun j _ ↦ hl_pos j))
      (Finset.prod_pos fun i _ ↦ inv_pos.mpr (hu'_pos i))
  have hw_ne : (-2 : ℂ) ≠ 0 := by norm_num
  have harg_neg2 : (-2 : ℂ).arg = Real.pi := by
    rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num]
    exact Complex.arg_ofReal_of_neg (by norm_num)
  have hnorm_neg2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
  have hlow_Ioi : ∀ t ∈ Ioi (1 : ℝ),
      C₀ * t ^ (-1 : ℝ) ≤
        ‖Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) * Complex.log (-2)) *
          meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
    intro t (ht : 1 < t)
    have ht1 : 1 ≤ |t| := by rw [abs_of_pos (by linarith)]; exact ht.le
    have ht_pos : 0 < t := by linarith
    let u₀ : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
    change C₀ * t ^ (-1 : ℝ) ≤
      ‖Complex.exp (-u₀ * Complex.log (-2)) *
        meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) u₀‖
    have hu₀_re : u₀.re = 1 / 2 := by simp [u₀]
    have hu₀_im : u₀.im = t := by simp [u₀]
    have h1u₀ : 1 - u₀ = (((1 - 1 / 2 : ℝ) : ℂ) - (t : ℂ) * I) := by
      dsimp only [u₀]; push_cast; ring
    have hΓ₀ : l₀ * t ^ ((1 - 1 / 2 : ℝ) - 1 / 2) * Real.exp (-Real.pi * t / 2) ≤
        ‖Complex.Gamma (1 - u₀)‖ := by
      rw [h1u₀, Complex.norm_Gamma_sub_mul_I]
      simpa [abs_of_pos ht_pos] using (hl₀ t ht1).1
    have hΓβ : (∏ j : Fin 4, l j) * t ^ (∑ j : Fin 4, (β j + 1 / 2 - 1 / 2)) *
        Real.exp (4 * (-Real.pi * t / 2)) ≤
        ∏ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + u₀)‖ := by
      have hfac : ∀ j : Fin 4,
          l j * t ^ (β j + 1 / 2 - 1 / 2) * Real.exp (-Real.pi * t / 2) ≤
            ‖Complex.Gamma ((β j : ℂ) + u₀)‖ := fun j ↦ by
        rw [show (β j : ℂ) + u₀ = ((β j + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I by
          dsimp only [u₀]; push_cast; ring]
        simpa [abs_of_pos ht_pos] using (hβ_bd j t ht1).1
      calc (∏ j : Fin 4, l j) * t ^ (∑ j : Fin 4, (β j + 1 / 2 - 1 / 2)) *
            Real.exp (4 * (-Real.pi * t / 2))
          = ∏ j : Fin 4, (l j * t ^ (β j + 1 / 2 - 1 / 2) * Real.exp (-Real.pi * t / 2)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
              ← Real.rpow_sum_of_pos ht_pos, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.exp_natCast_mul]
            push_cast; ring
        _ ≤ ∏ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + u₀)‖ :=
            Finset.prod_le_prod₀ (fun j _ ↦
              mul_nonneg (mul_nonneg (hl_pos j).le (Real.rpow_nonneg ht_pos.le _))
                (Real.exp_pos _).le) fun j _ ↦ hfac j
    have hΓα : (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), (u' i)⁻¹) *
        t ^ (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), -(α i + 1 / 2 - 1 / 2)) *
        Real.exp (3 * (Real.pi * t / 2)) ≤
        (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), ‖Complex.Gamma ((α i : ℂ) + u₀)‖)⁻¹ := by
      have hfac : ∀ i : Fin 4,
          (u' i)⁻¹ * t ^ (-(α i + 1 / 2 - 1 / 2)) * Real.exp (Real.pi * t / 2) ≤
            (‖Complex.Gamma ((α i : ℂ) + u₀)‖)⁻¹ := fun i ↦ by
        rw [show (α i : ℂ) + u₀ = ((α i + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I by
          dsimp only [u₀]; push_cast; ring]
        have hup := (hα_bd i t ht1).2
        have hg_pos : 0 < ‖Complex.Gamma (((α i + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ :=
          norm_pos_iff.mpr (Complex.Gamma_add_mul_I_ne_zero ht_pos.ne')
        rw [abs_of_pos ht_pos] at hup
        calc (u' i)⁻¹ * t ^ (-(α i + 1 / 2 - 1 / 2)) * Real.exp (Real.pi * t / 2)
            = (u' i * t ^ (α i + 1 / 2 - 1 / 2) * Real.exp (-Real.pi * t / 2))⁻¹ := by
              rw [mul_inv, mul_inv, Real.rpow_neg ht_pos.le, ← Real.exp_neg,
                show -(-Real.pi * t / 2) = Real.pi * t / 2 by ring]
          _ ≤ (‖Complex.Gamma (((α i + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖)⁻¹ :=
              inv_anti₀ hg_pos hup
      rw [← Finset.prod_inv_distrib]
      calc (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), (u' i)⁻¹) *
            t ^ (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), -(α i + 1 / 2 - 1 / 2)) *
            Real.exp (3 * (Real.pi * t / 2))
          = ∏ i ∈ ({1, 2, 3} : Finset (Fin 4)),
              ((u' i)⁻¹ * t ^ (-(α i + 1 / 2 - 1 / 2)) * Real.exp (Real.pi * t / 2)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
              ← Real.rpow_sum_of_pos ht_pos, Finset.prod_const,
              show ({1, 2, 3} : Finset (Fin 4)).card = 3 by decide, ← Real.exp_natCast_mul]
            push_cast; ring
        _ ≤ ∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), (‖Complex.Gamma ((α i : ℂ) + u₀)‖)⁻¹ :=
            Finset.prod_le_prod₀ (fun i _ ↦
              mul_nonneg (mul_nonneg (inv_nonneg.mpr (hu'_pos i).le)
                (Real.rpow_nonneg ht_pos.le _)) (Real.exp_pos _).le) fun i _ ↦ hfac i
    have hexp_all : Real.exp (t * Real.pi) * Real.exp (-Real.pi * t / 2) *
        Real.exp (4 * (-Real.pi * t / 2)) * Real.exp (3 * (Real.pi * t / 2)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      congr 1; ring
    have hpow_all : t ^ ((1 - 1 / 2 : ℝ) - 1 / 2) *
        t ^ (∑ j : Fin 4, (β j + 1 / 2 - 1 / 2)) *
        t ^ (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), -(α i + 1 / 2 - 1 / 2)) = t ^ (-1 : ℝ) := by
      rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
      have hexp_eq : ((1 - 1 / 2 : ℝ) - 1 / 2) + (∑ j : Fin 4, (β j + 1 / 2 - 1 / 2)) +
          (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), -(α i + 1 / 2 - 1 / 2)) =
          (∑ j : Fin 4, β j) - (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), α i) := by
        simp only [add_sub_cancel_right, Finset.sum_neg_distrib]
        ring
      rw [hexp_eq, hsum]
    have hnn_num : 0 ≤ ∏ j : Fin 4, l j := Finset.prod_nonneg fun j _ ↦ (hl_pos j).le
    have hnn_den : 0 ≤ ∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), (u' i)⁻¹ :=
      Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (hu'_pos i).le
    have hnn_Γβ : 0 ≤ ∏ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + u₀)‖ :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    rw [norm_mul, norm_exp_neg_mul_log_eq hw_ne, hu₀_re, hu₀_im, hnorm_neg2, harg_neg2,
      meijerGKernel_four_one_eq α β hα0 u₀, norm_mul, norm_div, norm_prod, norm_prod,
      div_eq_mul_inv]
    calc C₀ * t ^ (-1 : ℝ)
        = ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (t * Real.pi)) *
            (l₀ * t ^ ((1 - 1 / 2 : ℝ) - 1 / 2) * Real.exp (-Real.pi * t / 2)) *
            ((∏ j : Fin 4, l j) * t ^ (∑ j : Fin 4, (β j + 1 / 2 - 1 / 2)) *
              Real.exp (4 * (-Real.pi * t / 2))) *
            ((∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), (u' i)⁻¹) *
              t ^ (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), -(α i + 1 / 2 - 1 / 2)) *
              Real.exp (3 * (Real.pi * t / 2))) := by
          dsimp only [C₀]
          calc _ = ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * l₀ * (∏ j : Fin 4, l j) *
                  (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), (u' i)⁻¹)) *
                (t ^ ((1 - 1 / 2 : ℝ) - 1 / 2) * t ^ (∑ j : Fin 4, (β j + 1 / 2 - 1 / 2)) *
                  t ^ (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), -(α i + 1 / 2 - 1 / 2))) *
                (Real.exp (t * Real.pi) * Real.exp (-Real.pi * t / 2) *
                  Real.exp (4 * (-Real.pi * t / 2)) * Real.exp (3 * (Real.pi * t / 2))) := by
                  rw [hpow_all, hexp_all, mul_one]
            _ = _ := by ring
      _ ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (t * Real.pi)) *
            (‖Complex.Gamma (1 - u₀)‖ *
              ((∏ j : Fin 4, ‖Complex.Gamma ((β j : ℂ) + u₀)‖) *
                (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), ‖Complex.Gamma ((α i : ℂ) + u₀)‖)⁻¹)) := by
          rw [mul_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hΓ₀ (mul_le_mul hΓβ hΓα
              (mul_nonneg (mul_nonneg hnn_den (Real.rpow_nonneg ht_pos.le _))
                (Real.exp_pos _).le) hnn_Γβ)
              (mul_nonneg (mul_nonneg (mul_nonneg hnn_num (Real.rpow_nonneg ht_pos.le _))
                (Real.exp_pos _).le)
                (mul_nonneg (mul_nonneg hnn_den (Real.rpow_nonneg ht_pos.le _))
                  (Real.exp_pos _).le))
              (norm_nonneg _))
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.exp_pos _).le)
      _ = _ := by ring_nf
  have hint_norm : IntegrableOn (fun t : ℝ ↦
      ‖Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) * Complex.log (-2)) *
        meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖) (Ioi 1) volume :=
    hint.norm.integrableOn
  have hmeas_rpow : AEStronglyMeasurable (fun t : ℝ ↦ C₀ * t ^ (-1 : ℝ))
      (volume.restrict (Ioi (1 : ℝ))) :=
    (measurable_const.mul (measurable_id.pow_const (-1 : ℝ))).aestronglyMeasurable
  have hint_C₀ : IntegrableOn (fun t : ℝ ↦ C₀ * t ^ (-1 : ℝ)) (Ioi 1) volume :=
    hint_norm.mono' hmeas_rpow
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
        rw [Real.norm_of_nonneg (mul_nonneg hC₀_pos.le (Real.rpow_nonneg (by linarith) _))]
        exact hlow_Ioi t ht)
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi 1) volume := by
    have h1 := hint_C₀.const_mul C₀⁻¹
    exact Integrable.congr h1 (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ hC₀_pos.ne', one_mul])
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := -1) le_rfl hint_rpow

end Complex
