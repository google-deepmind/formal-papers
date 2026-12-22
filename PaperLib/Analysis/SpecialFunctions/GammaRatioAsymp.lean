module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Log

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Uniform Complex Gamma Ratio Asymptotics and Pochhammer Product Limits

This module establishes uniform $O(1/n)$ asymptotics for complex Gamma ratios
$\Gamma(n + a) / \Gamma(n + b) \sim n^{a - b}$ as $n \to \infty$ over arbitrary bounded regions
of $\mathbb{C}$ (including unweighted $O(1/n)$ difference bounds when $\mathrm{Re}(a - b) \le 0$),
exact Pochhammer-to-Gamma product identities (valid even at the simple zero of $1/\Gamma$ at $0$),
and uniform convergence of additive- and multiplicative-parameter Pochhammer products on compact
subsets of the open right half-plane, all proved under standard Lean axioms.

Building on `TauCeti.norm_stirlingRemainder_lt_of_re_nonneg` and `TauCeti.exp_logGamma`, the proof
evaluates Stirling's formula in the right half-plane (sector angle $\delta = \pi/2$), expands
$\log(n + a) = \log n + \log(1 + a/n)$ via `Complex.norm_log_one_add_sub_self_le` and
`Complex.norm_log_one_add_half_le_self`, cancels the common leading Stirling terms between
$n + a$ and $n + b$, and exponentiates via `Complex.norm_exp_sub_one_le`.

## Main declarations

* `PaperLib.Complex.norm_logGamma_natCast_add_sub_stirling_le`: explicit uniform $O(1/n)$ Stirling
  asymptotic for `TauCeti.logGamma (n + a)` on a closed disk $\|a\| \le R$.
* `PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le`,
  `PaperLib.Complex.norm_gamma_ratio_sub_cpow_le`,
  `PaperLib.Complex.norm_gamma_ratio_sub_cpow_le_of_sub_re_nonpos`: explicit uniform $O(1/n)$
  complex Gamma ratio asymptotics (ratio, product, and unweighted $\mathrm{Re}(a - b) \le 0$ forms)
  for $\|a\|, \|b\| \le R$.
* `PaperLib.Complex.exists_norm_gamma_ratio_div_cpow_sub_one_le`,
  `PaperLib.Complex.exists_norm_gamma_ratio_sub_cpow_le`,
  `PaperLib.Complex.exists_norm_gamma_ratio_sub_cpow_le_of_sub_re_nonpos`: uniform $O(1/n)$ Gamma
  ratio asymptotics on arbitrary bounded rectangles $|\mathrm{Re}(a)|, |\mathrm{Re}(b)| \le \alpha$
  and $|\mathrm{Im}(a)|, |\mathrm{Im}(b)| \le \beta$.
* `PaperLib.Complex.prod_one_sub_div_eq_gamma_ratio_of_ne_neg_nat`,
  `PaperLib.Complex.prod_one_sub_div_eq_gamma_ratio`,
  `PaperLib.Complex.prod_one_sub_mul_div_eq_gamma_ratio`: exact Pochhammer product bridges to Gamma
  ratios, using the entire reciprocal Gamma factor $(\Gamma(z - w))^{-1}$ to accommodate $z = w$
  when $n \ge 1$.
* `PaperLib.Complex.exists_norm_cpow_mul_prod_one_sub_div_sub_le`,
  `PaperLib.Complex.tendstoUniformlyOn_cpow_mul_prod_one_sub_div`,
  `PaperLib.Complex.exists_norm_cpow_mul_prod_one_sub_mul_div_sub_le`,
  `PaperLib.Complex.tendstoUniformlyOn_cpow_mul_prod_one_sub_mul_div`: quantitative $O(1/n)$
  uniform convergence of additive- and multiplicative-parameter rescaled Pochhammer products on
  compact subsets of the right half-plane.
* `PaperLib.Complex.gamma_natCast_div_gamma_natCast_add_one`,
  `PaperLib.Complex.gamma_natCast_add_one_div_gamma_natCast`,
  `PaperLib.Complex.gamma_natCast_add_two_div_gamma_natCast_div_sq_sub_one`,
  `PaperLib.Complex.prod_one_sub_div_zero_ne_gamma_ratio_at_pole`: concrete nontrivial evaluations
  and hypothesis-sharpness witnesses.

## References

* F. Tricomi and A. Erdélyi, *The asymptotic expansion of a ratio of gamma functions*,
  Pacific J. Math. (1951), `doi:10.2140/pjm.1951.1.133`.
* N. M. Temme, *Special Functions*, Wiley, 1996, `doi:10.1002/9781118032572`.
* R. Wong, *Asymptotic Approximations of Integrals*, SIAM, Philadelphia, PA, 2001,
  `doi:10.1137/1.9780898719260`.
* G. Nemes, *New asymptotic expansion for the Gamma function*, Arch. Math. (2010),
  `doi:10.1007/s00013-010-0146-9`.
-/

public section

open Real Filter Set Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### Uniform logarithmic Stirling expansion and complex Gamma ratio asymptotics -/

private theorem natCast_add_re_ge_half {R : ℝ} {n : ℕ}
    (hn : 2 * R + 1 ≤ (n : ℝ)) {a : ℂ} (ha : ‖a‖ ≤ R) :
    (n : ℝ) / 2 ≤ ((n : ℂ) + a).re := by
  have hre : -R ≤ a.re := by
    have h1 := (abs_re_le_norm a).trans ha
    linarith [(abs_le.mp h1).1]
  simp only [add_re, natCast_re]
  linarith

private theorem natCast_add_re_pos {R : ℝ} (hR : 0 ≤ R) {n : ℕ}
    (hn : 2 * R + 1 ≤ (n : ℝ)) {a : ℂ} (ha : ‖a‖ ≤ R) :
    0 < ((n : ℂ) + a).re := by
  have h1 := natCast_add_re_ge_half hn ha
  linarith

private theorem natCast_add_mem_slitPlane {R : ℝ} (hR : 0 ≤ R) {n : ℕ}
    (hn : 2 * R + 1 ≤ (n : ℝ)) {a : ℂ} (ha : ‖a‖ ≤ R) :
    (n : ℂ) + a ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (natCast_add_re_pos hR hn ha))

/-- Explicit uniform $O(1/n)$ logarithmic Stirling expansion for `TauCeti.logGamma (n + a)` on
the closed disk `‖a‖ ≤ R`: for `R ≥ 0` and `2 * R + 1 ≤ n`,
`‖logGamma (n + a) - ((n + a - 1/2) * log n - n + log (2π) / 2)‖ ≤ (4 + 3R² + R) / n`. -/
theorem norm_logGamma_natCast_add_sub_stirling_le {R : ℝ} (hR : 0 ≤ R) {n : ℕ}
    (hn : 2 * R + 1 ≤ (n : ℝ)) {a : ℂ} (ha : ‖a‖ ≤ R) :
    ‖TauCeti.logGamma ((n : ℂ) + a) -
        (((n : ℂ) + a - 1 / 2) * _root_.Complex.log (n : ℂ) - (n : ℂ) +
          (Real.log (2 * Real.pi) / 2 : ℝ))‖ ≤
      (4 + 3 * R ^ 2 + R) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    intro h0
    rw [h0, Nat.cast_zero] at hn_pos
    exact lt_irrefl 0 hn_pos)
  set s : ℂ := (n : ℂ) + a
  have hs_re_half : (n : ℝ) / 2 ≤ s.re := natCast_add_re_ge_half hn ha
  have hs_re_pos : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, zero_re] at hs_re_pos
    exact lt_irrefl 0 hs_re_pos
  have hs_norm : (n : ℝ) / 2 ≤ ‖s‖ := hs_re_half.trans (re_le_norm s)
  -- Step 1: Stirling remainder on the right half-plane (`δ = π / 2`).
  have hstirling :
      ‖TauCeti.logGamma s -
          ((s - 1 / 2) * _root_.Complex.log s - s + (Real.log (2 * π) / 2 : ℝ))‖ ≤
        4 / (n : ℝ) := by
    have h1 := (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hs_re_pos.le hs_ne).le
    rw [TauCeti.stirlingRemainder_def] at h1
    refine h1.trans ?_
    calc
      1 / (6 * ‖s‖) ≤ 1 / (6 * ((n : ℝ) / 2)) := by
        gcongr
      _ ≤ 4 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        nlinarith
  -- Step 2: Expand `log (n + a) = log n + log (1 + a / n)`.
  set w : ℂ := a / (n : ℂ)
  have hw_norm_le_Rn : ‖w‖ ≤ R / (n : ℝ) := by
    rw [norm_div, _root_.Complex.norm_natCast]
    exact div_le_div_of_nonneg_right ha hn_pos.le
  have hw_norm_half : ‖w‖ ≤ 1 / 2 := by
    refine hw_norm_le_Rn.trans ?_
    rw [div_le_div_iff₀ hn_pos two_pos]
    linarith
  have hw_norm_lt_one : ‖w‖ < 1 := lt_of_le_of_lt hw_norm_half (by norm_num)
  have h1w_ne : (1 : ℂ) + w ≠ 0 := by
    intro h0
    have hw1 : w = -1 := eq_neg_of_add_eq_zero_right h0
    rw [hw1, norm_neg, norm_one] at hw_norm_lt_one
    exact lt_irrefl 1 hw_norm_lt_one
  have hlog_split :
      _root_.Complex.log s = _root_.Complex.log (n : ℂ) + _root_.Complex.log (1 + w) := by
    have hs_eq : s = ((n : ℝ) : ℂ) * (1 + w) := by
      simp only [s, w, ofReal_natCast]
      field_simp [hn_ne]
    rw [hs_eq, _root_.Complex.log_ofReal_mul hn_pos h1w_ne,
      _root_.Complex.ofReal_log hn_pos.le, ofReal_natCast]
  -- Step 3: Bound `log (1 + w) - w` and `log (1 + w)`.
  have hlog_sub : ‖_root_.Complex.log (1 + w) - w‖ ≤ R ^ 2 / (n : ℝ) ^ 2 := by
    have h1 := _root_.Complex.norm_log_one_add_sub_self_le hw_norm_lt_one
    have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    have hsq : ‖w‖ ^ 2 ≤ (R / (n : ℝ)) ^ 2 := by
      gcongr
    calc
      ‖_root_.Complex.log (1 + w) - w‖ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 := h1
      _ ≤ ‖w‖ ^ 2 * 2 / 2 := by gcongr
      _ = ‖w‖ ^ 2 := by ring
      _ ≤ (R / (n : ℝ)) ^ 2 := hsq
      _ = R ^ 2 / (n : ℝ) ^ 2 := by rw [div_pow]
  have hlog_bound : ‖_root_.Complex.log (1 + w)‖ ≤ (3 / 2) * (R / (n : ℝ)) := by
    exact (_root_.Complex.norm_log_one_add_half_le_self hw_norm_half).trans
      (mul_le_mul_of_nonneg_left hw_norm_le_Rn (by norm_num))
  -- Step 4: Algebraic splitting of the main-term shift.
  have hdecomp :
      TauCeti.logGamma s -
          ((s - 1 / 2) * _root_.Complex.log (n : ℂ) - (n : ℂ) +
            (Real.log (2 * π) / 2 : ℝ)) =
        (TauCeti.logGamma s -
          ((s - 1 / 2) * _root_.Complex.log s - s + (Real.log (2 * π) / 2 : ℝ))) +
        ((n : ℂ) * (_root_.Complex.log (1 + w) - w) +
          (a - 1 / 2) * _root_.Complex.log (1 + w)) := by
    rw [hlog_split]
    have hnw : (n : ℂ) * w = a := mul_div_cancel₀ a hn_ne
    simp only [s]
    linear_combination hnw
  rw [hdecomp]
  have hterm1 : ‖(n : ℂ) * (_root_.Complex.log (1 + w) - w)‖ ≤ R ^ 2 / (n : ℝ) := by
    rw [norm_mul, _root_.Complex.norm_natCast]
    calc
      (n : ℝ) * ‖_root_.Complex.log (1 + w) - w‖ ≤
          (n : ℝ) * (R ^ 2 / (n : ℝ) ^ 2) := by gcongr
      _ = R ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hterm2 :
      ‖(a - 1 / 2) * _root_.Complex.log (1 + w)‖ ≤
        (R + 1 / 2) * ((3 / 2) * (R / (n : ℝ))) := by
    rw [norm_mul]
    have ha_half : ‖a - 1 / 2‖ ≤ R + 1 / 2 := by
      calc
        ‖a - 1 / 2‖ ≤ ‖a‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le a (1 / 2)
        _ = ‖a‖ + 1 / 2 := by norm_num
        _ ≤ R + 1 / 2 := by linarith
    exact mul_le_mul ha_half hlog_bound (norm_nonneg _) (by linarith)
  have htri :
      ‖(TauCeti.logGamma s -
            ((s - 1 / 2) * _root_.Complex.log s - s + (Real.log (2 * π) / 2 : ℝ))) +
          ((n : ℂ) * (_root_.Complex.log (1 + w) - w) +
            (a - 1 / 2) * _root_.Complex.log (1 + w))‖ ≤
        4 / (n : ℝ) + (R ^ 2 / (n : ℝ) + (R + 1 / 2) * ((3 / 2) * (R / (n : ℝ)))) :=
    (norm_add_le _ _).trans (add_le_add hstirling ((norm_add_le _ _).trans
      (add_le_add hterm1 hterm2)))
  refine htri.trans ?_
  have hnum : 4 + R ^ 2 + (R + 1 / 2) * ((3 / 2) * R) ≤ 4 + 3 * R ^ 2 + R := by
    nlinarith
  calc
    4 / (n : ℝ) + (R ^ 2 / (n : ℝ) + (R + 1 / 2) * ((3 / 2) * (R / (n : ℝ)))) =
        (4 + R ^ 2 + (R + 1 / 2) * ((3 / 2) * R)) / (n : ℝ) := by ring
    _ ≤ (4 + 3 * R ^ 2 + R) / (n : ℝ) := by gcongr

/-- Explicit uniform $O(1/n)$ complex Gamma ratio asymptotic (ratio form) on a closed disk:
for `R ≥ 0`, `8 + 6 * R ^ 2 + 2 * R ≤ n`, and `‖a‖ ≤ R`, `‖b‖ ≤ R`,
`‖Γ(n + a) / Γ(n + b) / n ^ (a - b) - 1‖ ≤ (16 + 12 * R ^ 2 + 4 * R) / n`. -/
theorem norm_gamma_ratio_div_cpow_sub_one_le {R : ℝ} (hR : 0 ≤ R) {n : ℕ}
    (hn : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ)) {a b : ℂ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + b) / ((n : ℂ) ^ (a - b)) - 1‖ ≤
      (16 + 12 * R ^ 2 + 4 * R) / (n : ℝ) := by
  have hn_base : 2 * R + 1 ≤ (n : ℝ) := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    intro h0
    rw [h0, Nat.cast_zero] at hn_pos
    exact lt_irrefl 0 hn_pos)
  set Δ : ℂ := TauCeti.logGamma ((n : ℂ) + a) - TauCeti.logGamma ((n : ℂ) + b) -
    (a - b) * _root_.Complex.log (n : ℂ)
  have hΔ_eq :
      Δ = (TauCeti.logGamma ((n : ℂ) + a) -
            (((n : ℂ) + a - 1 / 2) * _root_.Complex.log (n : ℂ) - (n : ℂ) +
              (Real.log (2 * π) / 2 : ℝ))) -
          (TauCeti.logGamma ((n : ℂ) + b) -
            (((n : ℂ) + b - 1 / 2) * _root_.Complex.log (n : ℂ) - (n : ℂ) +
              (Real.log (2 * π) / 2 : ℝ))) := by
    simp only [Δ]
    ring
  have hΔ_norm : ‖Δ‖ ≤ (8 + 6 * R ^ 2 + 2 * R) / (n : ℝ) := by
    rw [hΔ_eq]
    have ha_est := norm_logGamma_natCast_add_sub_stirling_le hR hn_base ha
    have hb_est := norm_logGamma_natCast_add_sub_stirling_le hR hn_base hb
    calc
      ‖_‖ ≤ (4 + 3 * R ^ 2 + R) / (n : ℝ) + (4 + 3 * R ^ 2 + R) / (n : ℝ) :=
        (norm_sub_le _ _).trans (add_le_add ha_est hb_est)
      _ = (8 + 6 * R ^ 2 + 2 * R) / (n : ℝ) := by ring
  have hΔ_le_one : ‖Δ‖ ≤ 1 := by
    refine hΔ_norm.trans ?_
    exact (div_le_one hn_pos).mpr hn
  have hexp :
      _root_.Complex.exp Δ =
        Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + b) / ((n : ℂ) ^ (a - b)) := by
    have hsa := natCast_add_mem_slitPlane hR hn_base ha
    have hsb := natCast_add_mem_slitPlane hR hn_base hb
    rw [show Δ = (TauCeti.logGamma ((n : ℂ) + a) - TauCeti.logGamma ((n : ℂ) + b)) -
        (a - b) * _root_.Complex.log (n : ℂ) from rfl,
      _root_.Complex.exp_sub, _root_.Complex.exp_sub,
      TauCeti.exp_logGamma hsa, TauCeti.exp_logGamma hsb,
      _root_.Complex.cpow_def_of_ne_zero hn_ne, mul_comm (_root_.Complex.log (n : ℂ)) (a - b)]
  rw [← hexp]
  calc
    ‖_root_.Complex.exp Δ - 1‖ ≤ 2 * ‖Δ‖ := _root_.Complex.norm_exp_sub_one_le hΔ_le_one
    _ ≤ 2 * ((8 + 6 * R ^ 2 + 2 * R) / (n : ℝ)) := by gcongr
    _ = (16 + 12 * R ^ 2 + 4 * R) / (n : ℝ) := by ring

/-- Explicit uniform $O(1/n)$ complex Gamma ratio asymptotic (product form) on a closed disk:
for `R ≥ 0`, `8 + 6 * R ^ 2 + 2 * R ≤ n`, and `‖a‖ ≤ R`, `‖b‖ ≤ R`,
`‖Γ(n + a) / Γ(n + b) - n ^ (a - b)‖ ≤ (16 + 12R² + 4R) * ‖n ^ (a - b)‖ / n`. -/
theorem norm_gamma_ratio_sub_cpow_le {R : ℝ} (hR : 0 ≤ R) {n : ℕ}
    (hn : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ)) {a b : ℂ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + b) - (n : ℂ) ^ (a - b)‖ ≤
      (16 + 12 * R ^ 2 + 4 * R) * ‖(n : ℂ) ^ (a - b)‖ / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    intro h0
    rw [h0, Nat.cast_zero] at hn_pos
    exact lt_irrefl 0 hn_pos)
  have hcpow_ne : (n : ℂ) ^ (a - b) ≠ 0 := by
    rw [_root_.Complex.cpow_def_of_ne_zero hn_ne]
    exact _root_.Complex.exp_ne_zero _
  have hfac :
      Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + b) - (n : ℂ) ^ (a - b) =
        (Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + b) / ((n : ℂ) ^ (a - b)) - 1) *
          (n : ℂ) ^ (a - b) := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hcpow_ne]
  rw [hfac, norm_mul]
  calc
    ‖Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + b) / ((n : ℂ) ^ (a - b)) - 1‖ *
        ‖(n : ℂ) ^ (a - b)‖ ≤
        (16 + 12 * R ^ 2 + 4 * R) / (n : ℝ) * ‖(n : ℂ) ^ (a - b)‖ := by
      gcongr
      exact norm_gamma_ratio_div_cpow_sub_one_le hR hn ha hb
    _ = (16 + 12 * R ^ 2 + 4 * R) * ‖(n : ℂ) ^ (a - b)‖ / (n : ℝ) := by ring

/-- Explicit unweighted uniform $O(1/n)$ Gamma ratio difference bound on a closed disk when
`(a - b).re ≤ 0`: since `‖n ^ (a - b)‖ ≤ 1` for `n ≥ 1`,
`‖Γ(n + a) / Γ(n + b) - n ^ (a - b)‖ ≤ (16 + 12 * R ^ 2 + 4 * R) / n`. -/
theorem norm_gamma_ratio_sub_cpow_le_of_sub_re_nonpos {R : ℝ} (hR : 0 ≤ R) {n : ℕ}
    (hn : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ)) {a b : ℂ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hre : (a - b).re ≤ 0) :
    ‖Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + b) - (n : ℂ) ^ (a - b)‖ ≤
      (16 + 12 * R ^ 2 + 4 * R) / (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hcpow_le : ‖(n : ℂ) ^ (a - b)‖ ≤ 1 := by
    rw [← _root_.Complex.ofReal_natCast, _root_.Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 hre
  calc
    ‖Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + b) - (n : ℂ) ^ (a - b)‖ ≤
        (16 + 12 * R ^ 2 + 4 * R) * ‖(n : ℂ) ^ (a - b)‖ / (n : ℝ) :=
      norm_gamma_ratio_sub_cpow_le hR hn ha hb
    _ ≤ (16 + 12 * R ^ 2 + 4 * R) * 1 / (n : ℝ) := by gcongr
    _ = (16 + 12 * R ^ 2 + 4 * R) / (n : ℝ) := by rw [mul_one]

/-- Uniform $O(1/n)$ complex Gamma ratio asymptotic (ratio form) on arbitrary bounded rectangles
`|a.re|, |b.re| ≤ α`, `|a.im|, |b.im| ≤ β`. -/
theorem exists_norm_gamma_ratio_div_cpow_sub_one_le
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ a b : ℂ, |a.re| ≤ α → |b.re| ≤ α → |a.im| ≤ β → |b.im| ≤ β →
        ‖Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + b) /
          ((n : ℂ) ^ (a - b)) - 1‖ ≤ C / (n : ℝ) := by
  set R : ℝ := α + β
  have hR : 0 ≤ R := add_nonneg hα hβ
  refine ⟨⌈8 + 6 * R ^ 2 + 2 * R⌉₊, 16 + 12 * R ^ 2 + 4 * R, by positivity, ?_⟩
  intro n hn a b har hbr hai hbi
  have hn' : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have ha : ‖a‖ ≤ R := (_root_.Complex.norm_le_abs_re_add_abs_im a).trans (add_le_add har hai)
  have hb : ‖b‖ ≤ R := (_root_.Complex.norm_le_abs_re_add_abs_im b).trans (add_le_add hbr hbi)
  exact norm_gamma_ratio_div_cpow_sub_one_le hR hn' ha hb

/-- Uniform $O(1/n)$ complex Gamma ratio asymptotic (product form) on arbitrary bounded rectangles
`|a.re|, |b.re| ≤ α`, `|a.im|, |b.im| ≤ β`. -/
theorem exists_norm_gamma_ratio_sub_cpow_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ a b : ℂ, |a.re| ≤ α → |b.re| ≤ α → |a.im| ≤ β → |b.im| ≤ β →
        ‖Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + b) -
          (n : ℂ) ^ (a - b)‖ ≤ C * ‖(n : ℂ) ^ (a - b)‖ / (n : ℝ) := by
  set R : ℝ := α + β
  have hR : 0 ≤ R := add_nonneg hα hβ
  refine ⟨⌈8 + 6 * R ^ 2 + 2 * R⌉₊, 16 + 12 * R ^ 2 + 4 * R, by positivity, ?_⟩
  intro n hn a b har hbr hai hbi
  have hn' : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have ha : ‖a‖ ≤ R := (_root_.Complex.norm_le_abs_re_add_abs_im a).trans (add_le_add har hai)
  have hb : ‖b‖ ≤ R := (_root_.Complex.norm_le_abs_re_add_abs_im b).trans (add_le_add hbr hbi)
  exact norm_gamma_ratio_sub_cpow_le hR hn' ha hb

/-- Unweighted uniform $O(1/n)$ Gamma ratio difference bound on arbitrary bounded rectangles
`|a.re|, |b.re| ≤ α`, `|a.im|, |b.im| ≤ β` when `(a - b).re ≤ 0`: since `‖n ^ (a - b)‖ ≤ 1` for
`n ≥ 1`, the difference `Γ(n + a) / Γ(n + b) - n ^ (a - b)` is uniformly `O(1/n)`. -/
theorem exists_norm_gamma_ratio_sub_cpow_le_of_sub_re_nonpos
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ a b : ℂ, |a.re| ≤ α → |b.re| ≤ α → |a.im| ≤ β → |b.im| ≤ β →
        (a - b).re ≤ 0 →
        ‖Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + b) -
          (n : ℂ) ^ (a - b)‖ ≤ C / (n : ℝ) := by
  set R : ℝ := α + β
  have hR : 0 ≤ R := add_nonneg hα hβ
  refine ⟨⌈8 + 6 * R ^ 2 + 2 * R⌉₊, 16 + 12 * R ^ 2 + 4 * R, by positivity, ?_⟩
  intro n hn a b har hbr hai hbi hre
  have hn' : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have ha : ‖a‖ ≤ R := (_root_.Complex.norm_le_abs_re_add_abs_im a).trans (add_le_add har hai)
  have hb : ‖b‖ ≤ R := (_root_.Complex.norm_le_abs_re_add_abs_im b).trans (add_le_add hbr hbi)
  exact norm_gamma_ratio_sub_cpow_le_of_sub_re_nonpos hR hn' ha hb hre

/-! ### Pochhammer product bridges to Gamma ratios -/

/-- Exact Pochhammer-to-Gamma product bridge away from nonpositive integer poles: for all `n : ℕ`
and `z, w : ℂ` with `z ∉ -ℕ` and `z - w ∉ -ℕ`,
`∏ i ∈ range n, (1 - w / (i + z)) = (Γ(n + z - w) / Γ(n + z)) * (Γ(z) * Γ(z - w)⁻¹)`. -/
theorem prod_one_sub_div_eq_gamma_ratio_of_ne_neg_nat (n : ℕ) {z w : ℂ}
    (hz : ∀ k : ℕ, z ≠ -(k : ℂ)) (hzw : ∀ k : ℕ, z - w ≠ -(k : ℂ)) :
    ∏ i ∈ Finset.range n, (1 - w / ((i : ℂ) + z)) =
      (Gamma ((n : ℂ) + z - w) / Gamma ((n : ℂ) + z)) *
        (Gamma z * (Gamma (z - w))⁻¹) := by
  induction n with
  | zero =>
    have hGz : Gamma z ≠ 0 := _root_.Complex.Gamma_ne_zero hz
    have hGzw : Gamma (z - w) ≠ 0 := _root_.Complex.Gamma_ne_zero hzw
    simp only [Finset.prod_range_zero, Nat.cast_zero, zero_add]
    field_simp [hGz, hGzw]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hnz : (n : ℂ) + z ≠ 0 := by
      intro h0
      exact hz n (eq_neg_of_add_eq_zero_right h0)
    have hnzw : (n : ℂ) + z - w ≠ 0 := by
      intro h0
      apply hzw n
      linear_combination h0
    have hGnz : Gamma ((n : ℂ) + z) ≠ 0 := by
      apply _root_.Complex.Gamma_ne_zero
      intro k hk
      apply hz (n + k)
      push_cast
      linear_combination hk
    have hfac : 1 - w / ((n : ℂ) + z) = ((n : ℂ) + z - w) / ((n : ℂ) + z) := by
      field_simp [hnz]
    have hG1 : Gamma (((n + 1 : ℕ) : ℂ) + z - w) =
        ((n : ℂ) + z - w) * Gamma ((n : ℂ) + z - w) := by
      rw [Nat.cast_add, Nat.cast_one,
        show (n : ℂ) + 1 + z - w = ((n : ℂ) + z - w) + 1 by ring,
        Gamma_add_one _ hnzw]
    have hG2 : Gamma (((n + 1 : ℕ) : ℂ) + z) =
        ((n : ℂ) + z) * Gamma ((n : ℂ) + z) := by
      rw [Nat.cast_add, Nat.cast_one,
        show (n : ℂ) + 1 + z = ((n : ℂ) + z) + 1 by ring,
        Gamma_add_one _ hnz]
    rw [hfac, hG1, hG2]
    field_simp [hnz, hGnz]

/-- Pochhammer-to-Gamma product bridge for `n ≥ 1`, `0 < z.re`, and `-1 < (z - w).re` (in
particular for `w = (β : ℂ)` with `β < 1`). Writing the limiting prefactor with the entire
reciprocal Gamma function `(Complex.Gamma (z - w))⁻¹` makes the identity hold seamlessly even
when `z = w`, where both sides vanish because `Complex.Gamma 0 = 0`. -/
theorem prod_one_sub_div_eq_gamma_ratio {n : ℕ} (hn : 1 ≤ n) {z w : ℂ}
    (hz : 0 < z.re) (hzw : -1 < (z - w).re) :
    ∏ i ∈ Finset.range n, (1 - w / ((i : ℂ) + z)) =
      (Gamma ((n : ℂ) + z - w) / Gamma ((n : ℂ) + z)) *
        (Gamma z * (Gamma (z - w))⁻¹) := by
  by_cases h0 : z - w = 0
  · have hzw_eq : w = z := (sub_eq_zero.mp h0).symm
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, zero_re] at hz
      exact lt_irrefl 0 hz
    have hmem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hprod_zero : ∏ i ∈ Finset.range n, (1 - w / ((i : ℂ) + z)) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      simp [hzw_eq, div_self hz_ne]
    rw [hprod_zero, h0, _root_.Complex.Gamma_zero, inv_zero, mul_zero, mul_zero]
  · refine prod_one_sub_div_eq_gamma_ratio_of_ne_neg_nat n ?_ ?_
    · intro k hk
      have hre := congrArg _root_.Complex.re hk
      simp only [neg_re, natCast_re] at hre
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.cast_zero, neg_zero] at hk
        exact h0 hk
      | succ k =>
        have hre := congrArg _root_.Complex.re hk
        simp only [neg_re, Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re] at hre
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith

/-- Multiplicative-parameter form of the Pochhammer-to-Gamma product bridge: for `n ≥ 1`,
`0 < u.re`, and `-1 < (u⁻¹ - w).re`,
`∏ i ∈ range n, (1 - w * u / (1 + i * u)) =
  (Γ(n + u⁻¹ - w) / Γ(n + u⁻¹)) * (Γ(u⁻¹) * (Γ(u⁻¹ - w))⁻¹)`. -/
theorem prod_one_sub_mul_div_eq_gamma_ratio {n : ℕ} (hn : 1 ≤ n) {u w : ℂ}
    (hu : 0 < u.re) (huw : -1 < (u⁻¹ - w).re) :
    ∏ i ∈ Finset.range n, (1 - w * u / (1 + (i : ℂ) * u)) =
      (Gamma ((n : ℂ) + u⁻¹ - w) / Gamma ((n : ℂ) + u⁻¹)) *
        (Gamma u⁻¹ * (Gamma (u⁻¹ - w))⁻¹) := by
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, zero_re] at hu
    exact lt_irrefl 0 hu
  have hu_inv_re : 0 < (u⁻¹).re := by
    rw [_root_.Complex.inv_re]
    exact div_pos hu (_root_.Complex.normSq_pos.mpr hu_ne)
  have hprod :
      ∏ i ∈ Finset.range n, (1 - w * u / (1 + (i : ℂ) * u)) =
        ∏ i ∈ Finset.range n, (1 - w / ((i : ℂ) + u⁻¹)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hden1 : (i : ℂ) + u⁻¹ ≠ 0 := by
      intro h0
      have hre := congrArg _root_.Complex.re h0
      simp only [add_re, natCast_re, zero_re] at hre
      have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    have hden2 : 1 + (i : ℂ) * u ≠ 0 := by
      intro h0
      apply hden1
      have : ((i : ℂ) + u⁻¹) * u = 1 + (i : ℂ) * u := by
        rw [add_mul, inv_mul_cancel₀ hu_ne, add_comm]
      exact (mul_eq_zero.mp (this.trans h0)).resolve_right hu_ne
    congr 1
    field_simp [hu_ne, hden1, hden2]
    ring
  rw [hprod]
  exact prod_one_sub_div_eq_gamma_ratio hn hu_inv_re huw

/-! ### Uniform convergence of rescaled Pochhammer products -/

private theorem tendstoUniformlyOn_of_exists_norm_sub_le_div_nat
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {S : Set ℂ}
    (h : ∃ N₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n → ∀ z ∈ S,
      ‖F n z - f z‖ ≤ C / (n : ℝ)) :
    TendstoUniformlyOn F f Filter.atTop S := by
  obtain ⟨N₀, C, hC, hbound⟩ := h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine Filter.eventually_atTop.mpr ⟨max N₀ (⌈C / ε⌉₊ + 1), fun n hn z hz ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_gt : C / ε < (n : ℝ) := by
    have h1 : (⌈C / ε⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right N₀ _).trans hn
    linarith [Nat.le_ceil (C / ε)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 ≤ C / ε := div_nonneg hC hε.le
    linarith
  rw [dist_comm, dist_eq_norm]
  refine (hbound n hn0 z hz).trans_lt ?_
  rw [div_lt_iff₀ hn_pos]
  have := (div_lt_iff₀ hε).mp hn_gt
  linarith

/-- Quantitative uniform $O(1/n)$ convergence of the rescaled Pochhammer product
`n ^ w * ∏ i ∈ range n, (1 - w / (i + z))` to `Γ(z) * Γ(z - w)⁻¹` on any compact subset `K`
of `{z : ℂ | 0 < z.re ∧ -1 < (z - w).re}`. -/
theorem exists_norm_cpow_mul_prod_one_sub_div_sub_le {K : Set ℂ} (hK : IsCompact K) {w : ℂ}
    (hK_re : ∀ z ∈ K, 0 < z.re) (hK_sub : ∀ z ∈ K, -1 < (z - w).re) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n → ∀ z ∈ K,
      ‖((n : ℂ) ^ w) * (∏ i ∈ Finset.range n, (1 - w / ((i : ℂ) + z))) -
        Gamma z * (Gamma (z - w))⁻¹‖ ≤ C / (n : ℝ) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 0 + ‖w‖
  have hR : 0 ≤ R := by positivity
  -- Continuity and uniform bound of the limit function `z ↦ Γ(z) * (Γ(z - w))⁻¹` on `K`.
  have hcont : ContinuousOn (fun z : ℂ ↦ Gamma z * (Gamma (z - w))⁻¹) K := by
    refine ContinuousOn.mul ?_ ?_
    · intro z hz
      have hpole : ∀ k : ℕ, z ≠ -(k : ℂ) := by
        intro k hk
        have hre := congrArg _root_.Complex.re hk
        simp only [neg_re, natCast_re] at hre
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith [hK_re z hz]
      exact (differentiableAt_Gamma z hpole).continuousAt.continuousWithinAt
    · exact (differentiable_one_div_Gamma.continuous.comp
        (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcont
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  set N₀ : ℕ := max ⌈8 + 6 * R ^ 2 + 2 * R⌉₊ 1
  set C : ℝ := (16 + 12 * R ^ 2 + 4 * R) * M
  refine ⟨N₀, C, by positivity, ?_⟩
  intro n hn z hz
  have hn_ceil : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ 1).trans hn))
  have hn1 : 1 ≤ n := (le_max_right _ 1).trans hn
  have hz_norm : ‖z‖ ≤ max R₀ 0 := by
    have hmem : z ∈ Metric.closedBall (0 : ℂ) R₀ := hR₀ hz
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R₀ 0)
  have hb : ‖z‖ ≤ R := hz_norm.trans (le_add_of_nonneg_right (norm_nonneg w))
  have ha : ‖z - w‖ ≤ R := (norm_sub_le z w).trans (add_le_add hz_norm le_rfl)
  have hbridge := prod_one_sub_div_eq_gamma_ratio hn1 (hK_re z hz) (hK_sub z hz)
  have hcpow_inv : ((n : ℂ) ^ ((z - w) - z))⁻¹ = (n : ℂ) ^ w := by
    rw [show (z - w) - z = -w by ring, _root_.Complex.cpow_neg, inv_inv]
  have hdiff :
      ((n : ℂ) ^ w) * (∏ i ∈ Finset.range n, (1 - w / ((i : ℂ) + z))) -
          Gamma z * (Gamma (z - w))⁻¹ =
        (Gamma ((n : ℂ) + (z - w)) / Gamma ((n : ℂ) + z) /
            ((n : ℂ) ^ ((z - w) - z)) - 1) *
          (Gamma z * (Gamma (z - w))⁻¹) := by
    rw [hbridge,
      div_eq_mul_inv (Gamma ((n : ℂ) + (z - w)) / Gamma ((n : ℂ) + z)),
      hcpow_inv, show (n : ℂ) + (z - w) = (n : ℂ) + z - w by ring]
    ring
  rw [hdiff, norm_mul]
  have hratio := norm_gamma_ratio_div_cpow_sub_one_le hR hn_ceil ha hb
  have hM_z : ‖Gamma z * (Gamma (z - w))⁻¹‖ ≤ M :=
    (hM₀ z hz).trans (le_max_left M₀ 0)
  calc
    ‖Gamma ((n : ℂ) + (z - w)) / Gamma ((n : ℂ) + z) /
          ((n : ℂ) ^ ((z - w) - z)) - 1‖ *
        ‖Gamma z * (Gamma (z - w))⁻¹‖ ≤
        (16 + 12 * R ^ 2 + 4 * R) / (n : ℝ) * M :=
      mul_le_mul hratio hM_z (norm_nonneg _) (by positivity)
    _ = C / (n : ℝ) := by ring

/-- Uniform convergence of the rescaled Pochhammer product
`n ^ w * ∏ i ∈ range n, (1 - w / (i + z))` to `Γ(z) * Γ(z - w)⁻¹` on any compact subset `K`
of `{z : ℂ | 0 < z.re ∧ -1 < (z - w).re}`. -/
theorem tendstoUniformlyOn_cpow_mul_prod_one_sub_div {K : Set ℂ} (hK : IsCompact K) {w : ℂ}
    (hK_re : ∀ z ∈ K, 0 < z.re) (hK_sub : ∀ z ∈ K, -1 < (z - w).re) :
    TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        ((n : ℂ) ^ w) * ∏ i ∈ Finset.range n, (1 - w / ((i : ℂ) + z)))
      (fun z ↦ Gamma z * (Gamma (z - w))⁻¹)
      Filter.atTop K :=
  tendstoUniformlyOn_of_exists_norm_sub_le_div_nat
    (exists_norm_cpow_mul_prod_one_sub_div_sub_le hK hK_re hK_sub)

/-- Quantitative uniform $O(1/n)$ convergence of the multiplicative-parameter rescaled Pochhammer
product `n ^ w * ∏ i ∈ range n, (1 - w * u / (1 + i * u))` to `Γ(u⁻¹) * (Γ(u⁻¹ - w))⁻¹` on any
compact subset `K` of `{u : ℂ | 0 < u.re ∧ -1 < (u⁻¹ - w).re}`. -/
theorem exists_norm_cpow_mul_prod_one_sub_mul_div_sub_le {K : Set ℂ} (hK : IsCompact K) {w : ℂ}
    (hK_re : ∀ u ∈ K, 0 < u.re) (hK_sub : ∀ u ∈ K, -1 < (u⁻¹ - w).re) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n → ∀ u ∈ K,
      ‖((n : ℂ) ^ w) * (∏ i ∈ Finset.range n, (1 - w * u / (1 + (i : ℂ) * u))) -
        Gamma u⁻¹ * (Gamma (u⁻¹ - w))⁻¹‖ ≤ C / (n : ℝ) := by
  have hcont_inv : ContinuousOn (fun u : ℂ ↦ u⁻¹) K := by
    intro u hu
    have hu_ne : u ≠ 0 := by
      intro h0
      have hre := hK_re u hu
      rw [h0, zero_re] at hre
      exact lt_irrefl 0 hre
    exact (continuousAt_inv₀ hu_ne).continuousWithinAt
  set K' : Set ℂ := (fun u : ℂ ↦ u⁻¹) '' K
  have hK'_compact : IsCompact K' := hK.image_of_continuousOn hcont_inv
  have hK'_re : ∀ z ∈ K', 0 < z.re := by
    rintro z ⟨u, hu, rfl⟩
    have hu_re := hK_re u hu
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, zero_re] at hu_re
      exact lt_irrefl 0 hu_re
    rw [_root_.Complex.inv_re]
    exact div_pos hu_re (_root_.Complex.normSq_pos.mpr hu_ne)
  have hK'_sub : ∀ z ∈ K', -1 < (z - w).re := by
    rintro z ⟨u, hu, rfl⟩
    exact hK_sub u hu
  obtain ⟨N₀, C, hC, hbound⟩ :=
    exists_norm_cpow_mul_prod_one_sub_div_sub_le hK'_compact hK'_re hK'_sub
  refine ⟨max N₀ 1, C, hC, ?_⟩
  intro n hn u hu
  have hn0 : N₀ ≤ n := (le_max_left N₀ 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hu_inv_re : 0 < (u⁻¹).re := hK'_re u⁻¹ ⟨u, hu, rfl⟩
  have hprod_eq :
      ∏ i ∈ Finset.range n, (1 - w * u / (1 + (i : ℂ) * u)) =
        ∏ i ∈ Finset.range n, (1 - w / ((i : ℂ) + u⁻¹)) := by
    rw [prod_one_sub_mul_div_eq_gamma_ratio hn1 (hK_re u hu) (hK_sub u hu),
      prod_one_sub_div_eq_gamma_ratio hn1 hu_inv_re (hK_sub u hu)]
  rw [hprod_eq]
  exact hbound n hn0 u⁻¹ ⟨u, hu, rfl⟩

/-- Uniform convergence of the multiplicative-parameter rescaled Pochhammer product
`n ^ w * ∏ i ∈ range n, (1 - w * u / (1 + i * u))` to `Γ(u⁻¹) * (Γ(u⁻¹ - w))⁻¹` on any compact
subset `K` of `{u : ℂ | 0 < u.re ∧ -1 < (u⁻¹ - w).re}`. -/
theorem tendstoUniformlyOn_cpow_mul_prod_one_sub_mul_div {K : Set ℂ} (hK : IsCompact K) {w : ℂ}
    (hK_re : ∀ u ∈ K, 0 < u.re) (hK_sub : ∀ u ∈ K, -1 < (u⁻¹ - w).re) :
    TendstoUniformlyOn
      (fun (n : ℕ) (u : ℂ) ↦
        ((n : ℂ) ^ w) * ∏ i ∈ Finset.range n, (1 - w * u / (1 + (i : ℂ) * u)))
      (fun u ↦ Gamma u⁻¹ * (Gamma (u⁻¹ - w))⁻¹)
      Filter.atTop K :=
  tendstoUniformlyOn_of_exists_norm_sub_le_div_nat
    (exists_norm_cpow_mul_prod_one_sub_mul_div_sub_le hK hK_re hK_sub)

/-! ### Concrete evaluations, hypothesis-sharpness, and non-vacuity checks -/

/-- Exact evaluation at `a = 0, b = 1`: `Γ(n) / Γ(n + 1) = n⁻¹` for every nonzero `n : ℕ`. -/
theorem gamma_natCast_div_gamma_natCast_add_one {n : ℕ} (hn : n ≠ 0) :
    Gamma (n : ℂ) / Gamma ((n : ℂ) + 1) = (n : ℂ)⁻¹ := by
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hGn : Gamma (n : ℂ) ≠ 0 := by
    apply Gamma_ne_zero_of_re_pos
    simp only [natCast_re, Nat.cast_pos]
    exact Nat.pos_of_ne_zero hn
  rw [Gamma_add_one (n : ℂ) hn_c]
  field_simp [hn_c, hGn]

/-- Exact evaluation at `a = 1, b = 0`: `Γ(n + 1) / Γ(n) = n` for every nonzero `n : ℕ`. -/
theorem gamma_natCast_add_one_div_gamma_natCast {n : ℕ} (hn : n ≠ 0) :
    Gamma ((n : ℂ) + 1) / Gamma (n : ℂ) = (n : ℂ) := by
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hGn : Gamma (n : ℂ) ≠ 0 := by
    apply Gamma_ne_zero_of_re_pos
    simp only [natCast_re, Nat.cast_pos]
    exact Nat.pos_of_ne_zero hn
  rw [Gamma_add_one (n : ℂ) hn_c, mul_div_cancel_right₀ _ hGn]

/-- Rate-sharpness witness at `a = 2, b = 0`: for every nonzero `n : ℕ`,
`Γ(n + 2) / Γ(n) / n ^ (2 - 0) - 1 = n⁻¹`, showing that the `O(1 / n)` rate in
`PaperLib.Complex.exists_norm_gamma_ratio_div_cpow_sub_one_le` is sharp and that the unweighted
difference `Γ(n + 2) / Γ(n) - n ^ 2 = n` is unbounded when `(a - b).re > 0`. -/
theorem gamma_natCast_add_two_div_gamma_natCast_div_sq_sub_one {n : ℕ} (hn : n ≠ 0) :
    Gamma ((n : ℂ) + 2) / Gamma (n : ℂ) / ((n : ℂ) ^ ((2 : ℂ) - 0)) - 1 =
      (n : ℂ)⁻¹ := by
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hn1_c : (n : ℂ) + 1 ≠ 0 := by
    intro h0
    have hre := congrArg _root_.Complex.re h0
    simp only [add_re, natCast_re, one_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hGn : Gamma (n : ℂ) ≠ 0 := by
    apply Gamma_ne_zero_of_re_pos
    simp only [natCast_re, Nat.cast_pos]
    exact Nat.pos_of_ne_zero hn
  have hG2 : Gamma ((n : ℂ) + 2) = ((n : ℂ) + 1) * (n : ℂ) * Gamma (n : ℂ) := by
    rw [show (n : ℂ) + 2 = ((n : ℂ) + 1) + 1 by ring,
      Gamma_add_one _ hn1_c, Gamma_add_one _ hn_c, mul_assoc]
  rw [hG2, sub_zero, show ((n : ℂ) ^ (2 : ℂ)) = (n : ℂ) ^ (2 : ℕ) by
    rw [← _root_.Complex.cpow_natCast]; norm_num]
  field_simp [hn_c, hGn]
  ring

/-- Sharpness witness for the `1 ≤ n` hypothesis in
`PaperLib.Complex.prod_one_sub_div_eq_gamma_ratio`: at `n = 0` and `z = w = 1 / 2`, the empty
product equals `1` while the Gamma-ratio right-hand side equals `0`. -/
theorem prod_one_sub_div_zero_ne_gamma_ratio_at_pole :
    ∏ i ∈ Finset.range 0, (1 - (1 / 2 : ℂ) / ((i : ℂ) + 1 / 2)) ≠
      (Gamma ((0 : ℕ) + (1 / 2 : ℂ) - 1 / 2) / Gamma ((0 : ℕ) + (1 / 2 : ℂ))) *
        (Gamma (1 / 2 : ℂ) * (Gamma ((1 / 2 : ℂ) - 1 / 2))⁻¹) := by
  simp [_root_.Complex.Gamma_zero]

/-! ### Non-vacuity checks for generalized theorems -/

example :
    ‖Gamma ((68 : ℂ) + (1 + I)) / Gamma ((68 : ℂ) + (2 - I)) -
        (68 : ℂ) ^ ((1 + I) - (2 - I))‖ ≤
      (16 + 12 * (3 : ℝ) ^ 2 + 4 * 3) / (68 : ℝ) := by
  refine norm_gamma_ratio_sub_cpow_le_of_sub_re_nonpos (R := 3) (by positivity)
    (by norm_num) ?_ ?_ (by simp)
  · calc
      ‖(1 : ℂ) + I‖ ≤ ‖(1 : ℂ)‖ + ‖I‖ := norm_add_le 1 I
      _ = 2 := by norm_num
      _ ≤ 3 := by norm_num
  · calc
      ‖(2 : ℂ) - I‖ ≤ ‖(2 : ℂ)‖ + ‖I‖ := norm_sub_le 2 I
      _ = 3 := by norm_num

example :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n →
      ‖Gamma ((n : ℂ) + (1 + 2 * I)) / Gamma ((n : ℂ) + (2 - 3 * I)) -
          (n : ℂ) ^ ((1 + 2 * I) - (2 - 3 * I))‖ ≤ C / (n : ℝ) := by
  obtain ⟨N₀, C, hC, hbound⟩ :=
    exists_norm_gamma_ratio_sub_cpow_le_of_sub_re_nonpos (α := 2) (β := 3)
      (by norm_num) (by norm_num)
  refine ⟨N₀, C, hC, fun n hn ↦ hbound n hn (1 + 2 * I) (2 - 3 * I) ?_ ?_ ?_ ?_ ?_⟩
  · simp only [add_re, one_re, mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one,
      sub_zero, add_zero]
    norm_num
  · simp only [sub_re, re_ofNat, mul_re, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_zero]
    norm_num
  · simp only [add_im, one_im, mul_im, re_ofNat, I_im, mul_one, im_ofNat, I_re, mul_zero,
      add_zero, zero_add]
    norm_num
  · simp only [sub_im, im_ofNat, mul_im, re_ofNat, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_sub, abs_neg]
    norm_num
  · simp only [sub_re, add_re, one_re, mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im,
      mul_one, sub_zero, add_zero]
    norm_num

example :
    (∃ N₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n → ∀ u ∈ Metric.closedBall (2 : ℂ) 1,
      ‖((n : ℂ) ^ ((1 / 2 : ℂ) + I)) *
          (∏ i ∈ Finset.range n,
            (1 - ((1 / 2 : ℂ) + I) * u / (1 + (i : ℂ) * u))) -
        Gamma u⁻¹ * (Gamma (u⁻¹ - ((1 / 2 : ℂ) + I)))⁻¹‖ ≤ C / (n : ℝ)) ∧
    TendstoUniformlyOn
      (fun (n : ℕ) (u : ℂ) ↦
        ((n : ℂ) ^ ((1 / 2 : ℂ) + I)) *
          ∏ i ∈ Finset.range n,
            (1 - ((1 / 2 : ℂ) + I) * u / (1 + (i : ℂ) * u)))
      (fun u ↦ Gamma u⁻¹ * (Gamma (u⁻¹ - ((1 / 2 : ℂ) + I)))⁻¹)
      Filter.atTop (Metric.closedBall (2 : ℂ) 1) := by
  have hK : IsCompact (Metric.closedBall (2 : ℂ) 1) := isCompact_closedBall (2 : ℂ) 1
  have hK_re : ∀ u ∈ Metric.closedBall (2 : ℂ) 1, 0 < u.re := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have hre : |(u - 2).re| ≤ 1 := (_root_.Complex.abs_re_le_norm (u - 2)).trans hu
    rw [abs_le, sub_re, re_ofNat] at hre
    linarith
  have hK_sub : ∀ u ∈ Metric.closedBall (2 : ℂ) 1, -1 < (u⁻¹ - ((1 / 2 : ℂ) + I)).re := by
    intro u hu
    have hu_re := hK_re u hu
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, zero_re] at hu_re
      exact lt_irrefl 0 hu_re
    have hinv_re : 0 < (u⁻¹).re := by
      rw [_root_.Complex.inv_re]
      exact div_pos hu_re (_root_.Complex.normSq_pos.mpr hu_ne)
    simp only [sub_re, add_re, div_ofNat_re, one_re, I_re, add_zero]
    linarith
  exact ⟨exists_norm_cpow_mul_prod_one_sub_mul_div_sub_le hK hK_re hK_sub,
    tendstoUniformlyOn_cpow_mul_prod_one_sub_mul_div hK hK_re hK_sub⟩

end PaperLib.Complex
