module

public import PaperLib.Analysis.OrthogonalPolynomials.ContinuousDualHahnMeasure.Defs

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values

/-!
# Stirling Scaling Limit for the Continuous Dual Hahn Continuous Integral

This module proves the asymptotic scaling limit as `c → +∞` for the continuous part of the
continuous dual Hahn orthogonality functional:
$$
  \lim_{n \to \infty}
    \frac{\Lambda^{\mathrm{cont}}_{a,b,c+n}(1)}{\Gamma(a + c + n)\,\Gamma(b + c + n)}
  = \Gamma(a + b)
$$
for all real `a > 0`, `b > 0`, and `c > 0`.

After rescaling `y = √(c + n) · u` on `(0, ∞)`, Stirling's formula in the right half-plane
reduces the ratio `‖Γ(c' + i√c' u)‖² / (Γ(a + c') Γ(b + c'))` to
`(c')^{-(a + b)} exp(c' g(u / √c'))`, where `g(t) = log(1 + t²) - 2 t arctan t` satisfies both
the uniform decay bound `g(t) ≤ -(1/2) min(t², t)` and the quadratic expansion
`-t² ≤ g(t) ≤ -t² + t⁴ / 6`. Combined with the vertical-line Stirling asymptotics of
`‖Γ(a + iy) Γ(b + iy) / Γ(2iy)‖²`, dominated convergence evaluates the limit as
`∫_0^∞ 2 u^{2(a + b) - 1} e^{-u²} du = Γ(a + b)`.

## Main declarations

* `ContinuousDualHahn.tendsto_contIntegral_one_div_gamma_prod`: convergence of
  `contIntegral a b (c + n) 1 / (Γ(a + c + n) Γ(b + c + n))` to `Γ(a + b)` as `n → ∞`.
-/

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Nat Real

namespace ContinuousDualHahn

/-! ### Section 1: Elementary Calculus Bounds for `log (1 + t ^ 2) - 2 * t * arctan t` -/

private lemma hasDerivAt_stirlingPhase (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + x ^ 2) - 2 * x * Real.arctan x)
      (-2 * Real.arctan t) t := by
  have hpos : 1 + t ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x ^ 2)) (2 * t / (1 + t ^ 2)) t := by
    have hp : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    exact hp.log hpos
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.arctan x)
      (2 * Real.arctan t + 2 * t / (1 + t ^ 2)) t := by
    have hm := ((hasDerivAt_id t).const_mul 2).mul (Real.hasDerivAt_arctan t)
    refine hm.congr_deriv ?_
    simp [div_eq_mul_inv]
  refine (h1.sub h2).congr_deriv ?_
  ring

private lemma stirlingPhase_le_neg_half_min {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t ^ 2) - 2 * t * Real.arctan t ≤ -(1 / 2) * min (t ^ 2) t := by
  set g : ℝ → ℝ := fun x ↦ Real.log (1 + x ^ 2) - 2 * x * Real.arctan x
  have hg0 : g 0 = 0 := by simp [g]
  have hlog_cont : ContinuousOn (fun u : ℝ ↦ Real.log (1 + u ^ 2)) Set.univ :=
    ((by fun_prop : ContinuousOn (fun u : ℝ ↦ 1 + u ^ 2) Set.univ).log
      (fun u _ ↦ by positivity))
  have harc_ge_half : ∀ x ∈ Set.Icc (0 : ℝ) 1, x / 2 ≤ Real.arctan x := by
    intro x hx
    have hmono : MonotoneOn (fun u : ℝ ↦ Real.arctan u - u / 2) (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact (Real.continuous_arctan.sub (continuous_id.div_const 2)).continuousOn
      · exact (Real.differentiable_arctan.sub (differentiable_id.div_const 2)).differentiableOn
      · intro u hu
        rw [interior_Icc] at hu
        have hd : HasDerivAt (fun v : ℝ ↦ Real.arctan v - v / 2) ((1 + u ^ 2)⁻¹ - 1 / 2) u := by
          simpa using (Real.hasDerivAt_arctan u).fun_sub ((hasDerivAt_id u).div_const 2)
        rw [hd.deriv]
        have h1 : 1 + u ^ 2 ≤ 2 := by nlinarith [hu.1, hu.2]
        have h2 : (1 / 2 : ℝ) ≤ (1 + u ^ 2)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by positivity) h1
        linarith
    have h0 := hmono ⟨le_refl 0, by norm_num⟩ hx hx.1
    simp at h0; linarith
  have hle_Icc1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≤ -(1 / 2) * x ^ 2 := by
    intro x hx
    have hanti : AntitoneOn (fun u : ℝ ↦ g u + u ^ 2 / 2) (Set.Icc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      · exact ((hlog_cont.mono (Set.subset_univ _)).sub (by fun_prop)).add (by fun_prop)
      · intro u _
        have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u := by
          have := (hasDerivAt_pow 2 u).div_const 2
          refine this.congr_deriv ?_; ring
        exact ((hasDerivAt_stirlingPhase u).add h2).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hd : HasDerivAt (fun v : ℝ ↦ g v + v ^ 2 / 2) (-2 * Real.arctan u + u) u := by
          have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u := by
            have := (hasDerivAt_pow 2 u).div_const 2
            refine this.congr_deriv ?_; ring
          exact (hasDerivAt_stirlingPhase u).add h2
        rw [hd.deriv]
        linarith [harc_ge_half u ⟨hu.1.le, hu.2.le⟩]
    have h0 := hanti ⟨le_refl 0, by norm_num⟩ hx hx.1
    simp [hg0] at h0; linarith
  by_cases ht1 : t ≤ 1
  · rw [min_eq_left (by nlinarith)]; exact hle_Icc1 t ⟨ht, ht1⟩
  · push Not at ht1
    rw [min_eq_right (by nlinarith)]
    have hg1 : g 1 ≤ -(1 / 2) := by simpa using hle_Icc1 1 ⟨by norm_num, le_refl 1⟩
    have hanti : AntitoneOn (fun u : ℝ ↦ g u + u) (Set.Ici 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
      · exact ((hlog_cont.mono (Set.subset_univ _)).sub (by fun_prop)).add (by fun_prop)
      · exact fun u _ ↦ ((hasDerivAt_stirlingPhase u).add
          (hasDerivAt_id u)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have hd : HasDerivAt (fun v : ℝ ↦ g v + v) (-2 * Real.arctan u + 1) u :=
          (hasDerivAt_stirlingPhase u).add (hasDerivAt_id u)
        rw [hd.deriv]
        have harc1 : 1 / 2 ≤ Real.arctan u :=
          (harc_ge_half 1 ⟨by norm_num, le_refl 1⟩).trans (Real.arctan_mono hu.le)
        linarith
    have h0 := hanti (le_refl 1) ht1.le ht1.le
    dsimp only at h0
    linarith

private lemma stirlingPhase_bounds {t : ℝ} (ht : 0 ≤ t) :
    -t ^ 2 ≤ Real.log (1 + t ^ 2) - 2 * t * Real.arctan t ∧
      Real.log (1 + t ^ 2) - 2 * t * Real.arctan t ≤ -t ^ 2 + t ^ 4 / 6 := by
  set g : ℝ → ℝ := fun x ↦ Real.log (1 + x ^ 2) - 2 * x * Real.arctan x
  have hg0 : g 0 = 0 := by simp [g]
  have hlog_cont : ContinuousOn (fun u : ℝ ↦ Real.log (1 + u ^ 2)) Set.univ :=
    ((by fun_prop : ContinuousOn (fun u : ℝ ↦ 1 + u ^ 2) Set.univ).log
      (fun u _ ↦ by positivity))
  have harc_le : ∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x := by
    intro x hx
    have hanti : AntitoneOn (fun u : ℝ ↦ Real.arctan u - u) (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact (Real.continuous_arctan.sub continuous_id).continuousOn
      · exact (Real.differentiable_arctan.sub differentiable_id).differentiableOn
      · intro u _
        have hd : HasDerivAt (fun v : ℝ ↦ Real.arctan v - v) (1 / (1 + u ^ 2) - 1) u :=
          (Real.hasDerivAt_arctan u).fun_sub (hasDerivAt_id u)
        rw [hd.deriv, one_div]
        have h1 : (1 + u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])
        linarith
    have h0 := hanti (le_refl 0) hx hx
    simp at h0; linarith
  have harc_ge : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 3 ≤ Real.arctan x := by
    intro x hx
    have hmono : MonotoneOn (fun u : ℝ ↦ Real.arctan u - (u - u ^ 3 / 3)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_arctan.sub
          (continuous_id.sub ((continuous_id.pow 3).div_const 3))).continuousOn
      · exact (Real.differentiable_arctan.sub
          (differentiable_id.sub ((differentiable_id.pow 3).div_const 3))).differentiableOn
      · intro u _
        have hd : HasDerivAt (fun v : ℝ ↦ Real.arctan v - (v - v ^ 3 / 3))
            (1 / (1 + u ^ 2) - (1 - u ^ 2)) u := by
          have h1 : HasDerivAt (fun v : ℝ ↦ v ^ 3 / 3) (u ^ 2) u := by
            have := (hasDerivAt_pow 3 u).div_const 3
            refine this.congr_deriv ?_; ring
          exact (Real.hasDerivAt_arctan u).fun_sub ((hasDerivAt_id u).fun_sub h1)
        rw [hd.deriv, one_div]
        have hpos : 0 < 1 + u ^ 2 := by positivity
        have hmul : (1 - u ^ 2) * (1 + u ^ 2) ≤ 1 := by nlinarith [sq_nonneg (u ^ 2)]
        have hinv : 1 - u ^ 2 ≤ (1 + u ^ 2)⁻¹ := by
          rw [← one_div, le_div_iff₀ hpos]; exact hmul
        linarith
    have h0 := hmono (le_refl 0) hx hx
    simp at h0; linarith
  constructor
  · have hmono : MonotoneOn (fun u : ℝ ↦ g u + u ^ 2) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((hlog_cont.mono (Set.subset_univ _)).sub (by fun_prop)).add (by fun_prop)
      · exact fun u _ ↦ ((hasDerivAt_stirlingPhase u).add
          (hasDerivAt_pow 2 u)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have hd : HasDerivAt (fun v : ℝ ↦ g v + v ^ 2) (-2 * Real.arctan u + 2 * u) u := by
          have := (hasDerivAt_stirlingPhase u).add (hasDerivAt_pow 2 u)
          refine this.congr_deriv ?_; ring
        rw [hd.deriv]
        linarith [harc_le u hu.le]
    have h0 := hmono (le_refl 0) ht ht
    simp [hg0] at h0; linarith
  · have hanti : AntitoneOn (fun u : ℝ ↦ g u + u ^ 2 - u ^ 4 / 6) (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact (((hlog_cont.mono (Set.subset_univ _)).sub (by fun_prop)).add (by fun_prop)).sub
          (by fun_prop)
      · refine fun u _ ↦ (((hasDerivAt_stirlingPhase u).add
          (hasDerivAt_pow 2 u)).sub
          ((hasDerivAt_pow 4 u).div_const 6)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have hd : HasDerivAt (fun v : ℝ ↦ g v + v ^ 2 - v ^ 4 / 6)
            (-2 * Real.arctan u + 2 * u - 2 * u ^ 3 / 3) u := by
          have h1 := ((hasDerivAt_stirlingPhase u).add
            (hasDerivAt_pow 2 u)).sub ((hasDerivAt_pow 4 u).div_const 6)
          refine h1.congr_deriv ?_; ring
        rw [hd.deriv]
        linarith [harc_ge u hu.le]
    have h0 := hanti (le_refl 0) ht ht
    simp [hg0] at h0; linarith

/-! ### Section 2: Quantitative Stirling Ratio Estimate -/

private lemma abs_log_Gamma_real_sub_stirling {x : ℝ} (hx : 0 < x) :
    |Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2)| ≤
      2 / x := by
  have hs0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hst := ((Complex.abs_re_le_norm (TauCeti.stirlingRemainder (x : ℂ))).trans_lt
    (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg (by simpa using hx.le) hs0)).le
  rw [TauCeti.stirlingRemainder_ofReal hx, Complex.ofReal_re, Complex.norm_real,
    Real.norm_of_nonneg hx.le] at hst
  exact hst.trans (by rw [div_le_div_iff₀ (by positivity) hx]; linarith)

private lemma abs_log_stirling_ratio_le {a b c y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 1 ≤ c) (hy : 0 < y) :
    |Real.log (‖Complex.Gamma ((c : ℂ) + Complex.I * y)‖ ^ 2 /
        (Real.Gamma (a + c) * Real.Gamma (b + c))) -
      (-(a + b) * Real.log c +
        c * (Real.log (1 + (y / c) ^ 2) - 2 * (y / c) * Real.arctan (y / c)) -
        Real.log (1 + (y / c) ^ 2) / 2)| ≤
      (8 + 2 * a ^ 2 + 2 * b ^ 2 + a + b) / c := by
  have hc_pos : 0 < c := by linarith
  set s : ℂ := (c : ℂ) + Complex.I * y
  have hs_re : s.re = c := by simp [s]
  have hs_im : s.im = y := by simp [s]
  have hs0 : s ≠ 0 := fun h ↦ hc_pos.ne' (by simpa [hs_re] using congrArg Complex.re h)
  have harg_eq : s.arg = Real.arctan (y / c) := by
    have h1 : s = (c : ℂ) + (y : ℂ) * Complex.I := by simp [s, mul_comm]
    rw [h1, Complex.arg_add_mul_I_of_pos hy]
    have h2 := Real.arctan_inv_of_pos (div_pos hy hc_pos)
    rw [inv_div] at h2
    linarith
  have hs_slit : s ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hst_s := ((Complex.abs_re_le_norm (TauCeti.stirlingRemainder s)).trans_lt
    (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg (by linarith) hs0)).le
  rw [TauCeti.stirlingRemainder_re hs_slit, hs_re, hs_im, harg_eq] at hst_s
  have hnorm_s : ‖s‖ = c * Real.sqrt (1 + (y / c) ^ 2) := by
    have hsq : ‖s‖ ^ 2 = (c * Real.sqrt (1 + (y / c) ^ 2)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hs_re, hs_im, mul_pow,
        Real.sq_sqrt (by positivity)]
      field_simp [hc_pos.ne']
    nlinarith [norm_nonneg s, mul_nonneg hc_pos.le (Real.sqrt_nonneg (1 + (y / c) ^ 2))]
  have hnorm_ge : c ≤ ‖s‖ := by
    simpa [hs_re, abs_of_pos hc_pos] using Complex.abs_re_le_norm s
  have hst_s' : |Real.log ‖Complex.Gamma s‖ -
      ((c - 1 / 2) * (Real.log c + Real.log (1 + (y / c) ^ 2) / 2) -
        y * Real.arctan (y / c) - c + Real.log (2 * Real.pi) / 2)| ≤ 2 / c := by
    have hlog_s : Real.log ‖s‖ = Real.log c + Real.log (1 + (y / c) ^ 2) / 2 := by
      rw [hnorm_s, Real.log_mul hc_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne',
        Real.log_sqrt (by positivity)]
    rw [hlog_s] at hst_s
    have h2div : 1 / (6 * ‖s‖) ≤ 2 / c := by
      rw [div_le_div_iff₀ (by linarith) hc_pos]
      linarith
    exact hst_s.trans h2div
  have hst_a := (abs_log_Gamma_real_sub_stirling (by linarith : 0 < a + c)).trans
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hc_pos (by linarith))
  have hst_b := (abs_log_Gamma_real_sub_stirling (by linarith : 0 < b + c)).trans
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hc_pos (by linarith))
  have hG_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rwa [hs_re])
  have hlog_lhs : Real.log (‖Complex.Gamma s‖ ^ 2 / (Real.Gamma (a + c) * Real.Gamma (b + c))) =
      2 * Real.log ‖Complex.Gamma s‖ - Real.log (Real.Gamma (a + c)) -
        Real.log (Real.Gamma (b + c)) := by
    rw [Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr hG_ne))
        (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))).ne',
      Real.log_pow, Real.log_mul (Real.Gamma_pos_of_pos (by linarith)).ne'
        (Real.Gamma_pos_of_pos (by linarith)).ne']
    push_cast; ring
  have hlog_shift (x : ℝ) (hx : 0 < x) :
      |((x + c - 1 / 2) * Real.log (x + c) - (x + c)) -
        ((x + c - 1 / 2) * Real.log c - c)| ≤ (2 * x ^ 2 + x) / c := by
    have hlog_eq : Real.log (x + c) = Real.log c + Real.log (1 + x / c) := by
      rw [← Real.log_mul hc_pos.ne' (by positivity)]
      congr 1; field_simp [hc_pos.ne']; ring
    rw [hlog_eq]
    have hrew : ((x + c - 1 / 2) * (Real.log c + Real.log (1 + x / c)) - (x + c)) -
        ((x + c - 1 / 2) * Real.log c - c) =
        (x - 1 / 2) * Real.log (1 + x / c) + c * (Real.log (1 + x / c) - x / c) := by
      field_simp [hc_pos.ne']; ring
    rw [hrew]
    have hlog_up : Real.log (1 + x / c) ≤ x / c := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x / c)]
    have hlog_lo : x / c - (x / c) ^ 2 ≤ Real.log (1 + x / c) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + x / c)⁻¹)
      rw [Real.log_inv] at h1
      have h2 : 1 - (1 + x / c)⁻¹ = (x / c) / (1 + x / c) := by
        field_simp [show (1 + x / c : ℝ) ≠ 0 by positivity]; ring
      have h3 : x / c - (x / c) ^ 2 ≤ (x / c) / (1 + x / c) := by
        rw [le_div_iff₀ (by positivity : 0 < 1 + x / c)]
        nlinarith [sq_nonneg (x / c), div_pos hx hc_pos]
      linarith
    have hlog_nn : 0 ≤ Real.log (1 + x / c) := Real.log_nonneg (by linarith [div_pos hx hc_pos])
    have ht1 : |(x - 1 / 2) * Real.log (1 + x / c)| ≤ (x + 1 / 2) * (x / c) := by
      rw [abs_mul, abs_of_nonneg hlog_nn]
      have habs : |x - 1 / 2| ≤ x + 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul habs hlog_up hlog_nn (by linarith)
    have ht2 : |c * (Real.log (1 + x / c) - x / c)| ≤ x ^ 2 / c := by
      rw [abs_mul, abs_of_pos hc_pos]
      have habs : |Real.log (1 + x / c) - x / c| ≤ (x / c) ^ 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc c * |Real.log (1 + x / c) - x / c|
          ≤ c * (x / c) ^ 2 := mul_le_mul_of_nonneg_left habs hc_pos.le
        _ = x ^ 2 / c := by field_simp [hc_pos.ne']
    have hsum := (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have hle : (x + 1 / 2) * (x / c) + x ^ 2 / c ≤ (2 * x ^ 2 + x) / c := by
      have heq : (x + 1 / 2) * (x / c) + x ^ 2 / c = (2 * x ^ 2 + x / 2) / c := by
        field_simp [hc_pos.ne']; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) hc_pos.le
    exact hsum.trans hle
  have hsh_a := hlog_shift a ha
  have hsh_b := hlog_shift b hb
  rw [hlog_lhs]
  have halg : 2 * ((c - 1 / 2) * (Real.log c + Real.log (1 + (y / c) ^ 2) / 2) -
        y * Real.arctan (y / c) - c + Real.log (2 * Real.pi) / 2) -
      ((a + c - 1 / 2) * Real.log c - c + Real.log (2 * Real.pi) / 2) -
      ((b + c - 1 / 2) * Real.log c - c + Real.log (2 * Real.pi) / 2) =
      -(a + b) * Real.log c +
        c * (Real.log (1 + (y / c) ^ 2) - 2 * (y / c) * Real.arctan (y / c)) -
        Real.log (1 + (y / c) ^ 2) / 2 := by
    field_simp [hc_pos.ne']; ring
  have hdiff_eq :
      (2 * Real.log ‖Complex.Gamma s‖ - Real.log (Real.Gamma (a + c)) -
          Real.log (Real.Gamma (b + c))) -
        (-(a + b) * Real.log c +
          c * (Real.log (1 + (y / c) ^ 2) - 2 * (y / c) * Real.arctan (y / c)) -
          Real.log (1 + (y / c) ^ 2) / 2) =
      2 * (Real.log ‖Complex.Gamma s‖ -
          ((c - 1 / 2) * (Real.log c + Real.log (1 + (y / c) ^ 2) / 2) -
            y * Real.arctan (y / c) - c + Real.log (2 * Real.pi) / 2)) -
        (Real.log (Real.Gamma (a + c)) -
          ((a + c - 1 / 2) * Real.log (a + c) - (a + c) + Real.log (2 * Real.pi) / 2)) -
        (Real.log (Real.Gamma (b + c)) -
          ((b + c - 1 / 2) * Real.log (b + c) - (b + c) + Real.log (2 * Real.pi) / 2)) -
        (((a + c - 1 / 2) * Real.log (a + c) - (a + c)) -
          ((a + c - 1 / 2) * Real.log c - c)) -
        (((b + c - 1 / 2) * Real.log (b + c) - (b + c)) -
          ((b + c - 1 / 2) * Real.log c - c)) := by
    linarith [halg]
  rw [hdiff_eq]
  rw [abs_le] at hst_s' hst_a hst_b hsh_a hsh_b ⊢
  constructor <;> linarith [show (8 + 2 * a ^ 2 + 2 * b ^ 2 + a + b) / c =
    2 * (2 / c) + 2 / c + 2 / c + (2 * a ^ 2 + a) / c + (2 * b ^ 2 + b) / c by ring]

/-! ### Section 3: Asymptotics of `‖Γ(a + iy) Γ(b + iy) / Γ(2iy)‖ ^ 2` and Scaling Limit -/

/-- Exact asymptotic limit of the `a, b`-factor of `weight`:
`‖Γ(a + iy) Γ(b + iy) / Γ(2iy)‖ ^ 2 / (4 * π * y ^ (2 * (a + b) - 1)) → 1` as `y → +∞`. -/
private lemma tendsto_ab_factor_div (a b : ℝ) :
    Tendsto (fun y : ℝ ↦
        (‖Complex.Gamma ((a : ℂ) + Complex.I * y)‖ ^ 2 *
          ‖Complex.Gamma ((b : ℂ) + Complex.I * y)‖ ^ 2 *
          (‖Complex.Gamma (2 * Complex.I * y)‖ ^ 2)⁻¹) /
          (4 * Real.pi * y ^ (2 * (a + b) - 1)))
      atTop (𝓝 1) := by
  have hcomap : Tendsto (id : ℝ → ℝ) atTop (Filter.comap abs atTop) :=
    Filter.tendsto_comap_iff.mpr (tendsto_abs_atTop_atTop)
  have hGa := ((Complex.tendsto_norm_Gamma_add_mul_I_div a).comp hcomap).pow 2
  have hGb := ((Complex.tendsto_norm_Gamma_add_mul_I_div b).comp hcomap).pow 2
  have hsinh : Tendsto (fun y : ℝ ↦ Real.sinh (2 * Real.pi * y) / (Real.exp (2 * Real.pi * y) / 2))
      atTop (𝓝 1) := by
    have hexp0 : Tendsto (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * y))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have := Filter.tendsto_id.const_mul_atTop (show (0 : ℝ) < 4 * Real.pi by positivity)
      exact Filter.tendsto_neg_atTop_atBot.comp this
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp0
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
    rw [Real.sinh_eq]
    have he : Real.exp (2 * Real.pi * y) ≠ 0 := (Real.exp_pos _).ne'
    have hmul : Real.exp (-(4 * Real.pi * y)) * Real.exp (2 * Real.pi * y) =
        Real.exp (-(2 * Real.pi * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), sub_div, div_self he]
    congr 1
    rw [eq_div_iff he, hmul]
  have hprod := (hGa.mul hGb).mul hsinh
  simp only [one_pow, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have habs : |y| = y := abs_of_pos hy
  have hmul_c (x : ℝ) : (x : ℂ) + (y : ℂ) * Complex.I = (x : ℂ) + Complex.I * y := by ring
  dsimp only [Function.comp_apply, id_eq]
  rw [habs, hmul_c a, hmul_c b, inv_norm_Gamma_two_I_mul_sq hy]
  have hsq_exp : (Real.exp (-Real.pi * y / 2)) ^ 2 * (Real.exp (-Real.pi * y / 2)) ^ 2 *
      Real.exp (2 * Real.pi * y) = 1 := by
    simp_rw [sq, ← Real.exp_add]
    rw [show -Real.pi * y / 2 + -Real.pi * y / 2 +
      (-Real.pi * y / 2 + -Real.pi * y / 2) + 2 * Real.pi * y = 0 by ring, Real.exp_zero]
  have hsq_rpow : (y ^ (a - 1 / 2)) ^ 2 * (y ^ (b - 1 / 2)) ^ 2 * y =
      y ^ (2 * (a + b) - 1) := by
    have hsq (r : ℝ) : (y ^ r) ^ 2 = y ^ (2 * r) := by
      rw [← Real.rpow_natCast (y ^ r) 2, ← Real.rpow_mul hy.le]; simp [mul_comm]
    rw [hsq, hsq, ← Real.rpow_add hy, ← Real.rpow_add_one hy.ne']
    congr 1; ring
  have hsqrt : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hyr : y ^ (2 * (a + b) - 1) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  have hlhs_den : (Real.sqrt (2 * Real.pi) * y ^ (a - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
      (Real.sqrt (2 * Real.pi) * y ^ (b - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
      (Real.exp (2 * Real.pi * y) / 2) =
      2 * Real.pi ^ 2 * (y ^ (2 * (a + b) - 1) / y) := by
    have hstep :
        (Real.sqrt (2 * Real.pi) * y ^ (a - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
          (Real.sqrt (2 * Real.pi) * y ^ (b - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
          (Real.exp (2 * Real.pi * y) / 2) =
        ((Real.sqrt (2 * Real.pi)) ^ 2) ^ 2 / 2 *
          ((y ^ (a - 1 / 2)) ^ 2 * (y ^ (b - 1 / 2)) ^ 2) *
          ((Real.exp (-Real.pi * y / 2)) ^ 2 * (Real.exp (-Real.pi * y / 2)) ^ 2 *
            Real.exp (2 * Real.pi * y)) := by ring
    rw [hstep, hsqrt, hsq_exp, mul_one]
    have hyr' : (y ^ (a - 1 / 2)) ^ 2 * (y ^ (b - 1 / 2)) ^ 2 = y ^ (2 * (a + b) - 1) / y := by
      rw [eq_div_iff hy.ne']; exact hsq_rpow
    rw [hyr']; ring
  have hrew :
      (‖Complex.Gamma ((a : ℂ) + Complex.I * y)‖ /
          (Real.sqrt (2 * Real.pi) * y ^ (a - 1 / 2) * Real.exp (-Real.pi * y / 2))) ^ 2 *
        (‖Complex.Gamma ((b : ℂ) + Complex.I * y)‖ /
          (Real.sqrt (2 * Real.pi) * y ^ (b - 1 / 2) * Real.exp (-Real.pi * y / 2))) ^ 2 *
        (Real.sinh (2 * Real.pi * y) / (Real.exp (2 * Real.pi * y) / 2)) =
      (‖Complex.Gamma ((a : ℂ) + Complex.I * y)‖ ^ 2 *
          ‖Complex.Gamma ((b : ℂ) + Complex.I * y)‖ ^ 2 * Real.sinh (2 * Real.pi * y)) /
        ((Real.sqrt (2 * Real.pi) * y ^ (a - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
          (Real.sqrt (2 * Real.pi) * y ^ (b - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
          (Real.exp (2 * Real.pi * y) / 2)) := by
    rw [div_pow, div_pow]; ring
  rw [hrew, hlhs_den]
  field_simp [hpi, hyr, hy.ne']
  ring

/-- Change of variables `t = u ^ 2`: `∫_{u > 0} 2 * u ^ (2 * s - 1) * exp (-u ^ 2) du = Γ(s)`. -/
private lemma integral_two_mul_rpow_exp_neg_sq {s : ℝ} (hs : 0 < s) :
    ∫ u in Set.Ioi (0 : ℝ), 2 * u ^ (2 * s - 1) * Real.exp (-(u ^ 2)) = Real.Gamma s := by
  rw [Real.Gamma_eq_integral hs]
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * u) (Set.Ioi 0) u := fun u _ ↦ by
    simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ ↦ x ^ 2) (Set.Ioi 0) := by
    intro x hx y hy hxy
    nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
  have himg : (fun x : ℝ ↦ x ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; positivity
    · intro ht; exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    hinj (fun t : ℝ ↦ Real.exp (-t) * t ^ (s - 1))
  rw [himg] at hsub
  rw [hsub]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hpow : (u ^ 2) ^ (s - 1) = u ^ (2 * (s - 1)) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le]
    norm_num
  have h1 : u * u ^ (2 * (s - 1)) = u ^ (2 * s - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hu.ne']
    congr 1; ring
  rw [abs_of_pos (by linarith : 0 < 2 * u), smul_eq_mul, hpow]
  calc 2 * u ^ (2 * s - 1) * Real.exp (-(u ^ 2))
      = 2 * (u * u ^ (2 * (s - 1))) * Real.exp (-(u ^ 2)) := by rw [h1]
    _ = 2 * u * (Real.exp (-(u ^ 2)) * u ^ (2 * (s - 1))) := by ring

/-- Uniform dominating bound for the rescaled integrand `y = √c' · u` when `c' ≥ 1`. -/
private lemma rescaled_integrand_bound {a b Ca Cb c' u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc' : 1 ≤ c') (hu : 0 < u) (hCa : 0 < Ca) (hCb : 0 < Cb)
    (hGa : ∀ σ ∈ Set.Icc a a, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Ca * |t| ^ (σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2))
    (hGb : ∀ σ ∈ Set.Icc b b, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Cb * |t| ^ (σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) :
    (1 / (2 * Real.pi)) * Real.sqrt c' * weight a b c' (Real.sqrt c' * u) /
        (Real.Gamma (a + c') * Real.Gamma (b + c')) ≤
      ((1 / (2 * Real.pi)) *
          max ((Real.Gamma a * Real.Gamma b) ^ 2 / Real.pi * Real.exp (2 * Real.pi))
              ((Ca * Cb) ^ 2 / Real.pi) *
          Real.exp ((8 + 2 * a ^ 2 + 2 * b ^ 2 + a + b) + 1 / 2)) *
        ((1 + u ^ (2 * (a + b) - 1)) * Real.exp (-(1 / 2) * u)) := by
  have hc'_pos : 0 < c' := by linarith
  have hs_pos : 0 < Real.sqrt c' := Real.sqrt_pos.mpr hc'_pos
  set y : ℝ := Real.sqrt c' * u
  have hy : 0 < y := mul_pos hs_pos hu
  set Econst : ℝ := 8 + 2 * a ^ 2 + 2 * b ^ 2 + a + b
  set Csmall : ℝ := (Real.Gamma a * Real.Gamma b) ^ 2 / Real.pi * Real.exp (2 * Real.pi)
  set Clarge : ℝ := (Ca * Cb) ^ 2 / Real.pi
  have hfactor :
      (1 / (2 * Real.pi)) * Real.sqrt c' * weight a b c' y /
          (Real.Gamma (a + c') * Real.Gamma (b + c')) =
        (1 / (2 * Real.pi)) *
          (‖Complex.Gamma ((a : ℂ) + Complex.I * y)‖ ^ 2 *
            ‖Complex.Gamma ((b : ℂ) + Complex.I * y)‖ ^ 2 *
            (‖Complex.Gamma (2 * Complex.I * y)‖ ^ 2)⁻¹ * c' ^ (1 / 2 - (a + b))) *
          (c' ^ (a + b) * (‖Complex.Gamma ((c' : ℂ) + Complex.I * y)‖ ^ 2 /
            (Real.Gamma (a + c') * Real.Gamma (b + c')))) := by
    rw [weight_def]
    have hr : Real.sqrt c' = c' ^ (1 / 2 - (a + b)) * c' ^ (a + b) := by
      rw [← Real.rpow_add hc'_pos, show 1 / 2 - (a + b) + (a + b) = 1 / 2 by ring,
        Real.sqrt_eq_rpow]
    rw [norm_div, norm_mul, norm_mul, div_pow, mul_pow, mul_pow, div_eq_mul_inv, hr]
    ring
  rw [hfactor]
  have hst := (abs_le.mp (abs_log_stirling_ratio_le ha hb hc' hy)).2
  have hphase := stirlingPhase_le_neg_half_min (div_nonneg hy.le hc'_pos.le)
  have hlog1 : 0 ≤ Real.log (1 + (y / c') ^ 2) :=
    Real.log_nonneg (by nlinarith [sq_nonneg (y / c')])
  have hEdiv : Econst / c' ≤ Econst := div_le_self (by dsimp only [Econst]; positivity) hc'
  have hmin_bound : c' * (-(1 / 2) * min ((y / c') ^ 2) (y / c')) ≤ -(1 / 2) * u + 1 / 2 := by
    have hyc_sq : c' * (y / c') ^ 2 = u ^ 2 := by
      dsimp only [y]
      rw [div_pow, mul_pow, Real.sq_sqrt hc'_pos.le]
      field_simp [hc'_pos.ne']
    have hyc_lin : c' * (y / c') = Real.sqrt c' * u := by
      dsimp only [y]; field_simp [hc'_pos.ne']
    have hsqrt_ge1 : 1 ≤ Real.sqrt c' := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hc'
    have hmin_eq : c' * min ((y / c') ^ 2) (y / c') = min (u ^ 2) (Real.sqrt c' * u) := by
      rw [mul_min_of_nonneg _ _ hc'_pos.le, hyc_sq, hyc_lin]
    have hmin_ge : u - 1 ≤ min (u ^ 2) (Real.sqrt c' * u) := by
      apply le_min
      · nlinarith [sq_nonneg (u - 1)]
      · nlinarith
    linarith [hmin_eq, hmin_ge]
  have hGc_ne : Complex.Gamma ((c' : ℂ) + Complex.I * y) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hratio_pos : 0 < ‖Complex.Gamma ((c' : ℂ) + Complex.I * y)‖ ^ 2 /
      (Real.Gamma (a + c') * Real.Gamma (b + c')) :=
    div_pos (pow_pos (norm_pos_iff.mpr hGc_ne) 2)
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
  have hc_ratio_le :
      c' ^ (a + b) * (‖Complex.Gamma ((c' : ℂ) + Complex.I * y)‖ ^ 2 /
        (Real.Gamma (a + c') * Real.Gamma (b + c'))) ≤
      Real.exp (Econst + 1 / 2) * Real.exp (-(1 / 2) * u) := by
    have hlog_le : Real.log (c' ^ (a + b) * (‖Complex.Gamma ((c' : ℂ) + Complex.I * y)‖ ^ 2 /
          (Real.Gamma (a + c') * Real.Gamma (b + c')))) ≤
        (Econst + 1 / 2) + (-(1 / 2) * u) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hc'_pos _).ne' hratio_pos.ne',
        Real.log_rpow hc'_pos]
      have hph_mul : c' * (Real.log (1 + (y / c') ^ 2) - 2 * (y / c') * Real.arctan (y / c')) ≤
          c' * (-(1 / 2) * min ((y / c') ^ 2) (y / c')) :=
        mul_le_mul_of_nonneg_left hphase hc'_pos.le
      dsimp only [Econst] at hEdiv ⊢
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (mul_pos (Real.rpow_pos_of_pos hc'_pos _) hratio_pos), Real.exp_add] at hexp
  have hab_le :
      ‖Complex.Gamma ((a : ℂ) + Complex.I * y)‖ ^ 2 *
        ‖Complex.Gamma ((b : ℂ) + Complex.I * y)‖ ^ 2 *
        (‖Complex.Gamma (2 * Complex.I * y)‖ ^ 2)⁻¹ * c' ^ (1 / 2 - (a + b)) ≤
      max Csmall Clarge * (1 + u ^ (2 * (a + b) - 1)) := by
    by_cases hy1 : y ≤ 1
    · have hGa_le : ‖Complex.Gamma ((a : ℂ) + Complex.I * y)‖ ≤ Real.Gamma a := by
        simpa using Complex.norm_Gamma_le_Gamma_re (s := (a : ℂ) + Complex.I * y) (by simpa)
      have hGb_le : ‖Complex.Gamma ((b : ℂ) + Complex.I * y)‖ ≤ Real.Gamma b := by
        simpa using Complex.norm_Gamma_le_Gamma_re (s := (b : ℂ) + Complex.I * y) (by simpa)
      have hinv := inv_norm_Gamma_two_I_mul_sq_le hy
      have hexp_le : Real.exp (2 * Real.pi * y) ≤ Real.exp (2 * Real.pi) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have hyc_bound : y * c' ^ (1 / 2 - (a + b)) ≤ 1 + u ^ (2 * (a + b) - 1) := by
        by_cases hab1 : a + b ≤ 1
        · have hrew_u : y * c' ^ (1 / 2 - (a + b)) =
              u ^ (2 * (a + b) - 1) * y ^ (2 - 2 * (a + b)) := by
            have hu_eq : u = y * c' ^ (-(1 / 2 : ℝ)) := by
              dsimp only [y]
              rw [Real.rpow_neg hc'_pos.le, ← Real.sqrt_eq_rpow]
              field_simp [hs_pos.ne']
            have hexp1 : 2 * (a + b) - 1 + (2 - 2 * (a + b)) = 1 := by ring
            have hexp2 : -(1 / 2 : ℝ) * (2 * (a + b) - 1) = 1 / 2 - (a + b) := by ring
            calc y * c' ^ (1 / 2 - (a + b))
                = (y ^ (2 * (a + b) - 1) * y ^ (2 - 2 * (a + b))) *
                    (c' ^ (-(1 / 2 : ℝ))) ^ (2 * (a + b) - 1) := by
                  rw [← Real.rpow_add hy, hexp1, Real.rpow_one,
                    ← Real.rpow_mul hc'_pos.le, hexp2]
              _ = (y * c' ^ (-(1 / 2 : ℝ))) ^ (2 * (a + b) - 1) * y ^ (2 - 2 * (a + b)) := by
                  rw [Real.mul_rpow hy.le (Real.rpow_nonneg hc'_pos.le _)]; ring
              _ = u ^ (2 * (a + b) - 1) * y ^ (2 - 2 * (a + b)) := by rw [← hu_eq]
          rw [hrew_u]
          have hy_pow_le : y ^ (2 - 2 * (a + b)) ≤ 1 :=
            Real.rpow_le_one hy.le hy1 (by linarith)
          have h1 : u ^ (2 * (a + b) - 1) * y ^ (2 - 2 * (a + b)) ≤ u ^ (2 * (a + b) - 1) := by
            simpa using mul_le_mul_of_nonneg_left hy_pow_le (Real.rpow_nonneg hu.le _)
          linarith
        · push Not at hab1
          have hc_le1 : c' ^ (1 / 2 - (a + b)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hc' (by linarith)
          have h1 : y * c' ^ (1 / 2 - (a + b)) ≤ 1 := by
            calc y * c' ^ (1 / 2 - (a + b)) ≤ 1 * 1 := by gcongr
              _ = 1 := one_mul 1
          linarith [Real.rpow_nonneg hu.le (2 * (a + b) - 1)]
      have hstep :
          ‖Complex.Gamma ((a : ℂ) + Complex.I * y)‖ ^ 2 *
            ‖Complex.Gamma ((b : ℂ) + Complex.I * y)‖ ^ 2 *
            (‖Complex.Gamma (2 * Complex.I * y)‖ ^ 2)⁻¹ * c' ^ (1 / 2 - (a + b)) ≤
          Csmall * (y * c' ^ (1 / 2 - (a + b))) := by
        have h1 : ‖Complex.Gamma ((a : ℂ) + Complex.I * y)‖ ^ 2 *
            ‖Complex.Gamma ((b : ℂ) + Complex.I * y)‖ ^ 2 *
            (‖Complex.Gamma (2 * Complex.I * y)‖ ^ 2)⁻¹ * c' ^ (1 / 2 - (a + b)) ≤
          (Real.Gamma a) ^ 2 * (Real.Gamma b) ^ 2 *
            ((y / Real.pi) * Real.exp (2 * Real.pi)) * c' ^ (1 / 2 - (a + b)) := by
          have hinv' : (‖Complex.Gamma (2 * Complex.I * y)‖ ^ 2)⁻¹ ≤
              (y / Real.pi) * Real.exp (2 * Real.pi) :=
            hinv.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
          gcongr
        exact h1.trans_eq (by dsimp only [Csmall]; ring)
      calc _ ≤ Csmall * (y * c' ^ (1 / 2 - (a + b))) := hstep
        _ ≤ max Csmall Clarge * (1 + u ^ (2 * (a + b) - 1)) := by
          gcongr
          · exact le_max_left _ _
    · push Not at hy1
      have hy1' : 1 ≤ |y| := by rw [abs_of_pos hy]; exact hy1.le
      have ha_b := hGa a ⟨le_refl a, le_refl a⟩ y hy1'
      have hb_b := hGb b ⟨le_refl b, le_refl b⟩ y hy1'
      rw [abs_of_pos hy] at ha_b hb_b
      have hmul_c (x : ℝ) : (x : ℂ) + Complex.I * y = (x : ℂ) + (y : ℂ) * Complex.I := by ring
      rw [hmul_c a, hmul_c b]
      have hinv := inv_norm_Gamma_two_I_mul_sq_le hy
      have hsq_exp : (Real.exp (-Real.pi * y / 2)) ^ 2 * (Real.exp (-Real.pi * y / 2)) ^ 2 *
          Real.exp (2 * Real.pi * y) = 1 := by
        simp_rw [sq, ← Real.exp_add]
        rw [show -Real.pi * y / 2 + -Real.pi * y / 2 +
          (-Real.pi * y / 2 + -Real.pi * y / 2) + 2 * Real.pi * y = 0 by ring, Real.exp_zero]
      have hsq_rpow : (y ^ (a - 1 / 2)) ^ 2 * (y ^ (b - 1 / 2)) ^ 2 * y *
          c' ^ (1 / 2 - (a + b)) = u ^ (2 * (a + b) - 1) := by
        have hsq (r : ℝ) : (y ^ r) ^ 2 = y ^ (2 * r) := by
          rw [← Real.rpow_natCast (y ^ r) 2, ← Real.rpow_mul hy.le]; simp [mul_comm]
        rw [hsq, hsq, ← Real.rpow_add hy, ← Real.rpow_add_one hy.ne']
        have h1 : 2 * (a - 1 / 2) + 2 * (b - 1 / 2) + 1 = 2 * (a + b) - 1 := by ring
        rw [h1]
        dsimp only [y]
        rw [Real.mul_rpow hs_pos.le hu.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hc'_pos.le,
          mul_right_comm, ← Real.rpow_add hc'_pos]
        rw [show 1 / 2 * (2 * (a + b) - 1) + (1 / 2 - (a + b)) = 0 by ring,
          Real.rpow_zero, one_mul]
      have hstep :
          ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 *
            ‖Complex.Gamma ((b : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 *
            (‖Complex.Gamma (2 * Complex.I * y)‖ ^ 2)⁻¹ * c' ^ (1 / 2 - (a + b)) ≤
          Clarge * u ^ (2 * (a + b) - 1) := by
        have h1 :
            ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 *
              ‖Complex.Gamma ((b : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 *
              (‖Complex.Gamma (2 * Complex.I * y)‖ ^ 2)⁻¹ * c' ^ (1 / 2 - (a + b)) ≤
            (Ca * y ^ (a - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
              (Cb * y ^ (b - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
              ((y / Real.pi) * Real.exp (2 * Real.pi * y)) * c' ^ (1 / 2 - (a + b)) := by gcongr
        refine h1.trans_eq ?_
        have h2 :
            (Ca * y ^ (a - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
              (Cb * y ^ (b - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
              ((y / Real.pi) * Real.exp (2 * Real.pi * y)) * c' ^ (1 / 2 - (a + b)) =
            Clarge *
              ((y ^ (a - 1 / 2)) ^ 2 * (y ^ (b - 1 / 2)) ^ 2 * y * c' ^ (1 / 2 - (a + b))) *
              ((Real.exp (-Real.pi * y / 2)) ^ 2 * (Real.exp (-Real.pi * y / 2)) ^ 2 *
                Real.exp (2 * Real.pi * y)) := by dsimp only [Clarge]; ring
        rw [h2, hsq_rpow, hsq_exp, mul_one]
      calc _ ≤ Clarge * u ^ (2 * (a + b) - 1) := hstep
        _ ≤ max Csmall Clarge * (1 + u ^ (2 * (a + b) - 1)) := by
          have hle1 : u ^ (2 * (a + b) - 1) ≤ 1 + u ^ (2 * (a + b) - 1) := by linarith
          exact mul_le_mul (le_max_right _ _) hle1 (Real.rpow_nonneg hu.le _) (by positivity)
  calc (1 / (2 * Real.pi)) *
        (‖Complex.Gamma ((a : ℂ) + Complex.I * y)‖ ^ 2 *
          ‖Complex.Gamma ((b : ℂ) + Complex.I * y)‖ ^ 2 *
          (‖Complex.Gamma (2 * Complex.I * y)‖ ^ 2)⁻¹ * c' ^ (1 / 2 - (a + b))) *
        (c' ^ (a + b) * (‖Complex.Gamma ((c' : ℂ) + Complex.I * y)‖ ^ 2 /
          (Real.Gamma (a + c') * Real.Gamma (b + c'))))
      ≤ (1 / (2 * Real.pi)) * (max Csmall Clarge * (1 + u ^ (2 * (a + b) - 1))) *
          (Real.exp (Econst + 1 / 2) * Real.exp (-(1 / 2) * u)) := by gcongr
    _ = ((1 / (2 * Real.pi)) * max Csmall Clarge * Real.exp (Econst + 1 / 2)) *
          ((1 + u ^ (2 * (a + b) - 1)) * Real.exp (-(1 / 2) * u)) := by ring

/-- Pointwise Stirling limit of the `c`-factor:
`c_n^{a+b} * ‖Γ(c_n + i √c_n u)‖² / (Γ(a + c_n) Γ(b + c_n)) → exp (-u²)` for fixed `u > 0`. -/
private lemma tendsto_stirling_c_ratio {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    {cn : ℕ → ℝ} (hcn_ge1 : ∀ n : ℕ, 1 ≤ cn n) (hcn_top : Tendsto cn atTop atTop) :
    Tendsto (fun n : ℕ ↦
        (cn n) ^ (a + b) *
          (‖Complex.Gamma ((cn n : ℂ) + Complex.I * (Real.sqrt (cn n) * u))‖ ^ 2 /
            (Real.Gamma (a + cn n) * Real.Gamma (b + cn n))))
      atTop (𝓝 (Real.exp (-(u ^ 2)))) := by
  have hcn_pos (n : ℕ) : 0 < cn n := by linarith [hcn_ge1 n]
  set Econst : ℝ := 8 + 2 * a ^ 2 + 2 * b ^ 2 + a + b
  suffices hlog : Tendsto (fun n : ℕ ↦
      Real.log ((cn n) ^ (a + b) *
        (‖Complex.Gamma ((cn n : ℂ) + Complex.I * (Real.sqrt (cn n) * u))‖ ^ 2 /
          (Real.Gamma (a + cn n) * Real.Gamma (b + cn n)))))
      atTop (𝓝 (-(u ^ 2))) by
    have hexp := (Real.continuous_exp.tendsto _).comp hlog
    refine hexp.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    have hc'_pos : 0 < cn n := hcn_pos n
    have hGne : Complex.Gamma ((cn n : ℂ) + Complex.I * (Real.sqrt (cn n) * u)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    exact Real.exp_log (mul_pos (Real.rpow_pos_of_pos hc'_pos _)
      (div_pos (pow_pos (norm_pos_iff.mpr hGne) 2)
        (mul_pos (Real.Gamma_pos_of_pos (by linarith))
          (Real.Gamma_pos_of_pos (by linarith)))))
  have hzero : Tendsto (fun n : ℕ ↦ (Econst + u ^ 4 / 6 + u ^ 2 / 2) / cn n)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hcn_top
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hzero) ε hε] with n hn
  set c' : ℝ := cn n
  have hc' : 1 ≤ c' := hcn_ge1 n
  have hc'_pos : 0 < c' := by linarith
  set y : ℝ := Real.sqrt c' * u
  have hy : 0 < y := mul_pos (Real.sqrt_pos.mpr hc'_pos) hu
  have hst := abs_log_stirling_ratio_le ha hb hc' hy
  have hph := stirlingPhase_bounds (div_nonneg hy.le hc'_pos.le)
  have hGne : Complex.Gamma ((c' : ℂ) + Complex.I * y) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hratio_pos : 0 < ‖Complex.Gamma ((c' : ℂ) + Complex.I * y)‖ ^ 2 /
      (Real.Gamma (a + c') * Real.Gamma (b + c')) :=
    div_pos (pow_pos (norm_pos_iff.mpr hGne) 2)
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
  have hlog_add : Real.log (c' ^ (a + b) * (‖Complex.Gamma ((c' : ℂ) + Complex.I * y)‖ ^ 2 /
        (Real.Gamma (a + c') * Real.Gamma (b + c')))) =
      (a + b) * Real.log c' + Real.log (‖Complex.Gamma ((c' : ℂ) + Complex.I * y)‖ ^ 2 /
        (Real.Gamma (a + c') * Real.Gamma (b + c'))) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hc'_pos _).ne' hratio_pos.ne',
      Real.log_rpow hc'_pos]
  have hyc_sq : (y / c') ^ 2 = u ^ 2 / c' := by
    dsimp only [y]; rw [div_pow, mul_pow, Real.sq_sqrt hc'_pos.le]; field_simp [hc'_pos.ne']
  have hyc_4 : c' * ((y / c') ^ 4 / 6) = u ^ 4 / 6 / c' := by
    have h4 : (y / c') ^ 4 = ((y / c') ^ 2) ^ 2 := by ring
    rw [h4, hyc_sq]; field_simp [hc'_pos.ne']
  have hlog_small : 0 ≤ Real.log (1 + (y / c') ^ 2) ∧
      Real.log (1 + (y / c') ^ 2) ≤ u ^ 2 / c' := by
    constructor
    · exact Real.log_nonneg (by nlinarith [sq_nonneg (y / c')])
    · rw [← hyc_sq]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (y / c') ^ 2)]
  have hcph_lo :
      -(u ^ 2) ≤ c' * (Real.log (1 + (y / c') ^ 2) - 2 * (y / c') * Real.arctan (y / c')) := by
    have h1 := mul_le_mul_of_nonneg_left hph.1 hc'_pos.le
    have h2 : c' * -((y / c') ^ 2) = -(u ^ 2) := by rw [hyc_sq]; field_simp [hc'_pos.ne']
    linarith
  have hcph_hi : c' * (Real.log (1 + (y / c') ^ 2) - 2 * (y / c') * Real.arctan (y / c')) ≤
      -(u ^ 2) + u ^ 4 / 6 / c' := by
    have h1 := mul_le_mul_of_nonneg_left hph.2 hc'_pos.le
    have h2 : c' * (-((y / c') ^ 2) + (y / c') ^ 4 / 6) = -(u ^ 2) + u ^ 4 / 6 / c' := by
      rw [mul_add, hyc_4, hyc_sq]; field_simp [hc'_pos.ne']
    linarith
  rw [Real.dist_eq] at hn ⊢
  rw [sub_zero, abs_of_nonneg (by dsimp only [Econst]; positivity)] at hn
  rw [← Complex.ofReal_mul, show √c' * u = y from rfl, hlog_add]
  rw [abs_le] at hst
  have habs_le :
      |((a + b) * Real.log c' + Real.log (‖Complex.Gamma ((c' : ℂ) + Complex.I * y)‖ ^ 2 /
        (Real.Gamma (a + c') * Real.Gamma (b + c')))) - -(u ^ 2)| ≤
      (Econst + u ^ 4 / 6 + u ^ 2 / 2) / c' := by
    rw [abs_le]
    dsimp only [Econst] at hst ⊢
    constructor <;> linarith [show
      (8 + 2 * a ^ 2 + 2 * b ^ 2 + a + b + u ^ 4 / 6 + u ^ 2 / 2) / c' =
      (8 + 2 * a ^ 2 + 2 * b ^ 2 + a + b) / c' + u ^ 4 / 6 / c' + u ^ 2 / c' / 2 by ring]
  exact habs_le.trans_lt hn

/-- Algebraic identity relating the rescaled integrand to the two Stirling limits. -/
private lemma rescaled_integrand_eq_prod {a b u c' : ℝ} (hu : 0 < u) (hc' : 0 < c') :
    2 * u ^ (2 * (a + b) - 1) *
      ((‖Complex.Gamma ((a : ℂ) + Complex.I * ((Real.sqrt c' * u : ℝ) : ℂ))‖ ^ 2 *
          ‖Complex.Gamma ((b : ℂ) + Complex.I * ((Real.sqrt c' * u : ℝ) : ℂ))‖ ^ 2 *
          (‖Complex.Gamma (2 * Complex.I * ((Real.sqrt c' * u : ℝ) : ℂ))‖ ^ 2)⁻¹) /
        (4 * Real.pi * (Real.sqrt c' * u) ^ (2 * (a + b) - 1)) *
      (c' ^ (a + b) * (‖Complex.Gamma ((c' : ℂ) + Complex.I * ((Real.sqrt c' * u : ℝ) : ℂ))‖ ^ 2 /
        (Real.Gamma (a + c') * Real.Gamma (b + c'))))) =
    (1 / (2 * Real.pi)) * Real.sqrt c' * weight a b c' (Real.sqrt c' * u) /
      (Real.Gamma (a + c') * Real.Gamma (b + c')) := by
  have hs_pos : 0 < Real.sqrt c' := Real.sqrt_pos.mpr hc'
  have hpow_y : (Real.sqrt c' * u) ^ (2 * (a + b) - 1) =
      c' ^ (a + b - 1 / 2) * u ^ (2 * (a + b) - 1) := by
    rw [Real.mul_rpow hs_pos.le hu.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hc'.le]
    congr 2; ring
  have hc_comb : c' ^ (a + b) / c' ^ (a + b - 1 / 2) = Real.sqrt c' := by
    rw [← Real.rpow_sub hc', show a + b - (a + b - 1 / 2) = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
  have hw : weight a b c' (Real.sqrt c' * u) =
      ‖Complex.Gamma ((a : ℂ) + Complex.I * ((Real.sqrt c' * u : ℝ) : ℂ))‖ ^ 2 *
        ‖Complex.Gamma ((b : ℂ) + Complex.I * ((Real.sqrt c' * u : ℝ) : ℂ))‖ ^ 2 *
        ‖Complex.Gamma ((c' : ℂ) + Complex.I * ((Real.sqrt c' * u : ℝ) : ℂ))‖ ^ 2 *
        (‖Complex.Gamma (2 * Complex.I * ((Real.sqrt c' * u : ℝ) : ℂ))‖ ^ 2)⁻¹ := by
    rw [weight_def, norm_div, norm_mul, norm_mul, div_pow, mul_pow, mul_pow, div_eq_mul_inv]
  rw [hw, hpow_y]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hu_r : u ^ (2 * (a + b) - 1) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
  have hcr : c' ^ (a + b - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hc' _).ne'
  have h2u : 2 * u ^ (2 * (a + b) - 1) /
      (4 * Real.pi * (c' ^ (a + b - 1 / 2) * u ^ (2 * (a + b) - 1))) =
      (1 / (2 * Real.pi)) / c' ^ (a + b - 1 / 2) := by
    field_simp [hpi, hcr, hu_r]
    ring
  set Ga : ℝ := ‖Complex.Gamma ((a : ℂ) + Complex.I * ((Real.sqrt c' * u : ℝ) : ℂ))‖ ^ 2
  set Gb : ℝ := ‖Complex.Gamma ((b : ℂ) + Complex.I * ((Real.sqrt c' * u : ℝ) : ℂ))‖ ^ 2
  set G2 : ℝ := (‖Complex.Gamma (2 * Complex.I * ((Real.sqrt c' * u : ℝ) : ℂ))‖ ^ 2)⁻¹
  set Gc : ℝ := ‖Complex.Gamma ((c' : ℂ) + Complex.I * ((Real.sqrt c' * u : ℝ) : ℂ))‖ ^ 2
  set Gden : ℝ := Real.Gamma (a + c') * Real.Gamma (b + c')
  calc 2 * u ^ (2 * (a + b) - 1) *
        (Ga * Gb * G2 / (4 * Real.pi * (c' ^ (a + b - 1 / 2) * u ^ (2 * (a + b) - 1))) *
          (c' ^ (a + b) * (Gc / Gden)))
      = (2 * u ^ (2 * (a + b) - 1) /
          (4 * Real.pi * (c' ^ (a + b - 1 / 2) * u ^ (2 * (a + b) - 1)))) *
          (c' ^ (a + b) * (Ga * Gb * Gc * G2) / Gden) := by ring
    _ = ((1 / (2 * Real.pi)) / c' ^ (a + b - 1 / 2)) *
          (c' ^ (a + b) * (Ga * Gb * Gc * G2) / Gden) := by rw [h2u]
    _ = (1 / (2 * Real.pi)) * (c' ^ (a + b) / c' ^ (a + b - 1 / 2)) *
          (Ga * Gb * Gc * G2) / Gden := by ring
    _ = (1 / (2 * Real.pi)) * Real.sqrt c' * (Ga * Gb * Gc * G2) / Gden := by rw [hc_comb]

/-- Pointwise limit of the rescaled integrand for fixed `u > 0` as `c_n → +∞`. -/
private lemma tendsto_rescaled_integrand_pointwise {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) {cn : ℕ → ℝ} (hcn_ge1 : ∀ n : ℕ, 1 ≤ cn n) (hcn_top : Tendsto cn atTop atTop) :
    Tendsto (fun n : ℕ ↦
        (1 / (2 * Real.pi)) * Real.sqrt (cn n) * weight a b (cn n) (Real.sqrt (cn n) * u) /
          (Real.Gamma (a + cn n) * Real.Gamma (b + cn n)))
      atTop (𝓝 (2 * u ^ (2 * (a + b) - 1) * Real.exp (-(u ^ 2)))) := by
  have hy_top : Tendsto (fun n : ℕ ↦ Real.sqrt (cn n) * u) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hcn_top).atTop_mul_const hu
  have hlim1 : Tendsto (fun n : ℕ ↦
      (‖Complex.Gamma ((a : ℂ) + Complex.I * ((Real.sqrt (cn n) * u : ℝ) : ℂ))‖ ^ 2 *
        ‖Complex.Gamma ((b : ℂ) + Complex.I * ((Real.sqrt (cn n) * u : ℝ) : ℂ))‖ ^ 2 *
        (‖Complex.Gamma (2 * Complex.I * ((Real.sqrt (cn n) * u : ℝ) : ℂ))‖ ^ 2)⁻¹) /
        (4 * Real.pi * (Real.sqrt (cn n) * u) ^ (2 * (a + b) - 1))) atTop (𝓝 1) :=
    (tendsto_ab_factor_div a b).comp hy_top
  have hlim2 : Tendsto (fun n : ℕ ↦
      (cn n) ^ (a + b) *
        (‖Complex.Gamma ((cn n : ℂ) + Complex.I * ((Real.sqrt (cn n) * u : ℝ) : ℂ))‖ ^ 2 /
          (Real.Gamma (a + cn n) * Real.Gamma (b + cn n))))
      atTop (𝓝 (Real.exp (-(u ^ 2)))) := by
    refine (tendsto_stirling_c_ratio ha hb hu hcn_ge1 hcn_top).congr fun n ↦ ?_
    rw [Complex.ofReal_mul]
  have hcomb : Tendsto (fun n : ℕ ↦
      2 * u ^ (2 * (a + b) - 1) *
        ((‖Complex.Gamma ((a : ℂ) + Complex.I * ((Real.sqrt (cn n) * u : ℝ) : ℂ))‖ ^ 2 *
            ‖Complex.Gamma ((b : ℂ) + Complex.I * ((Real.sqrt (cn n) * u : ℝ) : ℂ))‖ ^ 2 *
            (‖Complex.Gamma (2 * Complex.I * ((Real.sqrt (cn n) * u : ℝ) : ℂ))‖ ^ 2)⁻¹) /
          (4 * Real.pi * (Real.sqrt (cn n) * u) ^ (2 * (a + b) - 1)) *
        ((cn n) ^ (a + b) *
          (‖Complex.Gamma ((cn n : ℂ) + Complex.I * ((Real.sqrt (cn n) * u : ℝ) : ℂ))‖ ^ 2 /
            (Real.Gamma (a + cn n) * Real.Gamma (b + cn n))))))
      atTop (𝓝 (2 * u ^ (2 * (a + b) - 1) * Real.exp (-(u ^ 2)))) := by
    simpa only [one_mul] using (hlim1.mul hlim2).const_mul (2 * u ^ (2 * (a + b) - 1))
  exact hcomb.congr fun n ↦ rescaled_integrand_eq_prod hu (by linarith [hcn_ge1 n])

/-- **Stirling scaling limit** as `n → ∞`:
`contIntegral a b (c + n) 1 / (Γ(a + c + n) Γ(b + c + n)) → Γ(a + b)` for `a, b, c > 0`. -/
theorem tendsto_contIntegral_one_div_gamma_prod {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
        contIntegral a b (c + n) (fun _ ↦ 1) /
          (Complex.Gamma (a + (c + n)) * Complex.Gamma (b + (c + n))))
      atTop (𝓝 (Complex.Gamma (a + b))) := by
  suffices hreal :
      Tendsto (fun n : ℕ ↦
          (1 / (2 * Real.pi)) *
            (∫ y in Set.Ioi (0 : ℝ), weight a b (c + n) y) /
            (Real.Gamma (a + (c + n)) * Real.Gamma (b + (c + n))))
        atTop (𝓝 (Real.Gamma (a + b))) by
    have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    rw [← Complex.Gamma_ofReal, Complex.ofReal_add] at hcomp
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [contIntegral_def]
    have hint_c : ((∫ y in Set.Ioi (0 : ℝ), weight a b (c + n) y : ℝ) : ℂ) =
        ∫ y in Set.Ioi (0 : ℝ), (weight a b (c + n) y : ℂ) := integral_ofReal.symm
    simp only [one_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_ofNat, ← Complex.Gamma_ofReal, hint_c]
    push_cast; rfl
  let cn : ℕ → ℝ := fun n ↦ c + (n : ℝ)
  have hcn_pos (n : ℕ) : 0 < cn n := by dsimp only [cn]; positivity
  have hcn_top : Tendsto cn atTop atTop :=
    Filter.tendsto_atTop_add_const_left _ c tendsto_natCast_atTop_atTop
  let F : ℕ → ℝ → ℝ := fun n u ↦
    (1 / (2 * Real.pi)) * Real.sqrt (cn n) *
      weight a b (cn n) (Real.sqrt (cn n) * u) /
      (Real.Gamma (a + cn n) * Real.Gamma (b + cn n))
  have hrew_int (n : ℕ) :
      (1 / (2 * Real.pi)) * (∫ y in Set.Ioi (0 : ℝ), weight a b (cn n) y) /
          (Real.Gamma (a + cn n) * Real.Gamma (b + cn n)) =
        ∫ u in Set.Ioi (0 : ℝ), F n u := by
    have hs : 0 < Real.sqrt (cn n) := Real.sqrt_pos.mpr (hcn_pos n)
    have hscale : ∫ y in Set.Ioi (0 : ℝ), weight a b (cn n) y =
        Real.sqrt (cn n) * ∫ u in Set.Ioi (0 : ℝ), weight a b (cn n) (Real.sqrt (cn n) * u) := by
      have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
          HasDerivWithinAt (fun x : ℝ ↦ Real.sqrt (cn n) * x) (Real.sqrt (cn n)) (Set.Ioi 0) u :=
        fun u _ ↦ by simpa using ((hasDerivAt_id u).const_mul (Real.sqrt (cn n))).hasDerivWithinAt
      have hinj : Set.InjOn (fun x : ℝ ↦ Real.sqrt (cn n) * x) (Set.Ioi 0) :=
        fun x _ y _ hxy ↦ mul_left_cancel₀ hs.ne' hxy
      have himg : (fun x : ℝ ↦ Real.sqrt (cn n) * x) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext t
        simp only [Set.mem_image, Set.mem_Ioi]
        constructor
        · rintro ⟨x, hx, rfl⟩; positivity
        · intro ht; exact ⟨t / Real.sqrt (cn n), div_pos ht hs, mul_div_cancel₀ _ hs.ne'⟩
      have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hderiv hinj (weight a b (cn n))
      rw [himg] at hsub
      rw [hsub, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [abs_of_pos hs, smul_eq_mul]
    rw [hscale]
    dsimp only [F]
    simp_rw [show ∀ u : ℝ,
      (1 / (2 * Real.pi)) * Real.sqrt (cn n) * weight a b (cn n) (Real.sqrt (cn n) * u) /
          (Real.Gamma (a + cn n) * Real.Gamma (b + cn n)) =
        ((1 / (2 * Real.pi)) * Real.sqrt (cn n) /
          (Real.Gamma (a + cn n) * Real.Gamma (b + cn n))) *
          weight a b (cn n) (Real.sqrt (cn n) * u) by intro u; ring]
    rw [MeasureTheory.integral_const_mul]
    ring
  simp_rw [show ∀ n : ℕ, c + (n : ℝ) = cn n from fun _ ↦ rfl, hrew_int]
  rw [← integral_two_mul_rpow_exp_neg_sq (add_pos ha hb)]
  obtain ⟨_, Ca, _, hCa, hGa⟩ := Complex.exists_vertical_strip_Gamma_bounds a a
  obtain ⟨_, Cb, _, hCb, hGb⟩ := Complex.exists_vertical_strip_Gamma_bounds b b
  let Mbound : ℝ := (1 / (2 * Real.pi)) *
    max ((Real.Gamma a * Real.Gamma b) ^ 2 / Real.pi * Real.exp (2 * Real.pi))
        ((Ca * Cb) ^ 2 / Real.pi) *
    Real.exp ((8 + 2 * a ^ 2 + 2 * b ^ 2 + a + b) + 1 / 2)
  let bound : ℝ → ℝ := fun u ↦ Mbound * ((1 + u ^ (2 * (a + b) - 1)) * Real.exp (-(1 / 2) * u))
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(1 / 2) * u)) (Set.Ioi (0 : ℝ)) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (0 : ℝ))
        (b := 1 / 2) (by norm_num) one_pos (by norm_num)
      refine h.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      simp [Real.rpow_one, neg_mul]
    have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (2 * (a + b) - 1) * Real.exp (-(1 / 2) * u))
        (Set.Ioi (0 : ℝ)) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2 * (a + b) - 1)
        (b := 1 / 2) (by linarith) one_pos (by norm_num)
      refine h.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      simp [Real.rpow_one, neg_mul]
    have hsum : IntegrableOn (fun u : ℝ ↦ Mbound * (Real.exp (-(1 / 2) * u) +
        u ^ (2 * (a + b) - 1) * Real.exp (-(1 / 2) * u))) (Set.Ioi (0 : ℝ)) :=
      (h1.add h2).const_mul Mbound
    refine hsum.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only [bound]; ring
  obtain ⟨N₀, hN₀⟩ :=
    (hcn_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))).exists_forall_of_atTop
  rw [← tendsto_add_atTop_iff_nat N₀]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
  · intro n
    have hcont : ContinuousOn (F (n + N₀)) (Set.Ioi 0) := by
      dsimp only [F]
      refine ((continuousOn_const.mul ?_).div_const _)
      refine (continuousOn_weight_Ioi a b (cn (n + N₀))).comp
        (continuous_const.mul continuous_id).continuousOn fun u (hu : 0 < u) ↦
          Set.mem_Ioi.mpr (mul_pos (Real.sqrt_pos.mpr (hcn_pos _)) hu)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hc' : 1 ≤ cn (n + N₀) := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have hF_nn : 0 ≤ F (n + N₀) u := by
      dsimp only [F]
      exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
          (weight_nonneg _ _ _ _))
        (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))).le
    rw [Real.norm_of_nonneg hF_nn]
    exact rescaled_integrand_bound ha hb hc' hu hCa hCb
      (fun σ hσ t ht ↦ (hGa σ hσ t ht).2) (fun σ hσ t ht ↦ (hGb σ hσ t ht).2)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact tendsto_rescaled_integrand_pointwise ha hb hu
      (fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n))
      (hcn_top.comp (tendsto_add_atTop_nat N₀))

end ContinuousDualHahn
